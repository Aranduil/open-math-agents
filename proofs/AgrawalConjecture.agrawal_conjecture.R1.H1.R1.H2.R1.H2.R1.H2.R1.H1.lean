import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- Source: AddMonoidAlgebra (ZMod m) (ZMod p) evaluation pattern adapted from
-- merged sibling proof AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H1.

open Polynomial AddMonoidAlgebra

private def calcRes (q p : ℕ) : List ℕ → ZMod p → ZMod q
  | [], r => if r = 0 then 1 else 0
  | m :: ms, r => calcRes q p ms (r - (m : ZMod p)) - calcRes q p ms r

private lemma coeff_single_mul_zmod {q p : ℕ} (m : ZMod p)
    (u : AddMonoidAlgebra (ZMod q) (ZMod p)) (r : ZMod p) :
    (single m (1 : ZMod q) * u).coeff r = u.coeff (r - m) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [mul_add, AddMonoidAlgebra.coeff_add, hf, hg]
  | single a b =>
    rw [single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : m + a = r ↔ a = r - m := by
      constructor
      · intro h; exact eq_sub_of_add_eq' h
      · intro h; rw [h]; abel
    simp [hiff]

private lemma coeff_one_zmod {q p : ℕ} (r : ZMod p) :
    (1 : AddMonoidAlgebra (ZMod q) (ZMod p)).coeff r = if r = 0 then 1 else 0 := by
  change (single (0 : ZMod p) (1 : ZMod q)).coeff r = if r = 0 then 1 else 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

private lemma coeff_prod_single_sub_one {q p : ℕ} (ms : List ℕ) (r : ZMod p) :
    ((ms.map (fun m : ℕ =>
      (single (m : ZMod p) (1 : ZMod q) - 1 : AddMonoidAlgebra (ZMod q) (ZMod p)))).prod).coeff r =
    calcRes q p ms r := by
  induction ms generalizing r with
  | nil =>
    simp only [List.map_nil, List.prod_nil, calcRes]
    exact coeff_one_zmod r
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons, calcRes, sub_mul, one_mul]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_single_mul_zmod, ih, ih]

private lemma eval₂_X_pow_sub_one {q p : ℕ} (m : ℕ) :
    Polynomial.eval₂ (algebraMap (ZMod q) (AddMonoidAlgebra (ZMod q) (ZMod p)))
      (single (1 : ZMod p) (1 : ZMod q)) (X ^ m - 1 : (ZMod q)[X]) =
    single (m : ZMod p) (1 : ZMod q) - 1 := by
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
    single_pow, one_pow, nsmul_eq_mul, mul_one]

private lemma eval₂_prod_X_pow_sub_one {q p : ℕ} (ms : List ℕ) :
    Polynomial.eval₂ (algebraMap (ZMod q) (AddMonoidAlgebra (ZMod q) (ZMod p)))
      (single (1 : ZMod p) (1 : ZMod q))
      ((ms.map (fun m : ℕ => (X ^ m - 1 : (ZMod q)[X]))).prod) =
    (ms.map (fun m : ℕ =>
      (single (m : ZMod p) (1 : ZMod q) - 1 : AddMonoidAlgebra (ZMod q) (ZMod p)))).prod := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons, Polynomial.eval₂_mul, eval₂_X_pow_sub_one, ih]

private lemma not_dvd_of_calcRes {q p n : ℕ}
    (ms : List ℕ)
    (hpow : (X - 1 : (ZMod q)[X]) ^ n = (ms.map (fun m : ℕ => (X ^ m - 1 : (ZMod q)[X]))).prod)
    (r : ZMod p)
    (hne : calcRes q p ms r ≠ (if r = (n : ZMod p) then 1 else 0) - (if r = 0 then 1 else 0)) :
    ¬ (X ^ p - 1 : (ZMod (q ^ 1))[X]) ∣ (X - 1) ^ n - (X ^ n - 1) := by
  rw [pow_one]
  intro hdvd
  let R := AddMonoidAlgebra (ZMod q) (ZMod p)
  let a : R := single (1 : ZMod p) (1 : ZMod q)
  have hap : a ^ p = 1 := by
    change single (1 : ZMod p) (1 : ZMod q) ^ p = 1
    rw [single_pow, one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have hev := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap (ZMod q) R) a hdvd
    (by simp [Polynomial.eval₂_pow, hap])
  rw [Polynomial.eval₂_sub, hpow, eval₂_prod_X_pow_sub_one, Polynomial.eval₂_sub,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_one, sub_eq_zero] at hev
  have hcr := congrArg (fun u : R => u.coeff r) hev
  rw [coeff_prod_single_sub_one] at hcr
  have hrhs : (a ^ n - 1 : R).coeff r =
      (if r = (n : ZMod p) then 1 else 0) - (if r = 0 then 1 else 0) := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have han : (a ^ n).coeff r = if r = (n : ZMod p) then 1 else 0 := by
      change (single (1 : ZMod p) (1 : ZMod q) ^ n).coeff r = _
      rw [single_pow, one_pow, nsmul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      simp [eq_comm]
    rw [han, coeff_one_zmod]
  rw [hrhs] at hcr
  exact hne hcr

private lemma sub_one_pow_char_step {q : ℕ} [Fact q.Prime] (m : ℕ) :
    (X ^ m - 1 : (ZMod q)[X]) ^ q = X ^ (m * q) - 1 := by
  have : CharP (ZMod q)[X] q := Polynomial.charP
  rw [sub_pow_char, ← pow_mul, one_pow]

private lemma zmod3_pow3 : (X - 1 : (ZMod 3)[X]) ^ 3 = X ^ 3 - 1 := by
  have := sub_one_pow_char_step (q := 3) 1
  simpa using this

private lemma zmod3_pow9 : (X - 1 : (ZMod 3)[X]) ^ 9 = X ^ 9 - 1 := by
  calc (X - 1 : (ZMod 3)[X]) ^ 9 = ((X - 1) ^ 3) ^ 3 := by rw [← pow_mul]
    _ = (X ^ 3 - 1) ^ 3 := by rw [zmod3_pow3]
    _ = X ^ 9 - 1 := sub_one_pow_char_step (q := 3) 3

private lemma zmod3_pow27 : (X - 1 : (ZMod 3)[X]) ^ 27 = X ^ 27 - 1 := by
  calc (X - 1 : (ZMod 3)[X]) ^ 27 = ((X - 1) ^ 9) ^ 3 := by rw [← pow_mul]
    _ = (X ^ 9 - 1) ^ 3 := by rw [zmod3_pow9]
    _ = X ^ 27 - 1 := sub_one_pow_char_step (q := 3) 9

private lemma zmod5_pow5 : (X - 1 : (ZMod 5)[X]) ^ 5 = X ^ 5 - 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have := sub_one_pow_char_step (q := 5) 1
  simpa using this

private lemma zmod5_pow25 : (X - 1 : (ZMod 5)[X]) ^ 25 = X ^ 25 - 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  calc (X - 1 : (ZMod 5)[X]) ^ 25 = ((X - 1) ^ 5) ^ 5 := by rw [← pow_mul]
    _ = (X ^ 5 - 1) ^ 5 := by rw [zmod5_pow5]
    _ = X ^ 25 - 1 := sub_one_pow_char_step (q := 5) 5

private lemma zmod3_39 :
    (X - 1 : (ZMod 3)[X]) ^ 39 = ([27, 9, 3].map (fun m : ℕ => (X ^ m - 1 : (ZMod 3)[X]))).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← zmod3_pow27, ← zmod3_pow9, ← zmod3_pow3, ← pow_add, ← pow_add]

private lemma zmod3_45 :
    (X - 1 : (ZMod 3)[X]) ^ 45 = ([27, 9, 9].map (fun m : ℕ => (X ^ m - 1 : (ZMod 3)[X]))).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← zmod3_pow27, ← zmod3_pow9, ← pow_add, ← pow_add]

private lemma zmod3_51 :
    (X - 1 : (ZMod 3)[X]) ^ 51 = ([27, 9, 9, 3, 3].map (fun m : ℕ => (X ^ m - 1 : (ZMod 3)[X]))).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← zmod3_pow27, ← zmod3_pow9, ← zmod3_pow3, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

private lemma zmod3_57 :
    (X - 1 : (ZMod 3)[X]) ^ 57 = ([27, 27, 3].map (fun m : ℕ => (X ^ m - 1 : (ZMod 3)[X]))).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← zmod3_pow27, ← zmod3_pow3, ← pow_add, ← pow_add]

private lemma zmod3_63 :
    (X - 1 : (ZMod 3)[X]) ^ 63 = ([27, 27, 9].map (fun m : ℕ => (X ^ m - 1 : (ZMod 3)[X]))).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← zmod3_pow27, ← zmod3_pow9, ← pow_add, ← pow_add]

private lemma zmod3_69 :
    (X - 1 : (ZMod 3)[X]) ^ 69 = ([27, 27, 9, 3, 3].map (fun m : ℕ => (X ^ m - 1 : (ZMod 3)[X]))).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← zmod3_pow27, ← zmod3_pow9, ← zmod3_pow3, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

private lemma zmod5_65 :
    (X - 1 : (ZMod 5)[X]) ^ 65 = ([25, 25, 5, 5, 5].map (fun m : ℕ => (X ^ m - 1 : (ZMod 5)[X]))).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← zmod5_pow25, ← zmod5_pow5, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

private lemma not_dvd_39_7 : ¬ (X ^ 7 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 39 - (X ^ 39 - 1) :=
  not_dvd_of_calcRes [27, 9, 3] zmod3_39 (1 : ZMod 7) (by decide)
private lemma not_dvd_39_11 : ¬ (X ^ 11 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 39 - (X ^ 39 - 1) :=
  not_dvd_of_calcRes [27, 9, 3] zmod3_39 (1 : ZMod 11) (by decide)
private lemma not_dvd_45_7 : ¬ (X ^ 7 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 45 - (X ^ 45 - 1) :=
  not_dvd_of_calcRes [27, 9, 9] zmod3_45 (1 : ZMod 7) (by decide)
private lemma not_dvd_45_13 : ¬ (X ^ 13 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 45 - (X ^ 45 - 1) :=
  not_dvd_of_calcRes [27, 9, 9] zmod3_45 (1 : ZMod 13) (by decide)
private lemma not_dvd_51_7 : ¬ (X ^ 7 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 51 - (X ^ 51 - 1) :=
  not_dvd_of_calcRes [27, 9, 9, 3, 3] zmod3_51 (3 : ZMod 7) (by decide)
private lemma not_dvd_51_11 : ¬ (X ^ 11 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 51 - (X ^ 51 - 1) :=
  not_dvd_of_calcRes [27, 9, 9, 3, 3] zmod3_51 (0 : ZMod 11) (by decide)
private lemma not_dvd_57_5 : ¬ (X ^ 5 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 57 - (X ^ 57 - 1) :=
  not_dvd_of_calcRes [27, 27, 3] zmod3_57 (0 : ZMod 5) (by decide)
private lemma not_dvd_57_11 : ¬ (X ^ 11 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 57 - (X ^ 57 - 1) :=
  not_dvd_of_calcRes [27, 27, 3] zmod3_57 (3 : ZMod 11) (by decide)
private lemma not_dvd_57_13 : ¬ (X ^ 13 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 57 - (X ^ 57 - 1) :=
  not_dvd_of_calcRes [27, 27, 3] zmod3_57 (1 : ZMod 13) (by decide)
private lemma not_dvd_57_17 : ¬ (X ^ 17 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 57 - (X ^ 57 - 1) :=
  not_dvd_of_calcRes [27, 27, 3] zmod3_57 (10 : ZMod 17) (by decide)
private lemma not_dvd_63_5 : ¬ (X ^ 5 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 63 - (X ^ 63 - 1) :=
  not_dvd_of_calcRes [27, 27, 9] zmod3_63 (1 : ZMod 5) (by decide)
private lemma not_dvd_63_11 : ¬ (X ^ 11 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 63 - (X ^ 63 - 1) :=
  not_dvd_of_calcRes [27, 27, 9] zmod3_63 (3 : ZMod 11) (by decide)
private lemma not_dvd_63_13 : ¬ (X ^ 13 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 63 - (X ^ 63 - 1) :=
  not_dvd_of_calcRes [27, 27, 9] zmod3_63 (1 : ZMod 13) (by decide)
private lemma not_dvd_63_17 : ¬ (X ^ 17 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 63 - (X ^ 63 - 1) :=
  not_dvd_of_calcRes [27, 27, 9] zmod3_63 (2 : ZMod 17) (by decide)
private lemma not_dvd_63_19 : ¬ (X ^ 19 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 63 - (X ^ 63 - 1) :=
  not_dvd_of_calcRes [27, 27, 9] zmod3_63 (8 : ZMod 19) (by decide)
private lemma not_dvd_65_7 : ¬ (X ^ 7 - 1 : (ZMod (5 ^ 1))[X]) ∣ (X - 1) ^ 65 - (X ^ 65 - 1) :=
  not_dvd_of_calcRes [25, 25, 5, 5, 5] zmod5_65 (0 : ZMod 7) (by decide)
private lemma not_dvd_69_11 : ¬ (X ^ 11 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 69 - (X ^ 69 - 1) :=
  not_dvd_of_calcRes [27, 27, 9, 3, 3] zmod3_69 (1 : ZMod 11) (by decide)
private lemma not_dvd_69_13 : ¬ (X ^ 13 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 69 - (X ^ 69 - 1) :=
  not_dvd_of_calcRes [27, 27, 9, 3, 3] zmod3_69 (0 : ZMod 13) (by decide)
private lemma not_dvd_69_19 : ¬ (X ^ 19 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 69 - (X ^ 69 - 1) :=
  not_dvd_of_calcRes [27, 27, 9, 3, 3] zmod3_69 (0 : ZMod 19) (by decide)

theorem OMA.solution :
    OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hlo hhi hnpr hodd hmin hp hp6 hmod1 hmod2 hle
  have hp_le : p ≤ 21 := by
    have h1 : (p + 2) * 3 ≤ n := le_trans (Nat.mul_le_mul_left (p + 2) hmin) hle
    omega
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    omega
  have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    interval_cases p <;> (try norm_num at hp) <;> omega
  interval_cases n
  · rcases hodd with ⟨t, ht⟩; omega -- 36
  · exact absurd (by norm_num) hnpr -- 37
  · rcases hodd with ⟨t, ht⟩; omega -- 38
  · have hmf : (39 : ℕ).minFac = 3 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_39_7⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_39_11⟩
    · omega
    · omega
    · omega
  · rcases hodd with ⟨t, ht⟩; omega -- 40
  · exact absurd (by norm_num) hnpr -- 41
  · rcases hodd with ⟨t, ht⟩; omega -- 42
  · exact absurd (by norm_num) hnpr -- 43
  · rcases hodd with ⟨t, ht⟩; omega -- 44
  · have hmf : (45 : ℕ).minFac = 3 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_45_7⟩
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_45_13⟩
    · omega
    · omega
  · rcases hodd with ⟨t, ht⟩; omega -- 46
  · exact absurd (by norm_num) hnpr -- 47
  · rcases hodd with ⟨t, ht⟩; omega -- 48
  · have hmf : (49 : ℕ).minFac = 7 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hodd with ⟨t, ht⟩; omega -- 50
  · have hmf : (51 : ℕ).minFac = 3 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_51_7⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_51_11⟩
    · omega
    · omega
    · omega
  · rcases hodd with ⟨t, ht⟩; omega -- 52
  · exact absurd (by norm_num) hnpr -- 53
  · rcases hodd with ⟨t, ht⟩; omega -- 54
  · have hmf : (55 : ℕ).minFac = 5 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hodd with ⟨t, ht⟩; omega -- 56
  · have hmf : (57 : ℕ).minFac = 3 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_57_5⟩
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_57_11⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_57_13⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_57_17⟩
    · omega
  · rcases hodd with ⟨t, ht⟩; omega -- 58
  · exact absurd (by norm_num) hnpr -- 59
  · rcases hodd with ⟨t, ht⟩; omega -- 60
  · exact absurd (by norm_num) hnpr -- 61
  · rcases hodd with ⟨t, ht⟩; omega -- 62
  · have hmf : (63 : ℕ).minFac = 3 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_63_5⟩
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_63_11⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_63_13⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_63_17⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_63_19⟩
  · rcases hodd with ⟨t, ht⟩; omega -- 64
  · have hmf : (65 : ℕ).minFac = 5 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact ⟨5, 1, by norm_num, by omega, by norm_num, not_dvd_65_7⟩
    · omega
    · omega
    · omega
    · omega
  · rcases hodd with ⟨t, ht⟩; omega -- 66
  · exact absurd (by norm_num) hnpr -- 67
  · rcases hodd with ⟨t, ht⟩; omega -- 68
  · have hmf : (69 : ℕ).minFac = 3 := by norm_num
    rw [hmf] at hle
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_69_11⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_69_13⟩
    · omega
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_69_19⟩
  · rcases hodd with ⟨t, ht⟩; omega -- 70
