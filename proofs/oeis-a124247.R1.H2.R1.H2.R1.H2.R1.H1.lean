import OMAReductions.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a124247_H1

def go (m e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i+1, acc =>
    match acc ^ 2 * (1 + (e >>> i) % 2) % m with
    | 0 => go m e i 0
    | t+1 => go m e i (t+1)

lemma go_succ (m e i acc : ℕ) :
    go m e (i+1) acc = go m e i (acc ^ 2 * (1 + (e >>> i) % 2) % m) := by
  rw [go]
  split <;> rename_i h <;> rw [h]

lemma go_cast (m e i acc : ℕ) :
    (go m e i acc : ZMod m) = (acc : ZMod m) ^ (2 ^ i) * 2 ^ (e % 2 ^ i) := by
  induction i generalizing acc with
  | zero => simp [go, Nat.mod_one]
  | succ i ih =>
    have hb : ((1 + (e >>> i) % 2 : ℕ) : ZMod m) = 2 ^ ((e >>> i) % 2) := by
      rcases Nat.mod_two_eq_zero_or_one (e >>> i) with h | h <;> rw [h] <;> norm_num
    rw [go_succ, ih, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hb, Nat.mod_pow_succ,
      Nat.shiftRight_eq_div_pow]
    rw [pow_succ' 2 i, pow_add, pow_mul (acc : ZMod m), mul_pow,
      ← pow_mul (2 : ZMod m) (e / 2 ^ i % 2)]
    ring

def prodT : ℕ → ℕ → ℕ
  | 0, a => a
  | d+1, a => prodT d a * prodT d (a + 2 ^ (d+1))

def Q : ℕ := prodT 16 1289

def small (N : ℕ) : Bool :=
  decide (1 < Nat.gcd N Q) && decide (Nat.gcd N Q < N)

def ferm (N : ℕ) : Bool :=
  decide (N < 2 ^ 13000) && (go N N 13000 1 % N != 2 % N)

def test (f : ℕ → Bool) (N : ℕ) : Bool :=
  match N with
  | 0 => false
  | k+1 => f (k+1)

lemma small_sound (N : ℕ) (h : small N = true) : ¬ N.Prime := by
  intro hp
  unfold small at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left N Q) with h | h <;> omega

lemma ferm_sound (N : ℕ) (h : ferm N = true) : ¬ N.Prime := by
  intro hp
  unfold ferm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  apply h2
  haveI : Fact N.Prime := ⟨hp⟩
  have key : ((go N N 13000 1 : ℕ) : ZMod N) = ((2 : ℕ) : ZMod N) := by
    rw [go_cast, Nat.mod_eq_of_lt h1, Nat.cast_one, one_pow, one_mul]
    exact (ZMod.pow_card (2 : ZMod N)).trans (by norm_num)
  have := congrArg ZMod.val key
  rwa [ZMod.val_natCast, ZMod.val_natCast] at this

lemma test_sound (f : ℕ → Bool) (hf : ∀ M, f M = true → ¬ M.Prime) (N : ℕ)
    (h : test f N = true) : ¬ N.Prime := by
  cases N with
  | zero => exact Nat.not_prime_zero
  | succ k => exact hf (k+1) h

def chk (n : ℕ) : Bool :=
  test small (n.doubleFactorial - 8) || test small (n.doubleFactorial + 8) ||
  test ferm (n.doubleFactorial - 8) || test ferm (n.doubleFactorial + 8)

def block (j : ℕ) : Bool :=
  (List.range 23).all (fun i => chk (1287 + 4 * (23 * j + i)))

lemma b0 : block 0 = true := by decide +kernel
lemma b1 : block 1 = true := by decide +kernel
lemma b2 : block 2 = true := by decide +kernel
lemma b3 : block 3 = true := by decide +kernel
lemma b4 : block 4 = true := by decide +kernel
lemma b5 : block 5 = true := by decide +kernel
lemma b6 : block 6 = true := by decide +kernel
lemma b7 : block 7 = true := by decide +kernel
lemma b8 : block 8 = true := by decide +kernel
lemma b9 : block 9 = true := by decide +kernel
lemma b10 : block 10 = true := by decide +kernel
lemma b11 : block 11 = true := by decide +kernel
lemma b12 : block 12 = true := by decide +kernel
lemma b13 : block 13 = true := by decide +kernel

end OMA.P_oeis_a124247_H1

open OMA.P_oeis_a124247_H1 in
-- Target step: oeis-a124247.R1.H2.R1.H2.R1.H2.R1.H1
theorem OMA.solution : OMA.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1.H1
  intro n hlo hhi hmod hin
  unfold OMA.S_oeis_a124247.InSeq at hin
  obtain ⟨hp, hq, -⟩ := hin
  have hall : ∀ j < 14, block j = true := by
    intro j hj
    interval_cases j
    exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]
  have hb := hall ((n - 1287) / 4 / 23) (by omega)
  unfold block at hb
  rw [List.all_eq_true] at hb
  have h := hb ((n - 1287) / 4 % 23) (List.mem_range.mpr (by omega))
  have e : 1287 + 4 * (23 * ((n - 1287) / 4 / 23) + (n - 1287) / 4 % 23) = n := by omega
  rw [e] at h
  unfold chk at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  exacts [test_sound _ small_sound _ h hp, test_sound _ small_sound _ h hq,
    test_sound _ ferm_sound _ h hp, test_sound _ ferm_sound _ h hq]
