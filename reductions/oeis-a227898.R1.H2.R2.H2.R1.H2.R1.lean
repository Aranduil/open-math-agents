import OMAReductions.R_oeis_a227898_R1_H2_R2_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a227898.R1.H2.R2.H2.R1 at m = 601 (cases in [452, 601]). -/

namespace OMA.R_oeis_a227898_R1_H2_R2_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_452 : ∃ a b : ℕ, ((a + b = 452 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 452 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 452 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 452 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 448, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1813073 3 [2, 2, 2, 2, 47, 2411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_453 : ∃ a b : ℕ, ((a + b = 453 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 453 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 453 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 453 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 451, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1831969 7 [2, 2, 2, 2, 2, 3, 3, 6361] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_454 : ∃ a b : ℕ, ((a + b = 454 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 454 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 454 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 454 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 450, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1823863 3 [2, 3, 17, 17881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_455 : ∃ a b : ℕ, ((a + b = 455 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 455 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 455 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 455 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 453, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1848247 3 [2, 3, 308041] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_456 : ∃ a b : ℕ, ((a + b = 456 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 456 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 456 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 456 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨32, 424, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1619353 5 [2, 2, 2, 3, 3, 3, 3, 3, 7, 7, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_457 : ∃ a b : ℕ, ((a + b = 457 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 457 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 457 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 457 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 451, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1837397 2 [2, 2, 11, 41759] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_458 : ∃ a b : ℕ, ((a + b = 458 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 458 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 458 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 458 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 456, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1872799 3 [2, 3, 23, 41, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_459 : ∃ a b : ℕ, ((a + b = 459 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 459 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 459 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 459 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 455, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1870067 2 [2, 11, 167, 509] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_460 : ∃ a b : ℕ, ((a + b = 460 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 460 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 460 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 460 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 458, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1894757 2 [2, 2, 19, 107, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_461 : ∃ a b : ℕ, ((a + b = 461 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 461 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 461 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 461 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 457, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1886513 3 [2, 2, 2, 2, 157, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_462 : ∃ a b : ℕ, ((a + b = 462 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 462 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 462 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 462 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 460, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1911311 37 [2, 5, 17, 11243] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_463 : ∃ a b : ℕ, ((a + b = 463 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 463 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 463 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 463 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 455, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1870079 7 [2, 7, 223, 599] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_464 : ∃ a b : ℕ, ((a + b = 464 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 464 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 464 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 464 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 460, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1911317 2 [2, 2, 11, 11, 11, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_465 : ∃ a b : ℕ, ((a + b = 465 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 465 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 465 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 465 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 453, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1848277 6 [2, 2, 3, 3, 51341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_466 : ∃ a b : ℕ, ((a + b = 466 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 466 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 466 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 466 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 454, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1856443 2 [2, 3, 7, 44201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_467 : ∃ a b : ℕ, ((a + b = 467 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 467 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 467 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 467 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 453, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1853723 2 [2, 13, 83, 859] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_468 : ∃ a b : ℕ, ((a + b = 468 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 468 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 468 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 468 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 466, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1955809 13 [2, 2, 2, 2, 2, 3, 3, 6791] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_469 : ∃ a b : ℕ, ((a + b = 469 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 469 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 469 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 469 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 463, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1936289 3 [2, 2, 2, 2, 2, 60509] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_470 : ∃ a b : ℕ, ((a + b = 470 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 470 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 470 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 470 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 468, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1972627 2 [2, 3, 163, 2017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_471 : ∃ a b : ℕ, ((a + b = 471 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 471 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 471 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 471 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 461, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1914103 3 [2, 3, 3, 43, 2473] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_472 : ∃ a b : ℕ, ((a + b = 472 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 472 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 472 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 472 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 470, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1989517 2 [2, 2, 3, 29, 5717] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_473 : ∃ a b : ℕ, ((a + b = 473 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 473 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 473 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 473 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 467, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1969829 2 [2, 2, 7, 70351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_474 : ∃ a b : ℕ, ((a + b = 474 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 474 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 474 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 474 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 472, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2012147 2 [2, 61, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_475 : ∃ a b : ℕ, ((a + b = 475 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 475 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 475 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 475 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨50, 425, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1627051 2 [2, 3, 5, 5, 10847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_476 : ∃ a b : ℕ, ((a + b = 476 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 476 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 476 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 476 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨33, 442, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 1765013 2 [2, 2, 97, 4549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_477 : ∃ a b : ℕ, ((a + b = 477 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 477 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 477 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 477 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 475, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2032057 5 [2, 2, 2, 3, 3, 13, 13, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_478 : ∃ a b : ℕ, ((a + b = 478 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 478 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 478 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 478 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 472, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2012159 7 [2, 197, 5107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_479 : ∃ a b : ℕ, ((a + b = 479 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 479 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 479 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 479 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 473, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2020679 11 [2, 11, 53, 1733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_480 : ∃ a b : ℕ, ((a + b = 480 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 480 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 480 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 480 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 468, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1972657 10 [2, 2, 2, 2, 3, 3, 7, 19, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_481 : ∃ a b : ℕ, ((a + b = 481 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 481 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 481 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 481 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 477, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2054933 2 [2, 2, 11, 46703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_482 : ∃ a b : ℕ, ((a + b = 482 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 482 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 482 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 482 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 478, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2063543 5 [2, 13, 79367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_483 : ∃ a b : ℕ, ((a + b = 483 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 483 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 483 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 483 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 479, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2066419 2 [2, 3, 3, 3, 17, 2251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_484 : ∃ a b : ℕ, ((a + b = 484 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 484 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 484 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 484 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 482, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2092369 7 [2, 2, 2, 2, 3, 43591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_485 : ∃ a b : ℕ, ((a + b = 485 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 485 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 485 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 485 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 483, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2106857 3 [2, 2, 2, 53, 4969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_486 : ∃ a b : ℕ, ((a + b = 486 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 486 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 486 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 486 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 474, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2023543 3 [2, 3, 3, 3, 3, 12491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_487 : ∃ a b : ℕ, ((a + b = 487 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 487 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 487 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 487 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨22, 465, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 1947487 3 [2, 3, 17, 61, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_488 : ∃ a b : ℕ, ((a + b = 488 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 488 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 488 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 488 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 484, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2109769 11 [2, 2, 2, 3, 17, 5171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_489 : ∃ a b : ℕ, ((a + b = 489 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 489 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 489 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 489 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 479, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2066437 6 [2, 2, 3, 3, 61, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_490 : ∃ a b : ℕ, ((a + b = 490 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 490 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 490 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 490 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 476, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2046371 2 [2, 5, 43, 4759] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_491 : ∃ a b : ℕ, ((a + b = 491 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 491 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 491 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 491 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 489, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2153563 2 [2, 3, 151, 2377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_492 : ∃ a b : ℕ, ((a + b = 492 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 492 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 492 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 492 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 480, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2075077 2 [2, 2, 3, 3, 57641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_493 : ∃ a b : ℕ, ((a + b = 493 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 493 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 493 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 493 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 487, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2141849 3 [2, 2, 2, 79, 3389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_494 : ∃ a b : ℕ, ((a + b = 494 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 494 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 494 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 494 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 488, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2150639 7 [2, 7, 23, 6679] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_495 : ∃ a b : ℕ, ((a + b = 495 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 495 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 495 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 495 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 493, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2194847 5 [2, 1097423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩⟩
private theorem exists_496 : ∃ a b : ℕ, ((a + b = 496 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 496 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 496 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 496 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 492, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2185973 2 [2, 2, 137, 3989] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_497 : ∃ a b : ℕ, ((a + b = 497 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 497 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 497 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 497 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 489, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2159453 2 [2, 2, 539863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_498 : ∃ a b : ℕ, ((a + b = 498 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 498 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 498 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 498 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 496, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2215639 3 [2, 3, 3, 123091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_499 : ∃ a b : ℕ, ((a + b = 499 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 499 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 499 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 499 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 495, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2206723 2 [2, 3, 7, 52541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_500 : ∃ a b : ℕ, ((a + b = 500 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 500 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 500 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 500 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 498, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2233537 5 [2, 2, 2, 2, 2, 2, 3, 11633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_501 : ∃ a b : ℕ, ((a + b = 501 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 501 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 501 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 501 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 495, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2212673 3 [2, 2, 2, 2, 2, 2, 7, 11, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_502 : ∃ a b : ℕ, ((a + b = 502 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 502 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 502 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 502 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 500, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2257511 7 [2, 5, 225751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_503 : ∃ a b : ℕ, ((a + b = 503 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 503 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 503 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 503 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 501, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2260519 3 [2, 3, 13, 73, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_504 : ∃ a b : ℕ, ((a + b = 504 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 504 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 504 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 504 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 492, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2180089 11 [2, 2, 2, 3, 3, 3, 10093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_505 : ∃ a b : ℕ, ((a + b = 505 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 505 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 505 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 505 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 503, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2284637 2 [2, 2, 19, 23, 1307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_506 : ∃ a b : ℕ, ((a + b = 506 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 506 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 506 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 506 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 502, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2275583 5 [2, 41, 27751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_507 : ∃ a b : ℕ, ((a + b = 507 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 507 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 507 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 507 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 505, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2296747 2 [2, 3, 3, 127597] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_508 : ∃ a b : ℕ, ((a + b = 508 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 508 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 508 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 508 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 504, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2287669 6 [2, 2, 3, 190639] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_509 : ∃ a b : ℕ, ((a + b = 509 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 509 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 509 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 509 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 507, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2321057 3 [2, 2, 2, 2, 2, 72533] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_510 : ∃ a b : ℕ, ((a + b = 510 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 510 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 510 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 510 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 506, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2311931 6 [2, 5, 47, 4919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_511 : ∃ a b : ℕ, ((a + b = 511 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 511 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 511 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 511 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 497, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2230583 5 [2, 37, 43, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_512 : ∃ a b : ℕ, ((a + b = 512 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 512 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 512 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 512 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 510, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2342437 2 [2, 2, 3, 195203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_513 : ∃ a b : ℕ, ((a + b = 513 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 513 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 513 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 513 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 501, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2260549 6 [2, 2, 3, 3, 3, 3, 6977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_514 : ∃ a b : ℕ, ((a + b = 514 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 514 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 514 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 514 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 510, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2342443 2 [2, 3, 390407] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_515 : ∃ a b : ℕ, ((a + b = 515 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 515 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 515 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 515 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 501, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2266571 6 [2, 5, 226657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_516 : ∃ a b : ℕ, ((a + b = 516 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 516 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 516 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 516 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 512, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2366993 3 [2, 2, 2, 2, 147937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_517 : ∃ a b : ℕ, ((a + b = 517 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 517 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 517 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 517 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 515, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2394761 3 [2, 2, 2, 5, 19, 23, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_518 : ∃ a b : ℕ, ((a + b = 518 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 518 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 518 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 518 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 510, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2348579 2 [2, 359, 3271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_519 : ∃ a b : ℕ, ((a + b = 519 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 519 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 519 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 519 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 517, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2407159 3 [2, 3, 3, 3, 3, 3, 3, 13, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_520 : ∃ a b : ℕ, ((a + b = 520 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 520 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 520 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 520 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 518, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2422697 3 [2, 2, 2, 302837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_521 : ∃ a b : ℕ, ((a + b = 521 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 521 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 521 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 521 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 517, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2413373 3 [2, 2, 13, 46411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_522 : ∃ a b : ℕ, ((a + b = 522 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 522 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 522 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 522 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 518, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2422703 5 [2, 211, 5741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_523 : ∃ a b : ℕ, ((a + b = 523 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 523 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 523 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 523 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 517, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2413379 2 [2, 11, 163, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_524 : ∃ a b : ℕ, ((a + b = 524 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 524 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 524 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 524 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 522, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2460197 2 [2, 2, 19, 32371] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_525 : ∃ a b : ℕ, ((a + b = 525 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 525 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 525 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 525 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 511, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2357801 3 [2, 2, 2, 5, 5, 11789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_526 : ∃ a b : ℕ, ((a + b = 526 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 526 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 526 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 526 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 506, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2305903 5 [2, 3, 384317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_527 : ∃ a b : ℕ, ((a + b = 527 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 527 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 527 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 527 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 521, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2450807 5 [2, 37, 33119] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_528 : ∃ a b : ℕ, ((a + b = 528 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 528 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 528 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 528 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 526, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2491669 2 [2, 2, 3, 3, 3, 23071] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_529 : ∃ a b : ℕ, ((a + b = 529 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 529 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 529 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 529 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 523, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2469629 11 [2, 2, 7, 193, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_530 : ∃ a b : ℕ, ((a + b = 530 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 530 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 530 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 530 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 526, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2497991 11 [2, 5, 11, 22709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_531 : ∃ a b : ℕ, ((a + b = 531 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 531 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 531 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 531 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨22, 509, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2333323 2 [2, 3, 3, 129629] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_532 : ∃ a b : ℕ, ((a + b = 532 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 532 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 532 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 532 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 530, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2529697 5 [2, 2, 2, 2, 2, 3, 13, 2027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_533 : ∃ a b : ℕ, ((a + b = 533 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 533 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 533 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 533 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 529, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2526521 6 [2, 2, 2, 5, 83, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_534 : ∃ a b : ℕ, ((a + b = 534 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 534 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 534 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 534 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 530, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2536067 2 [2, 13, 103, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_535 : ∃ a b : ℕ, ((a + b = 535 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 535 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 535 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 535 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 523, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2463367 7 [2, 3, 410561] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_536 : ∃ a b : ℕ, ((a + b = 536 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 536 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 536 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 536 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 532, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2555213 2 [2, 2, 11, 58073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_537 : ∃ a b : ℕ, ((a + b = 537 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 537 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 537 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 537 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 535, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2584061 2 [2, 2, 5, 47, 2749] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_538 : ∃ a b : ℕ, ((a + b = 538 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 538 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 538 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 538 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 536, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2587279 3 [2, 3, 431213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_539 : ∃ a b : ℕ, ((a + b = 539 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 539 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 539 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 539 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 533, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2564819 2 [2, 29, 44221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_540 : ∃ a b : ℕ, ((a + b = 540 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 540 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 540 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 540 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 538, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2613077 2 [2, 2, 23, 28403] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_541 : ∃ a b : ℕ, ((a + b = 541 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 541 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 541 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 541 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨15, 525, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2488553 3 [2, 2, 2, 11, 28279] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_542 : ∃ a b : ℕ, ((a + b = 542 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 542 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 542 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 542 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 540, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2626027 2 [2, 3, 13, 131, 257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_543 : ∃ a b : ℕ, ((a + b = 543 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 543 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 543 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 543 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 535, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2584079 7 [2, 7, 184577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_544 : ∃ a b : ℕ, ((a + b = 544 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 544 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 544 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 544 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 532, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2548849 17 [2, 2, 2, 2, 3, 53101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_545 : ∃ a b : ℕ, ((a + b = 545 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 545 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 545 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 545 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 543, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2661797 2 [2, 2, 61, 10909] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_546 : ∃ a b : ℕ, ((a + b = 546 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 546 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 546 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 546 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 544, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2665063 3 [2, 3, 3, 3, 3, 16451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_547 : ∃ a b : ℕ, ((a + b = 547 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 547 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 547 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 547 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 535, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2577667 5 [2, 3, 7, 13, 4721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_548 : ∃ a b : ℕ, ((a + b = 548 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 548 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 548 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 548 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 542, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2652029 2 [2, 2, 663007] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_549 : ∃ a b : ℕ, ((a + b = 549 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 549 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 549 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 549 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 545, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2681417 3 [2, 2, 2, 571, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_550 : ∃ a b : ℕ, ((a + b = 550 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 550 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 550 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 550 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 546, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2691251 6 [2, 5, 5, 5, 5, 2153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_551 : ∃ a b : ℕ, ((a + b = 551 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 551 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 551 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 551 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 549, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2714263 3 [2, 3, 452377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_552 : ∃ a b : ℕ, ((a + b = 552 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 552 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 552 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 552 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 548, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2704393 5 [2, 2, 2, 3, 3, 37561] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_553 : ∃ a b : ℕ, ((a + b = 553 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 553 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 553 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 553 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 547, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2701109 2 [2, 2, 107, 6311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_554 : ∃ a b : ℕ, ((a + b = 554 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 554 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 554 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 554 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨22, 532, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2548879 6 [2, 3, 17, 24989] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_555 : ∃ a b : ℕ, ((a + b = 555 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 555 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 555 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 555 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 553, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2760587 2 [2, 19, 72647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_556 : ∃ a b : ℕ, ((a + b = 556 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 556 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 556 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 556 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 544, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2665093 2 [2, 2, 3, 19, 11689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_557 : ∃ a b : ℕ, ((a + b = 557 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 557 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 557 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 557 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 543, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2661833 3 [2, 2, 2, 332729] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_558 : ∃ a b : ℕ, ((a + b = 558 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 558 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 558 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 558 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 554, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2770571 6 [2, 5, 11, 89, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_559 : ∃ a b : ℕ, ((a + b = 559 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 559 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 559 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 559 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 557, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2800607 5 [2, 1400303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩⟩
private theorem exists_560 : ∃ a b : ℕ, ((a + b = 560 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 560 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 560 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 560 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 558, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2810657 3 [2, 2, 2, 2, 2, 87833] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_561 : ∃ a b : ℕ, ((a + b = 561 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 561 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 561 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 561 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 559, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2814013 2 [2, 2, 3, 3, 78167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_562 : ∃ a b : ℕ, ((a + b = 562 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 562 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 562 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 562 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 558, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2810663 5 [2, 79, 17789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_563 : ∃ a b : ℕ, ((a + b = 563 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 563 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 563 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 563 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 561, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2834179 2 [2, 3, 71, 6653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_564 : ∃ a b : ℕ, ((a + b = 564 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 564 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 564 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 564 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 552, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2744029 2 [2, 2, 3, 3, 7, 10889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_565 : ∃ a b : ℕ, ((a + b = 565 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 565 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 565 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 565 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 559, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2820737 3 [2, 2, 2, 2, 2, 2, 2, 22037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_566 : ∃ a b : ℕ, ((a + b = 566 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 566 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 566 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 566 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 556, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2783923 2 [2, 3, 463987] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_567 : ∃ a b : ℕ, ((a + b = 567 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 567 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 567 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 567 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 565, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2874727 3 [2, 3, 3, 159707] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_568 : ∃ a b : ℕ, ((a + b = 568 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 568 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 568 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 568 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 564, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2864569 13 [2, 2, 2, 3, 7, 17, 17, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_569 : ∃ a b : ℕ, ((a + b = 569 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 569 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 569 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 569 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 565, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2874733 2 [2, 2, 3, 7, 7, 4889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_570 : ∃ a b : ℕ, ((a + b = 570 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 570 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 570 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 570 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨5, 564, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2871347 2 [2, 239, 6007] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_571 : ∃ a b : ℕ, ((a + b = 571 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 571 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 571 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 571 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 561, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2834203 2 [2, 3, 7, 67481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_572 : ∃ a b : ℕ, ((a + b = 572 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 572 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 572 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 572 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 570, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2925817 5 [2, 2, 2, 3, 121909] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_573 : ∃ a b : ℕ, ((a + b = 573 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 573 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 573 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 573 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 553, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2754001 11 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_574 : ∃ a b : ℕ, ((a + b = 574 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 574 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 574 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 574 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨15, 558, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2810699 2 [2, 11, 251, 509] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_575 : ∃ a b : ℕ, ((a + b = 575 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 575 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 575 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 575 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 573, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2963567 5 [2, 1481783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩⟩
private theorem exists_576 : ∃ a b : ℕ, ((a + b = 576 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 576 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 576 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 576 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 566, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2884933 2 [2, 2, 3, 3, 127, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_577 : ∃ a b : ℕ, ((a + b = 577 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 577 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 577 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 577 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 573, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2956693 2 [2, 2, 3, 246391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_578 : ∃ a b : ℕ, ((a + b = 578 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 578 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 578 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 578 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨7, 570, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2932679 7 [2, 7, 209477] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_579 : ∃ a b : ℕ, ((a + b = 579 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 579 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 579 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 579 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 577, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3005027 2 [2, 227, 6619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_580 : ∃ a b : ℕ, ((a + b = 580 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 580 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 580 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 580 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 578, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3015437 2 [2, 2, 753859] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_581 : ∃ a b : ℕ, ((a + b = 581 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 581 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 581 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 581 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 577, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3005033 3 [2, 2, 2, 149, 2521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_582 : ∃ a b : ℕ, ((a + b = 582 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 582 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 582 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 582 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 570, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2925847 3 [2, 3, 3, 7, 11, 2111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_583 : ∃ a b : ℕ, ((a + b = 583 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 583 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 583 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 583 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨3, 579, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3025871 7 [2, 5, 302587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_584 : ∃ a b : ℕ, ((a + b = 584 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 584 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 584 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 584 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 572, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2946409 13 [2, 2, 2, 3, 293, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_585 : ∃ a b : ℕ, ((a + b = 585 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 585 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 585 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 585 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 571, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2942981 2 [2, 2, 5, 37, 41, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_586 : ∃ a b : ℕ, ((a + b = 586 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 586 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 586 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 586 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨15, 570, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2932703 5 [2, 53, 73, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_587 : ∃ a b : ℕ, ((a + b = 587 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 587 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 587 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 587 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨4, 583, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 3060763 5 [2, 3, 510127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_588 : ∃ a b : ℕ, ((a + b = 588 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 588 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 588 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 588 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨10, 578, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 3008521 11 [2, 2, 2, 3, 3, 5, 61, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_589 : ∃ a b : ℕ, ((a + b = 589 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 589 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 589 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 589 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 587, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3109937 3 [2, 2, 2, 2, 194371] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_590 : ∃ a b : ℕ, ((a + b = 590 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 590 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 590 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 590 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 588, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3120527 5 [2, 1560263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩⟩
private theorem exists_591 : ∃ a b : ℕ, ((a + b = 591 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 591 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 591 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 591 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 589, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 3124063 3 [2, 3, 3, 3, 57853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_592 : ∃ a b : ℕ, ((a + b = 592 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 592 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 592 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 592 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨17, 574, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2973953 3 [2, 2, 2, 2, 2, 2, 2, 2, 11617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_593 : ∃ a b : ℕ, ((a + b = 593 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 593 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 593 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 593 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨20, 573, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 2956741 2 [2, 2, 3, 5, 49279] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_594 : ∃ a b : ℕ, ((a + b = 594 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 594 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 594 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 594 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 592, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3163067 2 [2, 1581533] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩⟩
private theorem exists_595 : ∃ a b : ℕ, ((a + b = 595 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 595 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 595 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 595 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 593, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 3166627 2 [2, 3, 29, 18199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_596 : ∃ a b : ℕ, ((a + b = 596 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 596 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 596 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 596 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨13, 582, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3057293 2 [2, 2, 7, 137, 797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_597 : ∃ a b : ℕ, ((a + b = 597 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 597 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 597 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 597 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 595, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3195161 3 [2, 2, 2, 5, 23, 23, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_598 : ∃ a b : ℕ, ((a + b = 598 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 598 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 598 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 598 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨2, 596, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 3198739 2 [2, 3, 41, 13003] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_599 : ∃ a b : ℕ, ((a + b = 599 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 599 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 599 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 599 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨12, 587, Or.inl ⟨by norm_num, by norm_num, (by norm_num), (by norm_num), (lucas_prime 3102919 6 [2, 3, 7, 13, 5683] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_600 : ∃ a b : ℕ, ((a + b = 600 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 600 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 600 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 600 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨1, 598, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 3227417 3 [2, 2, 2, 17, 19, 1249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_601 : ∃ a b : ℕ, ((a + b = 601 ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 601 + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = 601 ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 601 + 1 + (3 * b + 2) ^ 2).Prime)) :=
  ⟨55, 545, Or.inr ⟨by norm_num, (by norm_num), (by norm_num), (lucas_prime 2681573 2 [2, 2, 29, 23117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩

private theorem block_452_476 (m : ℕ) (hlo : 452 ≤ m) (hhi : m ≤ 476) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
private theorem block_477_501 (m : ℕ) (hlo : 477 ≤ m) (hhi : m ≤ 501) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
  · exact exists_501
private theorem block_502_526 (m : ℕ) (hlo : 502 ≤ m) (hhi : m ≤ 526) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
private theorem block_527_551 (m : ℕ) (hlo : 527 ≤ m) (hhi : m ≤ 551) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
private theorem block_552_576 (m : ℕ) (hlo : 552 ≤ m) (hhi : m ≤ 576) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
private theorem block_577_601 (m : ℕ) (hlo : 577 ≤ m) (hhi : m ≤ 601) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601

private theorem of_range (m : ℕ) (hlo : 452 ≤ m) (hN : m ≤ 601) :
    ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime)) := by
  rcases Nat.lt_or_ge m 477 with h477 | h477
  · exact block_452_476 m hlo (Nat.lt_succ_iff.mp h477)
  rcases Nat.lt_or_ge m 502 with h502 | h502
  · exact block_477_501 m h477 (Nat.lt_succ_iff.mp h502)
  rcases Nat.lt_or_ge m 527 with h527 | h527
  · exact block_502_526 m h502 (Nat.lt_succ_iff.mp h527)
  rcases Nat.lt_or_ge m 552 with h552 | h552
  · exact block_527_551 m h527 (Nat.lt_succ_iff.mp h552)
  rcases Nat.lt_or_ge m 577 with h577 | h577
  · exact block_552_576 m h552 (Nat.lt_succ_iff.mp h577)
  exact block_577_601 m h577 hN

def H1 : Prop := ∀ m : ℕ, 451 < m → m ≤ 601 → ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime))

def H2 : Prop := ∀ m : ℕ, 601 < m → ∃ a b : ℕ, ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 1 + (3 * b) ^ 2).Prime) ∨ (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 1 + (3 * b + 2) ^ 2).Prime))

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 452 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 601
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H2_R1_H2_R1
