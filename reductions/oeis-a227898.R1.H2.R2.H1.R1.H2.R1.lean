import OMAReductions.R_oeis_a227898_R1_H2_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a227898.R1.H2.R2.H1.R1 at m = 601 (cases in [452, 601]). -/

namespace OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1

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

private theorem exists_452 : ∃ a b : ℕ, a + b = 452 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 452 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 452 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 430, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1670623 5 [2, 3, 278437] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_453 : ∃ a b : ℕ, a + b = 453 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 453 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 453 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 452, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1842811 11 [2, 3, 5, 19, 53, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_454 : ∃ a b : ℕ, a + b = 454 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 454 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 454 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 449, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1818469 2 [2, 2, 3, 3, 50513] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_455 : ∃ a b : ℕ, a + b = 455 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 455 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 455 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 451, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1837393 5 [2, 2, 2, 2, 3, 101, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_456 : ∃ a b : ℕ, a + b = 456 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 456 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 456 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 443, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1770271 3 [2, 3, 5, 59009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_457 : ∃ a b : ℕ, a + b = 457 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 457 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 457 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 444, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1778263 3 [2, 3, 296377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_458 : ∃ a b : ℕ, a + b = 458 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 458 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 458 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 456, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1878277 2 [2, 2, 3, 193, 811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_459 : ∃ a b : ℕ, a + b = 459 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 459 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 459 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 457, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1886509 2 [2, 2, 3, 3, 13, 29, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_460 : ∃ a b : ℕ, a + b = 460 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 460 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 460 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 459, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1900267 2 [2, 3, 19, 79, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_461 : ∃ a b : ℕ, a + b = 461 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 461 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 461 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨33, 428, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1652611 7 [2, 3, 5, 31, 1777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_462 : ∃ a b : ℕ, a + b = 462 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 462 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 462 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 459, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1900273 5 [2, 2, 2, 2, 3, 11, 59, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_463 : ∃ a b : ℕ, a + b = 463 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 463 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 463 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 458, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1892017 5 [2, 2, 2, 2, 3, 3, 7, 1877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_464 : ∃ a b : ℕ, a + b = 464 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 464 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 464 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 460, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1911319 6 [2, 3, 157, 2029] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_465 : ∃ a b : ℕ, a + b = 465 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 465 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 465 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 452, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1842847 3 [2, 3, 101, 3041] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_466 : ∃ a b : ℕ, a + b = 466 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 466 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 466 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 461, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1916857 5 [2, 2, 2, 3, 3, 79, 337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_467 : ∃ a b : ℕ, a + b = 467 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 467 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 467 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 465, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1953013 2 [2, 2, 3, 162751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_468 : ∃ a b : ℕ, a + b = 468 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 468 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 468 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 467, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1967011 2 [2, 3, 5, 173, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_469 : ∃ a b : ℕ, a + b = 469 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 469 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 469 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 467, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1969819 2 [2, 3, 328303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_470 : ∃ a b : ℕ, a + b = 470 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 470 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 470 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 466, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1961413 2 [2, 2, 3, 79, 2069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_471 : ∃ a b : ℕ, a + b = 471 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 471 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 471 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 470, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1992337 5 [2, 2, 2, 2, 3, 41507] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_472 : ∃ a b : ℕ, a + b = 472 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 472 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 472 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 467, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1967023 3 [2, 3, 3, 109279] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_473 : ∃ a b : ℕ, a + b = 473 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 473 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 473 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 472, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2009311 6 [2, 3, 5, 66977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_474 : ∃ a b : ℕ, a + b = 474 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 474 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 474 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 469, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1983889 7 [2, 2, 2, 2, 3, 3, 23, 599] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_475 : ∃ a b : ℕ, a + b = 475 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 475 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 475 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 472, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2009317 2 [2, 2, 3, 167443] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_476 : ∃ a b : ℕ, a + b = 476 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 476 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 476 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 474, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2029207 3 [2, 3, 127, 2663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_477 : ∃ a b : ℕ, a + b = 477 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 477 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 477 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 465, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1953043 2 [2, 3, 7, 7, 7, 13, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_478 : ∃ a b : ℕ, a + b = 478 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 478 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 478 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 475, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2034913 5 [2, 2, 2, 2, 2, 3, 11, 41, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_479 : ∃ a b : ℕ, a + b = 479 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 479 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 479 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 466, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1958641 7 [2, 2, 2, 2, 3, 5, 8161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_480 : ∃ a b : ℕ, a + b = 480 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 480 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 480 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 478, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2063539 2 [2, 3, 3, 114641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_481 : ∃ a b : ℕ, a + b = 481 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 481 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 481 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 478, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2060671 6 [2, 3, 5, 149, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_482 : ∃ a b : ℕ, a + b = 482 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 482 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 482 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 472, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2012173 5 [2, 2, 3, 73, 2297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_483 : ∃ a b : ℕ, a + b = 483 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 483 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 483 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 473, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2020693 2 [2, 2, 3, 168391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_484 : ∃ a b : ℕ, a + b = 484 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 484 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 484 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨35, 449, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 1818559 3 [2, 3, 3, 3, 7, 17, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_485 : ∃ a b : ℕ, a + b = 485 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 485 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 485 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 480, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2077939 2 [2, 3, 3, 67, 1723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_486 : ∃ a b : ℕ, a + b = 486 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 486 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 486 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 483, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2103961 11 [2, 2, 2, 3, 5, 89, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_487 : ∃ a b : ℕ, a + b = 487 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 487 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 487 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 475, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2037793 5 [2, 2, 2, 2, 2, 3, 21227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_488 : ∃ a b : ℕ, a + b = 488 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 488 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 488 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 485, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2121403 2 [2, 3, 353567] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_489 : ∃ a b : ℕ, a + b = 489 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 489 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 489 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 485, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2124319 3 [2, 3, 7, 37, 1367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_490 : ∃ a b : ℕ, a + b = 490 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 490 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 490 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 483, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2103973 2 [2, 2, 3, 13, 13487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_491 : ∃ a b : ℕ, a + b = 491 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 491 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 491 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 469, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 1986757 2 [2, 2, 3, 17, 9739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_492 : ∃ a b : ℕ, a + b = 492 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 492 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 492 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 490, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2168263 3 [2, 3, 3, 3, 40153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_493 : ∃ a b : ℕ, a + b = 493 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 493 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 493 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 490, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2165323 3 [2, 3, 167, 2161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_494 : ∃ a b : ℕ, a + b = 494 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 494 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 494 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 481, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2086621 7 [2, 2, 3, 5, 83, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_495 : ∃ a b : ℕ, a + b = 495 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 495 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 495 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 494, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2200777 5 [2, 2, 2, 3, 107, 857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_496 : ∃ a b : ℕ, a + b = 496 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 496 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 496 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 495, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2209687 5 [2, 3, 257, 1433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_497 : ∃ a b : ℕ, a + b = 497 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 497 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 497 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 495, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2212663 3 [2, 3, 239, 1543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_498 : ∃ a b : ℕ, a + b = 498 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 498 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 498 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 495, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2209693 2 [2, 2, 3, 89, 2069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_499 : ∃ a b : ℕ, a + b = 499 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 499 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 499 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 497, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2230549 2 [2, 2, 3, 269, 691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_500 : ∃ a b : ℕ, a + b = 500 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 500 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 500 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 498, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2239519 3 [2, 3, 127, 2939] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_501 : ∃ a b : ℕ, a + b = 501 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 501 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 501 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 500, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2254507 5 [2, 3, 17, 23, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_502 : ∃ a b : ℕ, a + b = 502 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 502 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 502 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 490, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2168293 5 [2, 2, 3, 7, 83, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_503 : ∃ a b : ℕ, a + b = 503 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 503 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 503 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 500, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2254513 10 [2, 2, 2, 2, 3, 13, 3613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_504 : ∃ a b : ℕ, a + b = 504 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 504 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 504 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 501, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2263531 3 [2, 3, 5, 197, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_505 : ∃ a b : ℕ, a + b = 505 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 505 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 505 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 493, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2194879 6 [2, 3, 7, 52259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_506 : ∃ a b : ℕ, a + b = 506 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 506 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 506 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 494, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2203777 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 1913] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_507 : ∃ a b : ℕ, a + b = 507 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 507 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 507 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 494, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2200813 2 [2, 2, 3, 241, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_508 : ∃ a b : ℕ, a + b = 508 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 508 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 508 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 505, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2299783 13 [2, 3, 383297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_509 : ∃ a b : ℕ, a + b = 509 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 509 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 509 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 499, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2248531 2 [2, 3, 5, 241, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_510 : ∃ a b : ℕ, a + b = 510 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 510 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 510 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 505, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2299789 2 [2, 2, 3, 3, 193, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_511 : ∃ a b : ℕ, a + b = 511 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 511 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 511 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 506, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2308897 5 [2, 2, 2, 2, 2, 3, 3, 8017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_512 : ∃ a b : ℕ, a + b = 512 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 512 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 512 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 499, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2245543 3 [2, 3, 13, 28789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_513 : ∃ a b : ℕ, a + b = 513 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 513 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 513 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 506, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2308903 3 [2, 3, 384817] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_514 : ∃ a b : ℕ, a + b = 514 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 514 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 514 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 512, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2366989 2 [2, 2, 3, 13, 15173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_515 : ∃ a b : ℕ, a + b = 515 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 515 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 515 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 513, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2376229 2 [2, 2, 3, 71, 2789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_516 : ∃ a b : ℕ, a + b = 516 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 516 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 516 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 503, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2281651 3 [2, 3, 5, 5, 7, 41, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_517 : ∃ a b : ℕ, a + b = 517 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 517 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 517 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 502, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2272603 2 [2, 3, 521, 727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_518 : ∃ a b : ℕ, a + b = 518 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 518 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 518 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 506, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2311957 6 [2, 2, 3, 3, 3, 21407] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_519 : ∃ a b : ℕ, a + b = 519 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 519 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 519 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 507, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2321089 23 [2, 2, 2, 2, 2, 2, 3, 7, 11, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_520 : ∃ a b : ℕ, a + b = 520 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 520 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 520 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 518, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2422699 2 [2, 3, 403783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_521 : ∃ a b : ℕ, a + b = 521 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 521 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 521 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 511, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2357791 3 [2, 3, 5, 78593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_522 : ∃ a b : ℕ, a + b = 522 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 522 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 522 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 517, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2410273 10 [2, 2, 2, 2, 2, 3, 3, 8369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_523 : ∃ a b : ℕ, a + b = 523 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 523 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 523 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 518, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2419597 5 [2, 2, 3, 3, 67211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_524 : ∃ a b : ℕ, a + b = 524 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 524 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 524 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 512, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2367019 3 [2, 3, 3, 131501] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_525 : ∃ a b : ℕ, a + b = 525 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 525 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 525 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 518, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2419603 3 [2, 3, 403267] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_526 : ∃ a b : ℕ, a + b = 526 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 526 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 526 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 523, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2466481 7 [2, 2, 2, 2, 3, 5, 43, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_527 : ∃ a b : ℕ, a + b = 527 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 527 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 527 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 522, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2457073 5 [2, 2, 2, 2, 3, 3, 113, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_528 : ∃ a b : ℕ, a + b = 528 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 528 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 528 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 513, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2373187 3 [2, 3, 23, 29, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_529 : ∃ a b : ℕ, a + b = 529 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 529 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 529 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 526, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2494831 12 [2, 3, 5, 13, 6397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_530 : ∃ a b : ℕ, a + b = 530 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 530 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 530 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 529, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2523337 5 [2, 2, 2, 3, 47, 2237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_531 : ∃ a b : ℕ, a + b = 531 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 531 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 531 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 519, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2432077 2 [2, 2, 3, 19, 10667] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_532 : ∃ a b : ℕ, a + b = 532 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 532 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 532 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 529, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2523343 5 [2, 3, 420557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_533 : ∃ a b : ℕ, a + b = 533 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 533 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 533 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 530, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2532883 2 [2, 3, 11, 38377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_534 : ∃ a b : ℕ, a + b = 534 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 534 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 534 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 527, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2504329 23 [2, 2, 2, 3, 104347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_535 : ∃ a b : ℕ, a + b = 535 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 535 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 535 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 531, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2545633 5 [2, 2, 2, 2, 2, 3, 3, 8839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_536 : ∃ a b : ℕ, a + b = 536 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 536 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 536 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 535, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2580847 3 [2, 3, 19, 22639] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_537 : ∃ a b : ℕ, a + b = 537 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 537 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 537 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨20, 517, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2413423 5 [2, 3, 3, 3, 11, 17, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_538 : ∃ a b : ℕ, a + b = 538 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 538 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 538 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 537, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2600161 17 [2, 2, 2, 2, 2, 3, 5, 5417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_539 : ∃ a b : ℕ, a + b = 539 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 539 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 539 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 537, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2603389 2 [2, 2, 3, 29, 7481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_540 : ∃ a b : ℕ, a + b = 540 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 540 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 540 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 535, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2580859 7 [2, 3, 3, 7, 20483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_541 : ∃ a b : ℕ, a + b = 541 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 541 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 541 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 540, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2629267 2 [2, 3, 438211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_542 : ∃ a b : ℕ, a + b = 542 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 542 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 542 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 532, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2555233 5 [2, 2, 2, 2, 2, 3, 43, 619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_543 : ∃ a b : ℕ, a + b = 543 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 543 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 543 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 542, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2648761 13 [2, 2, 2, 3, 5, 22073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_544 : ∃ a b : ℕ, a + b = 544 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 544 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 544 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 539, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2619559 3 [2, 3, 3, 145531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_545 : ∃ a b : ℕ, a + b = 545 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 545 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 545 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 532, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2552047 6 [2, 3, 7, 60763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_546 : ∃ a b : ℕ, a + b = 546 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 546 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 546 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 544, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2671597 2 [2, 2, 3, 3, 3, 29, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_547 : ∃ a b : ℕ, a + b = 547 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 547 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 547 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 544, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2668333 5 [2, 2, 3, 222361] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_548 : ∃ a b : ℕ, a + b = 548 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 548 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 548 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨17, 531, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2542483 5 [2, 3, 3, 3, 197, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_549 : ∃ a b : ℕ, a + b = 549 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 549 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 549 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 547, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2701099 2 [2, 3, 3, 150061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_550 : ∃ a b : ℕ, a + b = 550 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 550 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 550 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 548, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2710969 22 [2, 2, 2, 3, 13, 8689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_551 : ∃ a b : ℕ, a + b = 551 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 551 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 551 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 536, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2590537 5 [2, 2, 2, 3, 13, 19, 19, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_552 : ∃ a b : ℕ, a + b = 552 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 552 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 552 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 549, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2717563 5 [2, 3, 41, 11047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_553 : ∃ a b : ℕ, a + b = 553 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 553 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 553 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 546, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2687983 3 [2, 3, 11, 139, 293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_554 : ∃ a b : ℕ, a + b = 554 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 554 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 554 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 550, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2730769 11 [2, 2, 2, 2, 3, 56891] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_555 : ∃ a b : ℕ, a + b = 555 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 555 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 555 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 540, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2629309 2 [2, 2, 3, 11, 19919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_556 : ∃ a b : ℕ, a + b = 556 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 556 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 556 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 534, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2574487 3 [2, 3, 3, 157, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_557 : ∃ a b : ℕ, a + b = 557 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 557 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 557 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 552, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2747323 5 [2, 3, 3, 152629] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_558 : ∃ a b : ℕ, a + b = 558 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 558 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 558 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 555, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2777233 10 [2, 2, 2, 2, 3, 57859] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_559 : ∃ a b : ℕ, a + b = 559 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 559 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 559 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 554, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2767249 17 [2, 2, 2, 2, 3, 3, 11, 1747] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_560 : ∃ a b : ℕ, a + b = 560 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 560 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 560 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨17, 543, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2658583 3 [2, 3, 3, 3, 3, 16411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_561 : ∃ a b : ℕ, a + b = 561 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 561 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 561 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 548, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2707711 6 [2, 3, 5, 43, 2099] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_562 : ∃ a b : ℕ, a + b = 562 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 562 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 562 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 560, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2830813 2 [2, 2, 3, 235901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_563 : ∃ a b : ℕ, a + b = 563 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 563 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 563 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 562, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2847661 6 [2, 2, 3, 5, 31, 1531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_564 : ∃ a b : ℕ, a + b = 564 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 564 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 564 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 561, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2837551 6 [2, 3, 5, 5, 18917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_565 : ∃ a b : ℕ, a + b = 565 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 565 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 565 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 564, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2867947 3 [2, 3, 477991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_566 : ∃ a b : ℕ, a + b = 566 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 566 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 566 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 563, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2857801 13 [2, 2, 2, 3, 5, 5, 11, 433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_567 : ∃ a b : ℕ, a + b = 567 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 567 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 567 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 565, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2881513 10 [2, 2, 2, 3, 3, 31, 1291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_568 : ∃ a b : ℕ, a + b = 568 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 568 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 568 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 565, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2878123 2 [2, 3, 13, 36899] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_569 : ∃ a b : ℕ, a + b = 569 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 569 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 569 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 567, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2901919 3 [2, 3, 151, 3203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_570 : ∃ a b : ℕ, a + b = 570 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 570 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 570 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 569, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2918977 5 [2, 2, 2, 2, 2, 2, 3, 23, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_571 : ∃ a b : ℕ, a + b = 571 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 571 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 571 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 570, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2929237 5 [2, 2, 3, 17, 83, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_572 : ∃ a b : ℕ, a + b = 572 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 572 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 572 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 560, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2830843 3 [2, 3, 3, 3, 7, 7489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_573 : ∃ a b : ℕ, a + b = 573 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 573 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 573 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 570, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2929243 7 [2, 3, 488207] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_574 : ∃ a b : ℕ, a + b = 574 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 574 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 574 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 564, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2871361 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 997] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_575 : ∃ a b : ℕ, a + b = 575 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 575 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 575 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 568, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2908753 15 [2, 2, 2, 2, 3, 7, 11, 787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_576 : ∃ a b : ℕ, a + b = 576 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 576 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 576 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 564, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2871367 3 [2, 3, 23, 20807] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_577 : ∃ a b : ℕ, a + b = 577 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 577 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 577 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 575, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2984263 3 [2, 3, 353, 1409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_578 : ∃ a b : ℕ, a + b = 578 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 578 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 578 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 576, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2994637 2 [2, 2, 3, 163, 1531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_579 : ∃ a b : ℕ, a + b = 579 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 579 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 579 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 575, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2984269 11 [2, 2, 3, 7, 35527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_580 : ∃ a b : ℕ, a + b = 580 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 580 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 580 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 576, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2994643 2 [2, 3, 3, 7, 23767] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_581 : ∃ a b : ℕ, a + b = 581 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 581 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 581 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 578, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3011971 7 [2, 3, 5, 13, 7723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_582 : ∃ a b : ℕ, a + b = 582 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 582 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 582 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 569, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2919013 2 [2, 2, 3, 43, 5657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_583 : ∃ a b : ℕ, a + b = 583 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 583 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 583 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 576, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 2991193 5 [2, 2, 2, 3, 124633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_584 : ∃ a b : ℕ, a + b = 584 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 584 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 584 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 574, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2973931 3 [2, 3, 5, 99131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_585 : ∃ a b : ℕ, a + b = 585 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 585 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 585 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 582, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3053767 3 [2, 3, 508961] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_586 : ∃ a b : ℕ, a + b = 586 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 586 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 586 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 585, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3085297 7 [2, 2, 2, 2, 3, 17, 19, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_587 : ∃ a b : ℕ, a + b = 587 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 587 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 587 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 565, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 2881573 2 [2, 2, 3, 240131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_588 : ∃ a b : ℕ, a + b = 588 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 588 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 588 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 586, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3099367 3 [2, 3, 3, 233, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_589 : ∃ a b : ℕ, a + b = 589 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 589 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 589 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 584, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3074779 7 [2, 3, 3, 7, 23, 1061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_590 : ∃ a b : ℕ, a + b = 590 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 590 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 590 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 588, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3120529 7 [2, 2, 2, 2, 3, 65011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_591 : ∃ a b : ℕ, a + b = 591 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 591 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 591 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 589, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3131137 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_592 : ∃ a b : ℕ, a + b = 592 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 592 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 592 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 590, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3141763 3 [2, 3, 13, 47, 857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_593 : ∃ a b : ℕ, a + b = 593 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 593 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 593 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 586, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3095863 3 [2, 3, 7, 11, 6701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_594 : ∃ a b : ℕ, a + b = 594 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 594 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 594 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 590, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3141769 31 [2, 2, 2, 3, 7, 18701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_595 : ∃ a b : ℕ, a + b = 595 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 595 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 595 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 592, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3159517 5 [2, 2, 3, 263293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_596 : ∃ a b : ℕ, a + b = 596 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 596 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 596 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 591, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3148867 2 [2, 3, 3, 7, 67, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_597 : ∃ a b : ℕ, a + b = 597 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 597 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 597 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 585, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3088843 2 [2, 3, 109, 4723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_598 : ∃ a b : ℕ, a + b = 598 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 598 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 598 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 596, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3205897 5 [2, 2, 2, 3, 31, 31, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_599 : ∃ a b : ℕ, a + b = 599 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 599 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 599 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 597, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3216649 11 [2, 2, 2, 3, 101, 1327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_600 : ∃ a b : ℕ, a + b = 600 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 600 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 600 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 596, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3205903 3 [2, 3, 7, 37, 2063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_601 : ∃ a b : ℕ, a + b = 601 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 601 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 601 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 596, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3202327 3 [2, 3, 3, 177907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩

private theorem block_452_476 (m : ℕ) (hlo : 452 ≤ m) (hhi : m ≤ 476) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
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

def H1 : Prop := ∀ m : ℕ, 451 < m → m ≤ 601 → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

def H2 : Prop := ∀ m : ℕ, 601 < m → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 452 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 601
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1
