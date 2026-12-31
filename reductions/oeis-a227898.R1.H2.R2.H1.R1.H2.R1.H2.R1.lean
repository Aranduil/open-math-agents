import OMAReductions.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a227898.R1.H2.R2.H1.R1.H2.R1 at m = 751 (cases in [602, 751]). -/

namespace OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1_H2_R1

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

private theorem exists_602 : ∃ a b : ℕ, a + b = 602 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 602 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 602 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 600, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3249013 6 [2, 2, 3, 13, 59, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_603 : ∃ a b : ℕ, a + b = 603 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 603 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 603 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 598, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3223837 6 [2, 2, 3, 3, 7, 11, 1163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_604 : ∃ a b : ℕ, a + b = 604 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 604 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 604 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 599, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3234619 2 [2, 3, 3, 71, 2531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_605 : ∃ a b : ℕ, a + b = 605 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 605 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 605 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 604, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3288787 2 [2, 3, 17, 19, 1697] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_606 : ∃ a b : ℕ, a + b = 606 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 606 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 606 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 605, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3299677 2 [2, 2, 3, 274973] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_607 : ∃ a b : ℕ, a + b = 607 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 607 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 607 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 602, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3267073 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_608 : ∃ a b : ℕ, a + b = 608 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 608 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 608 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 595, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3191623 3 [2, 3, 7, 75991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_609 : ∃ a b : ℕ, a + b = 609 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 609 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 609 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 607, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3325159 3 [2, 3, 3, 3, 139, 443] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_610 : ∃ a b : ℕ, a + b = 610 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 610 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 610 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 607, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3321517 6 [2, 2, 3, 11, 25163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_611 : ∃ a b : ℕ, a + b = 611 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 611 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 611 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 610, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3354397 2 [2, 2, 3, 443, 631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_612 : ∃ a b : ℕ, a + b = 612 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 612 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 612 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 610, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3358063 3 [2, 3, 3, 197, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_613 : ∃ a b : ℕ, a + b = 613 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 613 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 613 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 603, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3281563 2 [2, 3, 3, 182309] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_614 : ∃ a b : ℕ, a + b = 614 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 614 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 614 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 612, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3380089 7 [2, 2, 2, 3, 140837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_615 : ∃ a b : ℕ, a + b = 615 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 615 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 615 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 614, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3398497 5 [2, 2, 2, 2, 2, 3, 35401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_616 : ∃ a b : ℕ, a + b = 616 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 616 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 616 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 613, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3387451 2 [2, 3, 5, 5, 11, 2053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_617 : ∃ a b : ℕ, a + b = 617 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 617 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 617 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 605, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3303343 3 [2, 3, 3, 3, 3, 3, 7, 971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_618 : ∃ a b : ℕ, a + b = 618 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 618 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 618 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 615, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3409573 5 [2, 2, 3, 284131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_619 : ∃ a b : ℕ, a + b = 619 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 619 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 619 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 617, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3435469 2 [2, 2, 3, 286289] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_620 : ∃ a b : ℕ, a + b = 620 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 620 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 620 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 619, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3454027 2 [2, 3, 17, 33863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_621 : ∃ a b : ℕ, a + b = 621 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 621 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 621 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 616, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3420667 2 [2, 3, 3, 29, 6553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_622 : ∃ a b : ℕ, a + b = 622 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 622 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 622 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 609, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3343453 2 [2, 2, 3, 7, 53, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_623 : ∃ a b : ℕ, a + b = 623 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 623 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 623 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 611, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3369097 10 [2, 2, 2, 3, 3, 73, 641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_624 : ∃ a b : ℕ, a + b = 624 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 624 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 624 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 620, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3468919 3 [2, 3, 17, 71, 479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_625 : ∃ a b : ℕ, a + b = 625 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 625 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 625 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 623, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3502519 3 [2, 3, 583753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_626 : ∃ a b : ℕ, a + b = 626 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 626 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 626 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 625, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3521257 7 [2, 2, 2, 3, 146719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_627 : ∃ a b : ℕ, a + b = 627 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 627 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 627 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 612, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3376453 5 [2, 2, 3, 19, 59, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_628 : ∃ a b : ℕ, a + b = 628 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 628 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 628 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 627, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3543811 2 [2, 3, 5, 118127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_629 : ∃ a b : ℕ, a + b = 629 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 629 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 629 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 626, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3532531 3 [2, 3, 5, 117751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_630 : ∃ a b : ℕ, a + b = 630 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 630 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 630 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 617, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3431797 2 [2, 2, 3, 285983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_631 : ∃ a b : ℕ, a + b = 631 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 631 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 631 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 628, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3555121 19 [2, 2, 2, 2, 3, 5, 14813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_632 : ∃ a b : ℕ, a + b = 632 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 632 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 632 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 629, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3566443 3 [2, 3, 11, 54037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_633 : ∃ a b : ℕ, a + b = 633 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 633 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 633 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 632, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3600511 3 [2, 3, 5, 120017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_634 : ∃ a b : ℕ, a + b = 634 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 634 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 634 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 632, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3604309 2 [2, 2, 3, 31, 9689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_635 : ∃ a b : ℕ, a + b = 635 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 635 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 635 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 633, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3615709 2 [2, 2, 3, 41, 7349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_636 : ∃ a b : ℕ, a + b = 636 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 636 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 636 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 624, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3513787 3 [2, 3, 271, 2161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_637 : ∃ a b : ℕ, a + b = 637 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 637 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 637 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 632, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3600523 3 [2, 3, 3, 200029] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_638 : ∃ a b : ℕ, a + b = 638 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 638 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 638 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 631, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3589153 5 [2, 2, 2, 2, 2, 3, 7, 7, 7, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_639 : ∃ a b : ℕ, a + b = 639 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 639 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 639 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 626, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3532561 11 [2, 2, 2, 2, 3, 5, 41, 359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_640 : ∃ a b : ℕ, a + b = 640 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 640 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 640 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 639, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3680647 3 [2, 3, 613441] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_641 : ∃ a b : ℕ, a + b = 641 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 641 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 641 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 639, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3684487 3 [2, 3, 13, 47237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_642 : ∃ a b : ℕ, a + b = 642 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 642 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 642 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 630, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3581593 5 [2, 2, 2, 3, 7, 21319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_643 : ∃ a b : ℕ, a + b = 643 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 643 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 643 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 628, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3555157 2 [2, 2, 3, 11, 23, 1171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_644 : ∃ a b : ℕ, a + b = 644 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 644 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 644 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 642, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3719119 3 [2, 3, 13, 47681] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_645 : ∃ a b : ℕ, a + b = 645 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 645 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 645 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 638, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3669163 2 [2, 3, 7, 199, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_646 : ∃ a b : ℕ, a + b = 646 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 646 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 646 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 645, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3750037 13 [2, 2, 3, 47, 61, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_647 : ∃ a b : ℕ, a + b = 647 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 647 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 647 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 645, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3753913 10 [2, 2, 2, 3, 71, 2203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_648 : ∃ a b : ℕ, a + b = 648 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 648 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 648 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 646, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3765547 2 [2, 3, 3, 47, 4451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_649 : ∃ a b : ℕ, a + b = 649 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 649 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 649 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 636, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3646231 3 [2, 3, 5, 7, 97, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_650 : ∃ a b : ℕ, a + b = 650 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 650 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 650 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 647, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3773317 13 [2, 2, 3, 383, 821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_651 : ∃ a b : ℕ, a + b = 651 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 651 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 651 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 639, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3684517 2 [2, 2, 3, 11, 103, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_652 : ∃ a b : ℕ, a + b = 652 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 652 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 652 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨33, 619, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3454123 2 [2, 3, 7, 82241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_653 : ∃ a b : ℕ, a + b = 653 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 653 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 653 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 652, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3831811 3 [2, 3, 5, 127727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_654 : ∃ a b : ℕ, a + b = 654 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 654 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 654 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 650, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3812269 2 [2, 2, 3, 269, 1181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_655 : ∃ a b : ℕ, a + b = 655 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 655 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 655 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 653, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3847489 22 [2, 2, 2, 2, 2, 2, 3, 29, 691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_656 : ∃ a b : ℕ, a + b = 656 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 656 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 656 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 653, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3843571 3 [2, 3, 5, 128119] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_657 : ∃ a b : ℕ, a + b = 657 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 657 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 657 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 647, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3777223 3 [2, 3, 629537] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_658 : ∃ a b : ℕ, a + b = 658 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 658 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 658 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 656, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3882877 2 [2, 2, 3, 223, 1451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_659 : ∃ a b : ℕ, a + b = 659 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 659 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 659 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 649, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3800581 6 [2, 2, 3, 5, 7, 9049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_660 : ∃ a b : ℕ, a + b = 660 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 660 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 660 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 659, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3914467 5 [2, 3, 652411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_661 : ∃ a b : ℕ, a + b = 661 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 661 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 661 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 660, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3926347 14 [2, 3, 53, 12347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_662 : ∃ a b : ℕ, a + b = 662 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 662 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 662 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 649, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3796693 6 [2, 2, 3, 316391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_663 : ∃ a b : ℕ, a + b = 663 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 663 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 663 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 662, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3950161 7 [2, 2, 2, 2, 3, 5, 109, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_664 : ∃ a b : ℕ, a + b = 664 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 664 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 664 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 661, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3938251 7 [2, 3, 5, 5, 5, 59, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_665 : ∃ a b : ℕ, a + b = 665 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 665 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 665 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 643, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3730759 6 [2, 3, 709, 877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_666 : ∃ a b : ℕ, a + b = 666 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 666 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 666 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 661, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3938257 5 [2, 2, 2, 2, 3, 3, 7, 3907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_667 : ∃ a b : ℕ, a + b = 667 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 667 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 667 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 664, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3974053 5 [2, 2, 3, 331171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_668 : ∃ a b : ℕ, a + b = 668 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 668 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 668 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 664, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3978043 2 [2, 3, 663007] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_669 : ∃ a b : ℕ, a + b = 669 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 669 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 669 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 662, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3950179 3 [2, 3, 571, 1153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_670 : ∃ a b : ℕ, a + b = 670 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 670 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 670 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 669, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4034077 2 [2, 2, 3, 379, 887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_671 : ∃ a b : ℕ, a + b = 671 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 671 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 671 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 668, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4022041 34 [2, 2, 2, 3, 5, 11, 11, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_672 : ∃ a b : ℕ, a + b = 672 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 672 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 672 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 659, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 3914503 3 [2, 3, 652417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_673 : ∃ a b : ℕ, a + b = 673 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 673 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 673 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨24, 649, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3800623 12 [2, 3, 7, 17, 5323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_674 : ∃ a b : ℕ, a + b = 674 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 674 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 674 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 669, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4034089 13 [2, 2, 2, 3, 3, 43, 1303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_675 : ∃ a b : ℕ, a + b = 675 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 675 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 675 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 665, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 3990037 2 [2, 2, 3, 17, 19559] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_676 : ∃ a b : ℕ, a + b = 676 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 676 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 676 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 674, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4098607 3 [2, 3, 41, 16661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_677 : ∃ a b : ℕ, a + b = 677 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 677 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 677 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 672, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4070323 2 [2, 3, 3, 226129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_678 : ∃ a b : ℕ, a + b = 678 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 678 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 678 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 674, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4098613 5 [2, 2, 3, 7, 59, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_679 : ∃ a b : ℕ, a + b = 679 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 679 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 679 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 672, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4070329 11 [2, 2, 2, 3, 181, 937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_680 : ∃ a b : ℕ, a + b = 680 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 680 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 680 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 670, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4050187 2 [2, 3, 7, 73, 1321] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_681 : ∃ a b : ℕ, a + b = 681 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 681 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 681 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 668, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4022071 3 [2, 3, 5, 13, 10313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_682 : ∃ a b : ℕ, a + b = 682 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 682 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 682 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 680, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4171813 2 [2, 2, 3, 347651] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_683 : ∃ a b : ℕ, a + b = 683 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 683 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 683 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 682, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4192261 6 [2, 2, 3, 5, 107, 653] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_684 : ∃ a b : ℕ, a + b = 684 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 684 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 684 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 680, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4171819 12 [2, 3, 7, 71, 1399] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_685 : ∃ a b : ℕ, a + b = 685 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 685 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 685 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 682, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4192267 2 [2, 3, 13, 71, 757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_686 : ∃ a b : ℕ, a + b = 686 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 686 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 686 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 684, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4220977 5 [2, 2, 2, 2, 3, 47, 1871] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_687 : ∃ a b : ℕ, a + b = 687 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 687 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 687 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 682, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4192273 11 [2, 2, 2, 2, 3, 3, 7, 4159] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_688 : ∃ a b : ℕ, a + b = 688 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 688 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 688 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 675, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4106743 3 [2, 3, 23, 29759] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_689 : ∃ a b : ℕ, a + b = 689 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 689 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 689 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 674, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4094599 13 [2, 3, 23, 29671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_690 : ∃ a b : ℕ, a + b = 690 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 690 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 690 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 689, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4278697 7 [2, 2, 2, 3, 17, 10487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_691 : ∃ a b : ℕ, a + b = 691 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 691 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 691 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 690, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4291117 7 [2, 2, 3, 357593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_692 : ∃ a b : ℕ, a + b = 692 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 692 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 692 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 679, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4155523 5 [2, 3, 7, 163, 607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_693 : ∃ a b : ℕ, a + b = 693 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 693 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 693 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 688, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4266307 3 [2, 3, 3, 11, 29, 743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_694 : ∃ a b : ℕ, a + b = 694 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 694 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 694 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 691, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4303561 13 [2, 2, 2, 3, 5, 35863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_695 : ∃ a b : ℕ, a + b = 695 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 695 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 695 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 694, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4340977 10 [2, 2, 2, 2, 3, 90437] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_696 : ∃ a b : ℕ, a + b = 696 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 696 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 696 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 694, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4345147 2 [2, 3, 3, 13, 31, 599] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_697 : ∃ a b : ℕ, a + b = 697 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 697 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 697 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 692, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4316023 3 [2, 3, 3, 239779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_698 : ∃ a b : ℕ, a + b = 698 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 698 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 698 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 695, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4353493 5 [2, 2, 3, 11, 13, 43, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_699 : ∃ a b : ℕ, a + b = 699 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 699 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 699 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 694, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4340989 2 [2, 2, 3, 3, 37, 3259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_700 : ∃ a b : ℕ, a + b = 700 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 700 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 700 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 696, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4370203 3 [2, 3, 3, 242789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_701 : ∃ a b : ℕ, a + b = 701 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 701 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 701 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 698, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4391131 2 [2, 3, 5, 197, 743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_702 : ∃ a b : ℕ, a + b = 702 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 702 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 702 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 700, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4420513 7 [2, 2, 2, 2, 2, 3, 3, 15349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_703 : ∃ a b : ℕ, a + b = 703 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 703 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 703 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 702, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4441561 7 [2, 2, 2, 3, 5, 37013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_704 : ∃ a b : ℕ, a + b = 704 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 704 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 704 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 700, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4420519 3 [2, 3, 53, 13901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_705 : ∃ a b : ℕ, a + b = 705 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 705 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 705 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 700, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4416319 3 [2, 3, 3, 107, 2293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_706 : ∃ a b : ℕ, a + b = 706 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 706 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 706 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 693, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4328521 11 [2, 2, 2, 3, 5, 7, 5153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_707 : ∃ a b : ℕ, a + b = 707 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 707 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 707 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 705, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4483813 2 [2, 2, 3, 491, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_708 : ∃ a b : ℕ, a + b = 708 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 708 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 708 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 704, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4471123 2 [2, 3, 745187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_709 : ∃ a b : ℕ, a + b = 709 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 709 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 709 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 707, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4509259 2 [2, 3, 13, 13, 4447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_710 : ∃ a b : ℕ, a + b = 710 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 710 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 710 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 706, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4496533 7 [2, 2, 3, 97, 3863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_711 : ∃ a b : ℕ, a + b = 711 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 711 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 711 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 708, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4517761 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_712 : ∃ a b : ℕ, a + b = 712 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 712 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 712 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 700, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4420543 7 [2, 3, 7, 105251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_713 : ∃ a b : ℕ, a + b = 713 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 713 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 713 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 710, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4543303 3 [2, 3, 47, 16111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_714 : ∃ a b : ℕ, a + b = 714 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 714 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 714 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 709, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4530529 14 [2, 2, 2, 2, 2, 3, 3, 15731] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_715 : ∃ a b : ℕ, a + b = 715 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 715 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 715 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 711, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4560373 2 [2, 2, 3, 3, 131, 967] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_716 : ∃ a b : ℕ, a + b = 716 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 716 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 716 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 715, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4607467 2 [2, 3, 347, 2213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_717 : ∃ a b : ℕ, a + b = 717 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 717 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 717 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 712, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4568923 3 [2, 3, 3, 43, 5903] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_718 : ∃ a b : ℕ, a + b = 718 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 718 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 718 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 717, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4633261 2 [2, 2, 3, 5, 31, 47, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_719 : ∃ a b : ℕ, a + b = 719 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 719 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 719 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 714, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4594609 7 [2, 2, 2, 2, 3, 3, 31907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_720 : ∃ a b : ℕ, a + b = 720 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 720 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 720 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 717, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4633267 3 [2, 3, 11, 70201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_721 : ∃ a b : ℕ, a + b = 721 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 721 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 721 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 719, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4663447 3 [2, 3, 777241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_722 : ∃ a b : ℕ, a + b = 722 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 722 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 722 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 717, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4633273 5 [2, 2, 2, 3, 3, 7, 29, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_723 : ∃ a b : ℕ, a + b = 723 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 723 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 723 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 718, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4646197 2 [2, 2, 3, 3, 129061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_724 : ∃ a b : ℕ, a + b = 724 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 724 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 724 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 721, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4685071 3 [2, 3, 5, 13, 41, 293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_725 : ∃ a b : ℕ, a + b = 725 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 725 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 725 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 723, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4715419 2 [2, 3, 785903] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_726 : ∃ a b : ℕ, a + b = 726 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 726 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 726 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 723, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4711081 17 [2, 2, 2, 3, 5, 11, 43, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_727 : ∃ a b : ℕ, a + b = 727 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 727 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 727 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 714, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4594633 5 [2, 2, 2, 3, 7, 7, 3907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_728 : ∃ a b : ℕ, a + b = 728 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 728 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 728 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 725, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4737163 5 [2, 3, 789527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_729 : ∃ a b : ℕ, a + b = 729 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 729 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 729 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 716, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4620391 6 [2, 3, 5, 233, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_730 : ∃ a b : ℕ, a + b = 730 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 730 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 730 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 723, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4711093 2 [2, 2, 3, 47, 8353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_731 : ∃ a b : ℕ, a + b = 731 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 731 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 731 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 716, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4620397 6 [2, 2, 3, 11, 17, 29, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_732 : ∃ a b : ℕ, a + b = 732 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 732 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 732 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 730, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4807063 3 [2, 3, 3, 13, 20543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_733 : ∃ a b : ℕ, a + b = 733 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 733 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 733 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 731, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4820227 2 [2, 3, 47, 17093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_734 : ∃ a b : ℕ, a + b = 734 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 734 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 734 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 729, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4789549 2 [2, 2, 3, 3, 233, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_735 : ∃ a b : ℕ, a + b = 735 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 735 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 735 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 730, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4802689 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_736 : ∃ a b : ℕ, a + b = 736 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 736 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 736 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 731, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4815847 5 [2, 3, 3, 7, 37, 1033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_737 : ∃ a b : ℕ, a + b = 737 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 737 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 737 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨33, 704, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4466983 3 [2, 3, 13, 57269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_738 : ∃ a b : ℕ, a + b = 738 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 738 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 738 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 736, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4886317 2 [2, 2, 3, 3, 135731] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_739 : ∃ a b : ℕ, a + b = 739 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 739 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 739 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 736, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4881901 6 [2, 2, 3, 5, 5, 16273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_740 : ∃ a b : ℕ, a + b = 740 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 740 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 740 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 735, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4868659 2 [2, 3, 3, 197, 1373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_741 : ∃ a b : ℕ, a + b = 741 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 741 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 741 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 738, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4908451 2 [2, 3, 5, 5, 43, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_742 : ∃ a b : ℕ, a + b = 742 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 742 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 742 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 737, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4895173 2 [2, 2, 3, 3, 135977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_743 : ∃ a b : ℕ, a + b = 743 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 743 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 743 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨24, 719, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4663513 11 [2, 2, 2, 3, 3, 7, 19, 487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_744 : ∃ a b : ℕ, a + b = 744 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 744 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 744 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 739, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4921759 6 [2, 3, 3, 127, 2153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_745 : ∃ a b : ℕ, a + b = 745 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 745 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 745 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 744, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4988527 3 [2, 3, 19, 43759] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_746 : ∃ a b : ℕ, a + b = 746 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 746 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 746 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 744, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 4992997 2 [2, 2, 3, 257, 1619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_747 : ∃ a b : ℕ, a + b = 747 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 747 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 747 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨35, 712, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4569013 13 [2, 2, 3, 3, 7, 18131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_748 : ∃ a b : ℕ, a + b = 748 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 748 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 748 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 747, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5028811 3 [2, 3, 5, 167627] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_749 : ∃ a b : ℕ, a + b = 749 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 749 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 749 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 747, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5033299 2 [2, 3, 29, 28927] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_750 : ∃ a b : ℕ, a + b = 750 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 750 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 750 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 747, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5028817 5 [2, 2, 2, 2, 3, 13, 8059] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_751 : ∃ a b : ℕ, a + b = 751 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 751 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 751 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 749, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5060257 5 [2, 2, 2, 2, 2, 3, 52711] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩

private theorem block_602_626 (m : ℕ) (hlo : 602 ≤ m) (hhi : m ≤ 626) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
private theorem block_627_651 (m : ℕ) (hlo : 627 ≤ m) (hhi : m ≤ 651) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
  · exact exists_651
private theorem block_652_676 (m : ℕ) (hlo : 652 ≤ m) (hhi : m ≤ 676) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
private theorem block_677_701 (m : ℕ) (hlo : 677 ≤ m) (hhi : m ≤ 701) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
private theorem block_702_726 (m : ℕ) (hlo : 702 ≤ m) (hhi : m ≤ 726) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
private theorem block_727_751 (m : ℕ) (hlo : 727 ≤ m) (hhi : m ≤ 751) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
  · exact exists_751

private theorem of_range (m : ℕ) (hlo : 602 ≤ m) (hN : m ≤ 751) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  rcases Nat.lt_or_ge m 627 with h627 | h627
  · exact block_602_626 m hlo (Nat.lt_succ_iff.mp h627)
  rcases Nat.lt_or_ge m 652 with h652 | h652
  · exact block_627_651 m h627 (Nat.lt_succ_iff.mp h652)
  rcases Nat.lt_or_ge m 677 with h677 | h677
  · exact block_652_676 m h652 (Nat.lt_succ_iff.mp h677)
  rcases Nat.lt_or_ge m 702 with h702 | h702
  · exact block_677_701 m h677 (Nat.lt_succ_iff.mp h702)
  rcases Nat.lt_or_ge m 727 with h727 | h727
  · exact block_702_726 m h702 (Nat.lt_succ_iff.mp h727)
  exact block_727_751 m h727 hN

def H1 : Prop := ∀ m : ℕ, 601 < m → m ≤ 751 → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

def H2 : Prop := ∀ m : ℕ, 751 < m → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 602 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 751
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1_H2_R1
