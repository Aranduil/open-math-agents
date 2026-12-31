import OMAReductions.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a227898.R1.H2.R2.H1.R1.H2.R1.H2.R1 at m = 901 (cases in [752, 901]). -/

namespace OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_752 : ∃ a b : ℕ, a + b = 752 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 752 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 752 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 750, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5073763 2 [2, 3, 349, 2423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_753 : ∃ a b : ℕ, a + b = 753 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 753 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 753 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 748, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5042287 3 [2, 3, 3, 37, 67, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_754 : ∃ a b : ℕ, a + b = 754 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 754 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 754 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 752, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5100829 2 [2, 2, 3, 127, 3347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_755 : ∃ a b : ℕ, a + b = 755 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 755 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 755 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 751, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5087293 5 [2, 2, 3, 7, 71, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_756 : ∃ a b : ℕ, a + b = 756 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 756 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 756 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 751, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5082787 2 [2, 3, 3, 282377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_757 : ∃ a b : ℕ, a + b = 757 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 757 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 757 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 752, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5096323 2 [2, 3, 3, 7, 11, 3677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_758 : ∃ a b : ℕ, a + b = 758 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 758 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 758 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 757, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5164261 10 [2, 2, 3, 5, 17, 61, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_759 : ∃ a b : ℕ, a + b = 759 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 759 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 759 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 754, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5123449 17 [2, 2, 2, 3, 3, 11, 6469] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_760 : ∃ a b : ℕ, a + b = 760 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 760 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 760 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 755, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5137039 3 [2, 3, 3, 43, 6637] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_761 : ∃ a b : ℕ, a + b = 761 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 761 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 761 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 748, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5042311 3 [2, 3, 5, 7, 13, 1847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_762 : ∃ a b : ℕ, a + b = 762 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 762 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 762 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 757, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5164273 10 [2, 2, 2, 2, 3, 3, 35863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_763 : ∃ a b : ℕ, a + b = 763 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 763 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 763 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 760, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5205253 5 [2, 2, 3, 13, 61, 547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_764 : ∃ a b : ℕ, a + b = 764 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 764 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 764 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 761, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5218951 15 [2, 3, 5, 5, 11, 3163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_765 : ∃ a b : ℕ, a + b = 765 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 765 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 765 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 758, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5177923 2 [2, 3, 862987] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_766 : ∃ a b : ℕ, a + b = 766 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 766 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 766 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 751, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5082817 5 [2, 2, 2, 2, 2, 2, 3, 23, 1151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_767 : ∃ a b : ℕ, a + b = 767 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 767 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 767 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨43, 724, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 4724233 7 [2, 2, 2, 3, 17, 11579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_768 : ∃ a b : ℕ, a + b = 768 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 768 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 768 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 767, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5301511 6 [2, 3, 5, 61, 2897] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_769 : ∃ a b : ℕ, a + b = 769 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 769 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 769 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 765, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5278519 7 [2, 3, 3, 7, 41893] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_770 : ∃ a b : ℕ, a + b = 770 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 770 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 770 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 768, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5319949 2 [2, 2, 3, 73, 6073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_771 : ∃ a b : ℕ, a + b = 771 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 771 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 771 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 759, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5196157 2 [2, 2, 3, 7, 7, 8837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_772 : ∃ a b : ℕ, a + b = 772 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 772 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 772 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 770, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5347663 3 [2, 3, 891277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_773 : ∃ a b : ℕ, a + b = 773 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 773 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 773 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 771, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5361547 2 [2, 3, 893591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_774 : ∃ a b : ℕ, a + b = 774 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 774 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 774 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 770, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5347669 7 [2, 2, 3, 79, 5641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_775 : ∃ a b : ℕ, a + b = 775 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 775 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 775 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 772, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5370817 15 [2, 2, 2, 2, 2, 2, 3, 11, 2543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_776 : ∃ a b : ℕ, a + b = 776 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 776 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 776 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 775, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5412607 3 [2, 3, 19, 79, 601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_777 : ∃ a b : ℕ, a + b = 777 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 777 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 777 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 767, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5306143 3 [2, 3, 17, 52021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_778 : ∃ a b : ℕ, a + b = 778 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 778 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 778 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 766, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5292337 11 [2, 2, 2, 2, 3, 7, 19, 829] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_779 : ∃ a b : ℕ, a + b = 779 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 779 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 779 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 766, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5287741 2 [2, 2, 3, 5, 88129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_780 : ∃ a b : ℕ, a + b = 780 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 780 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 780 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 779, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5468587 3 [2, 3, 31, 29401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_781 : ∃ a b : ℕ, a + b = 781 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 781 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 781 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 780, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5482627 2 [2, 3, 913771] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_782 : ∃ a b : ℕ, a + b = 782 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 782 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 782 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 777, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5440573 6 [2, 2, 3, 3, 79, 1913] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_783 : ∃ a b : ℕ, a + b = 783 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 783 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 783 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 782, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5510761 31 [2, 2, 2, 3, 5, 19, 2417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_784 : ∃ a b : ℕ, a + b = 784 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 784 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 784 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 772, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5375479 7 [2, 3, 895913] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_785 : ∃ a b : ℕ, a + b = 785 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 785 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 785 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 773, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5389399 3 [2, 3, 3, 7, 42773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_786 : ∃ a b : ℕ, a + b = 786 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 786 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 786 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨20, 766, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5292361 11 [2, 2, 2, 3, 3, 5, 61, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_787 : ∃ a b : ℕ, a + b = 787 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 787 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 787 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 785, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5557813 2 [2, 2, 3, 13, 23, 1549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_788 : ∃ a b : ℕ, a + b = 788 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 788 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 788 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 785, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5553103 3 [2, 3, 925517] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_789 : ∃ a b : ℕ, a + b = 789 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 789 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 789 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 786, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5567251 2 [2, 3, 5, 5, 5, 13, 571] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_790 : ∃ a b : ℕ, a + b = 790 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 790 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 790 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 789, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5609797 5 [2, 2, 3, 17, 107, 257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_791 : ∃ a b : ℕ, a + b = 791 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 791 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 791 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 786, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5567257 5 [2, 2, 2, 3, 3, 77323] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_792 : ∃ a b : ℕ, a + b = 792 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 792 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 792 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 789, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5609803 3 [2, 3, 11, 11, 7727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_793 : ∃ a b : ℕ, a + b = 793 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 793 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 793 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 792, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5652511 6 [2, 3, 5, 188417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_794 : ∃ a b : ℕ, a + b = 794 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 794 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 794 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 789, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5609809 11 [2, 2, 2, 2, 3, 3, 163, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_795 : ∃ a b : ℕ, a + b = 795 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 795 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 795 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 788, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5595613 2 [2, 2, 3, 11, 42391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_796 : ∃ a b : ℕ, a + b = 796 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 796 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 796 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 783, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5524891 2 [2, 3, 5, 7, 26309] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_797 : ∃ a b : ℕ, a + b = 797 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 797 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 797 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 785, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5557843 2 [2, 3, 3, 3, 19, 5417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_798 : ∃ a b : ℕ, a + b = 798 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 798 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 798 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 785, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5553133 2 [2, 2, 3, 13, 35597] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_799 : ∃ a b : ℕ, a + b = 799 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 799 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 799 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 796, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5709721 7 [2, 2, 2, 3, 5, 47581] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_800 : ∃ a b : ℕ, a + b = 800 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 800 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 800 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 798, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5743219 2 [2, 3, 13, 29, 2539] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_801 : ∃ a b : ℕ, a + b = 801 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 801 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 801 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 800, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5767207 3 [2, 3, 961201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_802 : ∃ a b : ℕ, a + b = 802 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 802 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 802 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 790, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5628793 5 [2, 2, 2, 3, 13, 18041] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_803 : ∃ a b : ℕ, a + b = 803 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 803 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 803 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 802, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5796061 2 [2, 2, 3, 5, 96601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_804 : ∃ a b : ℕ, a + b = 804 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 804 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 804 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 792, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5657299 3 [2, 3, 942883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_805 : ∃ a b : ℕ, a + b = 805 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 805 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 805 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 793, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5671579 2 [2, 3, 11, 85933] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_806 : ∃ a b : ℕ, a + b = 806 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 806 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 806 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 803, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5810521 11 [2, 2, 2, 3, 5, 41, 1181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_807 : ∃ a b : ℕ, a + b = 807 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 807 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 807 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 805, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5844313 7 [2, 2, 2, 3, 3, 3, 3, 29, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_808 : ∃ a b : ℕ, a + b = 808 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 808 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 808 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 804, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5829823 3 [2, 3, 3, 323879] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_809 : ∃ a b : ℕ, a + b = 809 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 809 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 809 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 807, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5873359 3 [2, 3, 197, 4969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_810 : ∃ a b : ℕ, a + b = 810 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 810 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 810 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 808, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5887909 2 [2, 2, 3, 3, 13, 23, 547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_811 : ∃ a b : ℕ, a + b = 811 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 811 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 811 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 801, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5786461 2 [2, 2, 3, 3, 5, 17, 31, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_812 : ∃ a b : ℕ, a + b = 812 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 812 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 812 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 807, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5868523 3 [2, 3, 3, 11, 107, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_813 : ∃ a b : ℕ, a + b = 813 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 813 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 813 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 806, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5854003 2 [2, 3, 7, 11, 12671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_814 : ∃ a b : ℕ, a + b = 814 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 814 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 814 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 812, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5946289 7 [2, 2, 2, 2, 3, 73, 1697] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_815 : ∃ a b : ℕ, a + b = 815 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 815 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 815 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 814, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5970697 11 [2, 2, 2, 3, 248779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_816 : ∃ a b : ℕ, a + b = 816 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 816 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 816 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 804, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5829847 3 [2, 3, 11, 19, 4649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_817 : ∃ a b : ℕ, a + b = 817 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 817 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 817 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 814, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5970703 3 [2, 3, 995117] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_818 : ∃ a b : ℕ, a + b = 818 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 818 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 818 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 806, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5858857 15 [2, 2, 2, 3, 3, 81373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_819 : ∃ a b : ℕ, a + b = 819 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 819 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 819 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 817, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6019669 2 [2, 2, 3, 3, 167213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_820 : ∃ a b : ℕ, a + b = 820 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 820 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 820 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 816, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6004963 12 [2, 3, 3, 3, 61, 1823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_821 : ∃ a b : ℕ, a + b = 821 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 821 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 821 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 808, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5883091 3 [2, 3, 5, 41, 4783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_822 : ∃ a b : ℕ, a + b = 822 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 822 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 822 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 820, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6063913 10 [2, 2, 2, 3, 3, 84221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_823 : ∃ a b : ℕ, a + b = 823 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 823 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 823 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 822, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6088561 7 [2, 2, 2, 2, 3, 5, 23, 1103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_824 : ∃ a b : ℕ, a + b = 824 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 824 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 824 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 822, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6093499 2 [2, 3, 461, 2203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_825 : ∃ a b : ℕ, a + b = 825 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 825 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 825 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 812, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 5941447 3 [2, 3, 7, 7, 7, 2887] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_826 : ∃ a b : ℕ, a + b = 826 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 826 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 826 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 823, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6103381 18 [2, 2, 3, 5, 101723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_827 : ∃ a b : ℕ, a + b = 827 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 827 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 827 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 815, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5990293 2 [2, 2, 3, 3, 7, 11, 2161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_828 : ∃ a b : ℕ, a + b = 828 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 828 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 828 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 824, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6123163 3 [2, 3, 17, 173, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_829 : ∃ a b : ℕ, a + b = 829 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 829 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 829 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 827, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6167779 2 [2, 3, 29, 35447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_830 : ∃ a b : ℕ, a + b = 830 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 830 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 830 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 827, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6162817 13 [2, 2, 2, 2, 2, 2, 2, 3, 11, 1459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_831 : ∃ a b : ℕ, a + b = 831 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 831 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 831 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 830, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6207577 5 [2, 2, 2, 3, 181, 1429] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_832 : ∃ a b : ℕ, a + b = 832 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 832 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 832 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 820, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6063943 5 [2, 3, 53, 19069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_833 : ∃ a b : ℕ, a + b = 833 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 833 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 833 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 831, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6227527 3 [2, 3, 23, 45127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_834 : ∃ a b : ℕ, a + b = 834 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 834 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 834 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 827, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6162829 10 [2, 2, 3, 7, 7, 47, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_835 : ∃ a b : ℕ, a + b = 835 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 835 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 835 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 834, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6267517 2 [2, 2, 3, 409, 1277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_836 : ∃ a b : ℕ, a + b = 836 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 836 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 836 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 835, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6282547 2 [2, 3, 137, 7643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_837 : ∃ a b : ℕ, a + b = 837 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 837 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 837 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨50, 787, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5586283 3 [2, 3, 3, 13, 23873] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_838 : ∃ a b : ℕ, a + b = 838 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 838 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 838 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 834, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6272533 2 [2, 2, 3, 3, 3, 7, 8297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_839 : ∃ a b : ℕ, a + b = 839 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 839 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 839 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 834, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6267529 17 [2, 2, 2, 3, 3, 87049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_840 : ∃ a b : ℕ, a + b = 840 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 840 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 840 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 837, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6312667 2 [2, 3, 1052111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_841 : ∃ a b : ℕ, a + b = 841 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 841 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 841 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 829, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6197647 7 [2, 3, 7, 13, 11351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_842 : ∃ a b : ℕ, a + b = 842 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 842 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 842 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 840, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6363013 2 [2, 2, 3, 530251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_843 : ∃ a b : ℕ, a + b = 843 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 843 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 843 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 830, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6207613 17 [2, 2, 3, 97, 5333] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_844 : ∃ a b : ℕ, a + b = 844 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 844 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 844 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 842, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6393319 3 [2, 3, 193, 5521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_845 : ∃ a b : ℕ, a + b = 845 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 845 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 845 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 842, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6388267 2 [2, 3, 103, 10337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_846 : ∃ a b : ℕ, a + b = 846 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 846 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 846 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 834, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6272557 5 [2, 2, 3, 719, 727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_847 : ∃ a b : ℕ, a + b = 847 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 847 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 847 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨32, 815, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 5990353 5 [2, 2, 2, 2, 3, 124799] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_848 : ∃ a b : ℕ, a + b = 848 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 848 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 848 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 841, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6373123 5 [2, 3, 7, 41, 3701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_849 : ∃ a b : ℕ, a + b = 849 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 849 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 849 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 847, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6469399 3 [2, 3, 3, 13, 27647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_850 : ∃ a b : ℕ, a + b = 850 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 850 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 850 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 849, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6494857 7 [2, 2, 2, 3, 270619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_851 : ∃ a b : ℕ, a + b = 851 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 851 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 851 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 841, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6378181 2 [2, 2, 3, 5, 106303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_852 : ∃ a b : ℕ, a + b = 852 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 852 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 852 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 849, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6494863 3 [2, 3, 11, 98407] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_853 : ∃ a b : ℕ, a + b = 853 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 853 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 853 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 848, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6479587 2 [2, 3, 3, 29, 12413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_854 : ∃ a b : ℕ, a + b = 854 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 854 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 854 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 847, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6464329 17 [2, 2, 2, 3, 13, 20719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_855 : ∃ a b : ℕ, a + b = 855 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 855 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 855 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 848, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6479593 10 [2, 2, 2, 3, 7, 38569] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_856 : ∃ a b : ℕ, a + b = 856 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 856 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 856 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 855, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6586927 5 [2, 3, 271, 4051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_857 : ∃ a b : ℕ, a + b = 857 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 857 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 857 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 847, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6469423 3 [2, 3, 311, 3467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_858 : ∃ a b : ℕ, a + b = 858 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 858 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 858 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 857, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6617761 13 [2, 2, 2, 2, 2, 3, 5, 17, 811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_859 : ∃ a b : ℕ, a + b = 859 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 859 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 859 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 852, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6540829 2 [2, 2, 3, 7, 77867] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_860 : ∃ a b : ℕ, a + b = 860 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 860 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 860 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 850, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6515287 3 [2, 3, 1085881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_861 : ∃ a b : ℕ, a + b = 861 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 861 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 861 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 859, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6653827 2 [2, 3, 3, 3, 3, 3, 13691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_862 : ∃ a b : ℕ, a + b = 862 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 862 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 862 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 852, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6545953 5 [2, 2, 2, 2, 2, 3, 3, 7, 17, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_863 : ∃ a b : ℕ, a + b = 863 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 863 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 863 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 861, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6684817 5 [2, 2, 2, 2, 3, 139267] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_864 : ∃ a b : ℕ, a + b = 864 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 864 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 864 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 851, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6525511 3 [2, 3, 5, 217517] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_865 : ∃ a b : ℕ, a + b = 865 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 865 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 865 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 862, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6695167 3 [2, 3, 149, 7489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_866 : ∃ a b : ℕ, a + b = 866 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 866 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 866 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 864, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6731437 2 [2, 2, 3, 167, 3359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_867 : ∃ a b : ℕ, a + b = 867 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 867 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 867 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 854, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6571573 5 [2, 2, 3, 7, 78233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_868 : ∃ a b : ℕ, a + b = 868 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 868 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 868 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 866, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6762607 3 [2, 3, 1127101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_869 : ∃ a b : ℕ, a + b = 869 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 869 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 869 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 865, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6747019 3 [2, 3, 149, 7547] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_870 : ∃ a b : ℕ, a + b = 870 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 870 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 870 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨10, 860, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6669337 7 [2, 2, 2, 3, 277889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_871 : ∃ a b : ℕ, a + b = 871 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 871 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 871 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 858, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6633241 11 [2, 2, 2, 3, 5, 167, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_872 : ∃ a b : ℕ, a + b = 872 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 872 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 872 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 857, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6617803 2 [2, 3, 1102967] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_873 : ∃ a b : ℕ, a + b = 873 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 873 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 873 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 872, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6851311 3 [2, 3, 5, 31, 53, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_874 : ∃ a b : ℕ, a + b = 874 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 874 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 874 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 869, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6804289 13 [2, 2, 2, 2, 2, 2, 3, 3, 11813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_875 : ∃ a b : ℕ, a + b = 875 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 875 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 875 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 870, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6819949 6 [2, 2, 3, 3, 389, 487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_876 : ∃ a b : ℕ, a + b = 876 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 876 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 876 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 871, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6835627 3 [2, 3, 3, 7, 54251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_877 : ∃ a b : ℕ, a + b = 877 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 877 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 877 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨12, 865, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6747043 2 [2, 3, 41, 27427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_878 : ∃ a b : ℕ, a + b = 878 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 878 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 878 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 876, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6919537 5 [2, 2, 2, 2, 3, 13, 13, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_879 : ∃ a b : ℕ, a + b = 879 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 879 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 879 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 877, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6935329 13 [2, 2, 2, 2, 2, 3, 3, 3, 23, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_880 : ∃ a b : ℕ, a + b = 880 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 880 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 880 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 876, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6919543 5 [2, 3, 3, 7, 54917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_881 : ∃ a b : ℕ, a + b = 881 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 881 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 881 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 880, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6977527 3 [2, 3, 47, 109, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_882 : ∃ a b : ℕ, a + b = 882 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 882 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 882 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 877, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6930073 7 [2, 2, 2, 3, 3, 29, 3319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_883 : ∃ a b : ℕ, a + b = 883 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 883 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 883 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 876, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6914293 2 [2, 2, 3, 7, 7, 11, 1069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_884 : ∃ a b : ℕ, a + b = 884 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 884 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 884 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 880, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6982819 2 [2, 3, 17, 17, 4027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_885 : ∃ a b : ℕ, a + b = 885 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 885 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 885 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 872, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6851347 5 [2, 3, 41, 27851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_886 : ∃ a b : ℕ, a + b = 886 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 886 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 886 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨13, 873, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 6867061 7 [2, 2, 3, 5, 114451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_887 : ∃ a b : ℕ, a + b = 887 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 887 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 887 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 885, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 7062313 7 [2, 2, 2, 3, 29, 73, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_888 : ∃ a b : ℕ, a + b = 888 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 888 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 888 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 887, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 7088911 11 [2, 3, 5, 236297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_889 : ∃ a b : ℕ, a + b = 889 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 889 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 889 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 882, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 7009279 3 [2, 3, 41, 28493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_890 : ∃ a b : ℕ, a + b = 890 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 890 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 890 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨7, 883, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 7025173 2 [2, 2, 3, 7, 11, 7603] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_891 : ∃ a b : ℕ, a + b = 891 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 891 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 891 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨1, 890, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 7136917 11 [2, 2, 3, 197, 3019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_892 : ∃ a b : ℕ, a + b = 892 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 892 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 892 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 890, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 7142263 3 [2, 3, 967, 1231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_893 : ∃ a b : ℕ, a + b = 893 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 893 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 893 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨4, 889, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 7126243 2 [2, 3, 1187707] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_894 : ∃ a b : ℕ, a + b = 894 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 894 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 894 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 892, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 7174369 7 [2, 2, 2, 2, 2, 3, 3, 29, 859] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_895 : ∃ a b : ℕ, a + b = 895 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 895 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 895 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨3, 892, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 7169017 5 [2, 2, 2, 3, 298709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_896 : ∃ a b : ℕ, a + b = 896 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 896 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 896 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 894, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 7206547 2 [2, 3, 811, 1481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_897 : ∃ a b : ℕ, a + b = 897 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 897 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 897 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨52, 845, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6439063 3 [2, 3, 7, 19, 8069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_898 : ∃ a b : ℕ, a + b = 898 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 898 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 898 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨2, 896, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 7238797 2 [2, 2, 3, 41, 14713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_899 : ∃ a b : ℕ, a + b = 899 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 899 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 899 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨5, 894, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 7201189 6 [2, 2, 3, 3, 200033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_900 : ∃ a b : ℕ, a + b = 900 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 900 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 900 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨22, 878, by norm_num, Or.inl ⟨(by norm_num), (by norm_num), (lucas_prime 6951199 3 [2, 3, 17, 23, 2963] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩
private theorem exists_901 : ∃ a b : ℕ, a + b = 901 ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * 901 + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 901 + 3 + (3 * b + 1) ^ 2).Prime)) :=
  ⟨15, 886, by norm_num, Or.inr ⟨(by norm_num), (by norm_num), (lucas_prime 7072987 2 [2, 3, 17, 17, 4079] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩⟩

private theorem block_752_776 (m : ℕ) (hlo : 752 ≤ m) (hhi : m ≤ 776) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
  · exact exists_776
private theorem block_777_801 (m : ℕ) (hlo : 777 ≤ m) (hhi : m ≤ 801) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
  · exact exists_801
private theorem block_802_826 (m : ℕ) (hlo : 802 ≤ m) (hhi : m ≤ 826) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
  · exact exists_826
private theorem block_827_851 (m : ℕ) (hlo : 827 ≤ m) (hhi : m ≤ 851) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
  · exact exists_851
private theorem block_852_876 (m : ℕ) (hlo : 852 ≤ m) (hhi : m ≤ 876) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
  · exact exists_876
private theorem block_877_901 (m : ℕ) (hlo : 877 ≤ m) (hhi : m ≤ 901) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  interval_cases m
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
  · exact exists_901

private theorem of_range (m : ℕ) (hlo : 752 ≤ m) (hN : m ≤ 901) :
    ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime)) := by
  rcases Nat.lt_or_ge m 777 with h777 | h777
  · exact block_752_776 m hlo (Nat.lt_succ_iff.mp h777)
  rcases Nat.lt_or_ge m 802 with h802 | h802
  · exact block_777_801 m h777 (Nat.lt_succ_iff.mp h802)
  rcases Nat.lt_or_ge m 827 with h827 | h827
  · exact block_802_826 m h802 (Nat.lt_succ_iff.mp h827)
  rcases Nat.lt_or_ge m 852 with h852 | h852
  · exact block_827_851 m h827 (Nat.lt_succ_iff.mp h852)
  rcases Nat.lt_or_ge m 877 with h877 | h877
  · exact block_852_876 m h852 (Nat.lt_succ_iff.mp h877)
  exact block_877_901 m h877 hN

def H1 : Prop := ∀ m : ℕ, 751 < m → m ≤ 901 → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

def H2 : Prop := ∀ m : ℕ, 901 < m → ∃ a b : ℕ, a + b = m ∧ (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧ (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨ ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 752 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 901
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
