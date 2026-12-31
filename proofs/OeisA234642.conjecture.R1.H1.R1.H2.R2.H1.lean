import OMAReductions.R_OeisA234642_conjecture_R1_H1_R1_H2_R2
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.GeomSum

/-!
# A kernel-checked interval of distinct prime pairs for A234642

Credit: @retiredrats
Source: https://oeis.org/A234642
The semiprime construction is noted in @givanse's first reduction.
Here one bit represents a possible right summand. For each small
divisor d, a geometric series marks 2d, 3d, ... . A prime divisor
no larger than the square root certifies that every composite in
range is marked. A left shift by p then encodes all p+q at once.
Clearing the low bits first ensures q ≥ 17 and q > p. The sieve
needs only the one-sided implication that a surviving q is prime.

Both the geometric series and the final containment of bit masks
are checked in Lean. The list of proposed left summands is checked
too. No trust in the search for that list is needed.
-/

namespace A234642Pairs
private def series (d L : Nat) : Nat := (2^(d*L)-1)/(2^d-1)

private def masks (N : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (series d (N/d+1) <<< (2*d)) ||| masks N ds

private def primes (N : Nat) (ds : List Nat) : Nat :=
  (2^N-1) ^^^ masks N ds

private def pairs (flags : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps =>
    let b := max 17 (p+1)
    (((flags >>> b) <<< (b+p)) ||| pairs flags ps)

private def target (N : Nat) := (series 2 (N/2+1-18)) <<< 36


private theorem scale (d L : Nat) :
    (2^d - 1) * series d L = (2^d)^L-1 := by
  rw [series, Nat.pow_mul, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one (2^d) L)]

private theorem expand {d : Nat} (hd : 0 < d) (L : Nat) :
    series d (L+1) = 2^d * series d L + 1 := by
  have b : 1 < 2^d := Nat.one_lt_two_pow (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^d - 1 by omega)
  rw [scale, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^d-1) (2^d),
      scale, Nat.mul_sub, Nat.mul_one, Nat.pow_succ, Nat.mul_comm (2^d) ((2^d)^L)]
  have hi : 2^d ≤ (2^d)^L * 2^d := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  omega

private theorem multiple {d L k : Nat} (hd : 0 < d) (hk : k < L) :
    (series d L).testBit (d*k) = true := by
  induction L generalizing k with
  | zero => omega
  | succ L ih =>
    rw [expand hd, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d from
      Nat.one_lt_two_pow (by omega))]
    cases k with
    | zero => simp [hd]
    | succ k =>
      rw [Nat.mul_succ, if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

private theorem in_masks (N n d : Nat) {ds : List Nat} (hd : d ∈ ds)
    (flag : ((series d (N/d+1)) <<< (2*d)).testBit n = true) :
    (masks N ds).testBit n = true := by
  induction ds with
  | nil => simp at hd
  | cons x xs ih =>
    rw [masks, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hd with rfl | h
    · exact Or.inl flag
    · exact Or.inr (ih h)

private theorem certified {N n B : Nat} {ds : List Nat}
    (all : ∀ i : Fin B, i.val.Prime → i.val ∈ ds) (size : N < B^2)
    (lo : 2 ≤ n) (hi : n < N) (flag : (primes N ds).testBit n = true) :
    n.Prime := by
  by_contra hp
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have lower : 2 ≤ d := hd.two_le
  have upper : d < B := by
    by_contra! neg
    exact (Nat.not_le_of_lt size) ((Nat.pow_le_pow_left neg 2).trans
      ((Nat.minFac_sq_le_self (by omega : 0 < n) hp).trans hi.le))
  have quotient : d ≤ n/d := Nat.minFac_le_div (by omega) hp
  have dv : d ∣ n := Nat.minFac_dvd _
  have prod : d*(n/d) = n := Nat.mul_div_cancel' dv
  have twice : 2*d ≤ n := by
    rw [Nat.mul_comm 2]
    exact (Nat.mul_le_mul_left d (lower.trans quotient)).trans prod.le
  have bit : (masks N ds).testBit n = true := by
    apply in_masks N n d (all ⟨d,upper⟩ hd)
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨twice,?_⟩
    rw [show n-2*d = d*(n/d-2) by rw [Nat.mul_sub, prod, Nat.mul_comm d 2]]
    have : n/d ≤ N/d := Nat.div_le_div_right hi.le
    exact multiple hd.pos (by omega)
  rw [primes, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, bit,
    decide_eq_true (show n < N from by omega)] at flag
  contradiction


private theorem decode {k F : Nat} {ps : List Nat}
    (hit : (pairs F ps).testBit k = true) :
    ∃ p ∈ ps, ∃ q : Nat, 17 ≤ q ∧ p < q ∧ F.testBit q = true ∧ k = p+q := by
  induction ps with
  | nil => simp [pairs] at hit
  | cons p ps ih =>
    rw [pairs, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with hit|tail
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_shiftRight] at hit
      exact ⟨p, List.mem_cons_self, _, by omega, by omega, hit.2, by omega⟩
    · obtain ⟨a,ha,q,hq,lt,ok,eq⟩ := ih tail
      exact ⟨a,List.mem_cons_of_mem p ha,q,hq,lt,ok,eq⟩

private theorem shifted {w i j : Nat} (h : i ≤ j) (ok : w.testBit (j-i) = true) :
    (w <<< i).testBit j = true := by
  rw [Nat.testBit_shiftLeft]
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true h,ok⟩

private theorem even_bit {k N : Nat} (h : k % 2 = 0) (lo : 36 ≤ k) (hi : k ≤ N) :
    (target N).testBit k = true := by
  have flag := multiple (d:=2) (k:=k/2-18) (L:=N/2+1-18) (by decide) (by omega)
  have eq : 2*(k/2-18) = k-36 := by omega
  rw [eq] at flag
  exact shifted lo flag

/-- From coverage to actual witnesses, at any cutoff. -/
theorem batch {N B k : Nat} {ds ps : List Nat}
    (small : ∀ i : Fin B, i.val.Prime → i.val ∈ ds)
    (size : N < B^2)
    (left : ∀ p ∈ ps, Nat.Prime p ∧ 5 ≤ p)
    (cover : (pairs (primes N ds) ps &&& target N) = target N)
    (even : k % 2 = 0) (lo : 36 ≤ k) (hi : k ≤ N) :
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ 17 ≤ q ∧ p < q ∧ k = p+q := by
  have mark := congrArg (fun w : Nat => w.testBit k) cover
  rw [Nat.testBit_and, even_bit even lo hi, Bool.and_true] at mark
  obtain ⟨p,hp,q,hq,lt,good,eq⟩ := decode mark
  have ab := left p hp
  exact ⟨p,q,ab.1,certified small size (by omega) (by omega) good,ab.2,hq,lt,eq⟩

private theorem small_primes {p : Nat} (lo : 5 ≤ p) (hi : p < 30^2)
    (h : p.Coprime (Nat.factorial 29) ∨ p.Prime) : p.Prime := by
  rcases h with h|h
  · by_contra bad
    have a := Nat.minFac_prime (show p ≠ 1 by omega)
    have d : p.minFac ≤ 29 := by
      by_contra! neg
      exact hi.not_ge ((Nat.pow_le_pow_left neg 2).trans
        (Nat.minFac_sq_le_self (by omega) bad))
    have dv := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial a.pos d)
    change p.gcd (Nat.factorial 29) = 1 at h
    rw [h] at dv
    exact a.ne_one (Nat.eq_one_of_dvd_one dv)
  · exact h


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem interval (k : Nat) (even : k % 2 = 0) (lo : 36 ≤ k) (hi : k ≤ 4194304) :
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ 17 ≤ q ∧ p < q ∧ k = p+q := by
  let ds : List Nat := (List.range' 2 2047).filter
      (fun d => decide (d ≤ 13 ∨ d.Coprime 30030))
  let ps : List Nat := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
    73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,
    167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,
    269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,
    379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,
    487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,
    607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,
    727,733,739,743,751]
  have small : ∀ i : Fin 2049, i.val.Prime → i.val ∈ ds := by
    intro i hi
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hi.two_le, i.isLt⟩, ?_⟩
    apply decide_eq_true
    by_cases h : i.val ≤ 13
    · exact Or.inl h
    right
    have unit (d : Nat) (hd : 0 < d) (small : d ≤ 13) : i.val.Coprime d :=
      hi.coprime_iff_not_dvd.mpr (fun dvd => h ((Nat.le_of_dvd hd dvd).trans small))
    change i.val.Coprime (2*3*5*7*11*13)
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨unit 2 (by decide) (by decide),unit 3 (by decide) (by decide)⟩,
      unit 5 (by decide) (by decide)⟩,unit 7 (by decide) (by decide)⟩,
      unit 11 (by decide) (by decide)⟩,unit 13 (by decide) (by decide)⟩
  have base : ∀ p ∈ ps, 5 ≤ p ∧ p < 30^2 ∧
      (Nat.Coprime p (Nat.factorial 29) ∨ Nat.Prime p) := by decide +kernel
  have left : ∀ p ∈ ps, Nat.Prime p ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨lo,hi,ok⟩ := base p hp
    exact ⟨small_primes lo hi ok,lo⟩
  have cover : (pairs (primes 4194304 ds) ps &&& target 4194304) = target 4194304 := by
    decide +kernel
  exact batch small (by decide) left cover even lo hi

end A234642Pairs

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R1_H1_R1_H2_R2.H1 :=
  A234642Pairs.interval
