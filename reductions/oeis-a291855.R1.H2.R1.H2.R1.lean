import OMAReductions.R_oeis_a291855_R1_H2_R1

-- Reduction oeis-a291855.R1.H2.R1.H2.R1 of step oeis-a291855.R1.H2.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a291855_R1_H2_R1_H2_R1

/-!
## A291855. Simultaneous primality and interleaving binary words

For n = 2*k+1 in the two exceptional classes, the larger Aurifeuillean
factor is a Proth number congruent to 6 modulo 7 and to 1 modulo 4.
Consequently 7 is a universal base for a necessary and sufficient test.
Block calculations combine it with Lucas-Lehmer to exclude every case
from 107 through 11999, without any trinomial hypothesis.

In larger degrees, the two arithmetic tests give hypotheses on k alone.
A nonzero solution of the binary equations below produces a nonconstant
idempotent modulo the trinomial. This is the remaining existence question.
-/

open Polynomial Finset

/-- Repeated squaring for the two integers leaves a binary word problem.
    Only indices 1 through 2*k matter in each system. -/
def H1 : Prop :=
  ∀ k : ℕ, 6000 ≤ k → k%12 = 2 → (2*k+1).Prime → LucasLehmerTest (2*k+1) →
    let b := 2^(2*k+1) + 2^(k+1) + 1
    (7 : ZMod b)^(2^(2*k)) * (7 : ZMod b)^(2^k) = -1 →
    ∃ w : ℕ → ZMod 2, w k = 0 ∧
      (∀ i, i ≤ k → w (2*i) = w i) ∧
      (∀ i, i < k → w (2*i+1) = w (k+i+1) + w (k+i)) ∧
      ∃ j, 0 < j ∧ j ≤ 2*k ∧ w j ≠ 0

def H2 : Prop :=
  ∀ k : ℕ, 6000 ≤ k → k%12 = 5 → (2*k+1).Prime → LucasLehmerTest (2*k+1) →
    let b := 2^(2*k+1) + 2^(k+1) + 1
    (7 : ZMod b)^(2^(2*k)) * (7 : ZMod b)^(2^k) = -1 →
    ∃ w : ℕ → ZMod 2, w k = 0 ∧
      (∀ i, i ≤ k → w (2*i) = w i) ∧
      (∀ i, i < k → w (2*i+1) = w (k+i+1) + w (k+i)) ∧
      ∃ j, 0 < j ∧ j ≤ 2*k ∧ w j ≠ 0


/-- Proth's argument for a fixed base, specialized only in the size inequality. -/
lemma halfOrder {b a k : ℕ} (h4 : b % 4 = 1) (hsize : 1 < b)
    (hlt : b < (2^(k+1)+1)^2) {y : ZMod b}
    (hy : y^(2^k) = -1) (ha : y = a) : b.Prime := by
  by_contra hb
  let q := b.minFac
  have hq : q.Prime := Nat.minFac_prime hsize.ne'
  have hqb : q ∣ b := Nat.minFac_dvd b
  have h2 : 2 < q := by
    have := hq.two_le
    by_contra! h
    have : q = 2 := by omega
    rw [this] at hqb
    omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨h2⟩
  rw [ha] at hy
  have hqneg : (a : ZMod q)^(2^k) = -1 := by
    simpa only [map_pow, map_natCast, map_neg, map_one] using
      congrArg (ZMod.castHom hqb (ZMod q)) hy
  have hqone : (a : ZMod q)^(2^(k+1)) = 1 := by
    rw [pow_succ, pow_mul, hqneg, neg_sq, one_pow]
  have hn : (a : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : 2^(k+1) ≠ 0)] at hqone
    exact zero_ne_one hqone
  have ho : orderOf (a : ZMod q) = 2^(k+1) :=
    orderOf_eq_prime_pow (by rw [hqneg]; exact ZMod.neg_one_ne_one) hqone
  have hv := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hv
  have hle : 2^(k+1)+1 ≤ q := by
    have := Nat.le_of_dvd (by omega : 0 < q-1) hv
    omega
  exact hlt.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hb))

/-- The nonresidue is independent of the exponent in both exceptional classes. -/
lemma halfSeven {b : ℕ} (hp : b.Prime) (h4 : b % 4 = 1) (h7 : b % 7 = 6) :
    (7 : ZMod b)^(b / 2) = -1 := by
  let : Fact b.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hl : legendreSym b (7 : ℕ) = -1 := by
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : (7:ℕ) ≠ 2),
      legendreSym.mod 7 (b : ℤ), ← Int.natCast_emod, h7]
    norm_num
  have he := legendreSym.eq_pow b (7 : ℕ)
  rw [hl, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_ofNat] at he
  exact he.symm

/-- A single base tests the primality of the larger Aurifeuillean factor. -/
theorem gaussianSeven {k : ℕ} (hk : k % 3 = 2) :
    let b := 2^(2*k+1) + 2^(k+1) + 1
    b.Prime ↔ (7 : ZMod b)^(2^(2*k)) * (7 : ZMod b)^(2^k) = -1 := by
  intro b
  have he : b = 2^(2*k)*2 + 2^k*2 + 1 := by
    dsimp [b]
    rw [pow_succ, pow_succ]
  have heq : b / 2 = 2^(2*k) + 2^k := by omega
  have h4 : b % 4 = 1 := by
    have h1 : 2 ∣ 2^(2*k) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2^k := dvd_pow_self 2 (by omega)
    omega
  have h7 : b % 7 = 6 := by
    have hres (t : ℕ) (u : ℕ) : 2^(3*t+u) % 7 = 2^u % 7 := by
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    dsimp [b]
    rw [show 2*k+1 = 3*((2*k+1)/3)+2 by omega, show k+1 = 3*((k+1)/3)+0 by omega,
      Nat.add_mod (_+_) 1, Nat.add_mod (2^_) (2^_), hres, hres]
    decide
  rw [← pow_add, ← heq]
  refine ⟨fun hp => halfSeven hp h4 h7, ?_⟩
  intro h
  have hh : b / 2 = (2^k+1)*2^k := by rw [heq, two_mul, pow_add, add_mul, one_mul]
  rw [hh, pow_mul] at h
  have ht : b < (2^(k+1)+1)^2 := by
    rw [he, two_mul, pow_add, pow_succ 2 k]
    have hpos : 0 < 2^k := by positivity
    nlinarith
  exact halfOrder (a := 7^(2^k+1)) h4 (by omega) ht h (by simp)

/-- Blocking the iterate at 64 steps keeps kernel recursion depth small. -/
lemma blocks64 (f : ℕ → ℕ) (s x : ℕ) :
    (f^[64])^[s/64] (f^[s%64] x) = f^[s] x := by
  rw [← Function.iterate_mul, ← Function.iterate_add_apply,
    Nat.div_add_mod]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d7436954f05912eb729cff8b6f6fd46b17e71d8/proofs/oeis-a217621.R3.H1.lean#L82-L110 (via LTS Wiki)
-- Adapted to ordinary blocked iteration and the necessary condition.
lemma necessaryLL (n : ℕ) (hn : 107 ≤ n) (hp : (2^n-1).Prime) :
    (fun x : ℕ => (x*x+(2^n-1-2))%(2^n-1))^[n-2] 4 = 0 := by
  have he (k : ℕ) : (fun x : ℕ => (x*x+(2^n-1-2))%(2^n-1))^[k] 4 =
      LucasLehmer.norm_num_ext.sModNat (2^n-1) k := by
    induction k with
    | zero =>
      have h : 2^3 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [Function.iterate_zero, id_eq, LucasLehmer.norm_num_ext.sModNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, LucasLehmer.norm_num_ext.sModNat, sq]
  have h := lucas_lehmer_necessity n (by omega) hp
  rw [LucasLehmerTest, LucasLehmer.residue_eq_zero_iff_sMod_eq_zero n (by omega),
    ← LucasLehmer.norm_num_ext.sModNat_eq_sMod n (n-2) (by omega)] at h
  rw [he]
  exact_mod_cast h

lemma sqResidue (b i : ℕ) :
    (((fun x : ℕ => x*x%b)^[i] 7 : ℕ) : ZMod b) = 7^(2^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ, pow_mul, sq]

lemma requiredSeven (n : ℕ) (hn : 107 ≤ n) (h3 : n%3 = 2)
    (h8 : n%8 = 3 ∨ n%8 = 5)
    (hb : (2^n + 2^((n+1)/2) + 1).Prime) :
    let k := (n-1)/2
    let b := 2^n + 2^(k+1) + 1
    let sq := fun x : ℕ => x*x%b
    sq^[n-1] 7 * sq^[k] 7 % b = b-1 := by
  intro k b sq
  have hbk : b.Prime := by
    dsimp [b]
    rwa [show k+1 = (n+1)/2 by dsimp [k]; omega]
  have hk : k%3 = 2 := by dsimp [k]; omega
  have he : n = 2*k+1 := by dsimp [k]; omega
  have hcast : ((sq^[n-1] 7 * sq^[k] 7 : ℕ) : ZMod b) = -1 := by
    dsimp only [sq]
    rw [Nat.cast_mul, sqResidue, sqResidue, show n-1 = 2*k by omega]
    have aux (u : ℕ) (hu : u = 2^(2*k+1) + 2^(k+1) + 1) (hp : u.Prime) :
        (7 : ZMod u)^(2^(2*k)) * (7 : ZMod u)^(2^k) = -1 := by
      subst u
      exact (gaussianSeven hk).mp hp
    exact aux b (by dsimp only [b]; rw [he]) hbk
  have hc : ((sq^[n-1] 7 * sq^[k] 7 : ℕ) : ZMod b) = ((b-1 : ℕ) : ZMod b) := by
    rw [Nat.cast_sub (by have := hbk.two_le; omega : 1 ≤ b), ZMod.natCast_self, Nat.cast_one,
      zero_sub, hcast]
  have : NeZero b := ⟨hbk.ne_zero⟩
  have heq := congrArg ZMod.val hc
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show b-1 < b by have := hbk.two_le; omega)] at heq
  exact heq

lemma passGate (n : ℕ) (hn : 107 ≤ n) (h3 : n%3 = 2) (h8 : n%8 = 3 ∨ n%8 = 5)
    (hm : (2^n-1).Prime) (hb : (2^n + 2^((n+1)/2) + 1).Prime) :
    let go := fun (f : ℕ → ℕ) (s x : ℕ) => (f^[64])^[s/64] (f^[s%64] x)
    let m := 2^n-1
    let k := (n-1)/2
    let b := 2^n + 2^(k+1) + 1
    let sq := fun x : ℕ => x*x%b
    (!(Nat.beq (Nat.gcd n (Nat.factorial 103)) 1) ||
      !(Nat.beq (go (fun x => (x*x+(m-2))%m) (n-2) 4) 0) ||
      !(Nat.beq (go sq (n-1) 7 * go sq k 7 % b) (b-1))) = false := by
  have hp : n.Prime := Nat.Prime.of_mersenne hm
  have hf : n.gcd (Nat.factorial 103) = 1 := hp.coprime_factorial_of_lt (by omega)
  have hc := requiredSeven n hn h3 h8 hb
  dsimp only at hc ⊢
  rw [hf, blocks64, blocks64, blocks64, necessaryLL n hn hm, hc]
  simp

lemma block_exclusion (L J : ℕ)
    (test : let go := fun (f : ℕ → ℕ) (s x : ℕ) => (f^[64])^[s/64] (f^[s%64] x)
            let gate := fun n : ℕ =>
              let m := 2^n-1
              let k := (n-1)/2
              let b := 2^n + 2^(k+1) + 1
              let sq := fun x : ℕ => x*x%b
              !(Nat.beq (Nat.gcd n (Nat.factorial 103)) 1) ||
              !(Nat.beq (go (fun x => (x*x+(m-2))%m) (n-2) 4) 0) ||
              !(Nat.beq (go sq (n-1) 7 * go sq k 7 % b) (b-1))
            (List.range' L J).all (fun i => gate (24*i+5) && gate (24*i+11)) = true)
    (n : ℕ) (hn : 107 ≤ n) (h3 : n%3 = 2) (h8 : n%8 = 3 ∨ n%8 = 5)
    (hm : (2^n-1).Prime) (hb : (2^n + 2^((n+1)/2) + 1).Prime) :
    n/24 < L ∨ L+J ≤ n/24 := by
  by_contra! h
  have hmbr : n/24 ∈ List.range' L J := by
    rw [List.mem_range'_1]
    omega
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ hmbr)
  have he : 24*(n/24)+5 = n ∨ 24*(n/24)+11 = n := by omega
  obtain ⟨hl,hr⟩ := hh
  have hf := passGate n hn h3 h8 hm hb
  rcases he with he | he
  · rw [he] at hl
    exact Bool.false_ne_true (hf.symm.trans hl)
  · rw [he] at hr
    exact Bool.false_ne_true (hf.symm.trans hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma finiteLower (n : ℕ) (hn : 107 ≤ n) (h3 : n%3 = 2) (h8 : n%8 = 3 ∨ n%8 = 5)
    (hm : (2^n-1).Prime) (hb : (2^n + 2^((n+1)/2) + 1).Prime) : 12000 ≤ n := by
  have cutoff0 := (block_exclusion 4 60 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (by omega)
  have cutoff1 := (block_exclusion 64 60 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff0)
  have cutoff2 := (block_exclusion 124 48 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff1)
  have cutoff3 := (block_exclusion 172 33 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff2)
  have cutoff4 := (block_exclusion 205 23 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff3)
  have cutoff5 := (block_exclusion 228 16 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff4)
  have cutoff6 := (block_exclusion 244 14 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff5)
  have cutoff7 := (block_exclusion 258 19 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff6)
  have cutoff8 := (block_exclusion 277 12 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff7)
  have cutoff9 := (block_exclusion 289 13 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff8)
  have cutoff10 := (block_exclusion 302 11 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff9)
  have cutoff11 := (block_exclusion 313 10 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff10)
  have cutoff12 := (block_exclusion 323 8 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff11)
  have cutoff13 := (block_exclusion 331 11 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff12)
  have cutoff14 := (block_exclusion 342 9 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff13)
  have cutoff15 := (block_exclusion 351 11 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff14)
  have cutoff16 := (block_exclusion 362 6 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff15)
  have cutoff17 := (block_exclusion 368 7 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff16)
  have cutoff18 := (block_exclusion 375 9 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff17)
  have cutoff19 := (block_exclusion 384 6 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff18)
  have cutoff20 := (block_exclusion 390 4 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff19)
  have cutoff21 := (block_exclusion 394 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff20)
  have cutoff22 := (block_exclusion 399 9 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff21)
  have cutoff23 := (block_exclusion 408 10 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff22)
  have cutoff24 := (block_exclusion 418 4 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff23)
  have cutoff25 := (block_exclusion 422 3 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff24)
  have cutoff26 := (block_exclusion 425 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff25)
  have cutoff27 := (block_exclusion 430 12 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff26)
  have cutoff28 := (block_exclusion 442 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff27)
  have cutoff29 := (block_exclusion 447 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff28)
  have cutoff30 := (block_exclusion 452 4 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff29)
  have cutoff31 := (block_exclusion 456 2 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff30)
  have cutoff32 := (block_exclusion 458 4 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff31)
  have cutoff33 := (block_exclusion 462 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff32)
  have cutoff34 := (block_exclusion 467 8 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff33)
  have cutoff35 := (block_exclusion 475 7 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff34)
  have cutoff36 := (block_exclusion 482 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff35)
  have cutoff37 := (block_exclusion 487 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff36)
  have cutoff38 := (block_exclusion 492 5 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff37)
  have cutoff39 := (block_exclusion 497 2 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff38)
  have cutoff40 := (block_exclusion 499 1 (by decide +kernel) n hn h3 h8 hm hb).resolve_left (not_lt.mpr cutoff39)
  omega

lemma coefficientWindow (k : ℕ) (w : ℕ → ZMod 2) (j : ℕ) (hj : j < k) :
    (∑ i ∈ range k, (C (w i) * X^i : (ZMod 2)[X])).coeff j = w j := by
  rw [finsetSum_coeff]
  simp [hj]

lemma pairWindow (k : ℕ) (f : ℕ → (ZMod 2)[X]) :
    ∑ i ∈ range (2*k+1), f i =
      (∑ i ∈ range (k+1), f (2*i)) + ∑ i ∈ range k, f (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2*i)) (k+1), sum_range_succ (fun i => f (2*i+1)),
      show 2*(k+1) = 2*k+1+1 by omega]
    abel

set_option maxHeartbeats 1500000 in
/-- A fixed binary word constructs an idempotent by separating the two
    halves of its polynomial and then interleaving even and odd powers. -/
lemma wordProducesIdempotent (k : ℕ) (w : ℕ → ZMod 2) (hk : w k = 0)
    (he : ∀ i, i ≤ k → w (2*i) = w i)
    (ho : ∀ i, i < k → w (2*i+1) = w (k+i+1) + w (k+i)) :
    let p : (ZMod 2)[X] := ∑ i ∈ range (2*k+1), C (w i) * X^i
    X^(2*k+1) + X^2 + 1 ∣ p^2 - p := by
  intro p
  let A : (ZMod 2)[X] := ∑ i ∈ range (k+1), C (w i) * X^(2*i)
  let Q : (ZMod 2)[X] := ∑ i ∈ range k, C (w (k+i+1)) * X^(2*i+1)
  have hsq : p^2 = A + Q * X^(2*k+1) := by
    dsimp only [p]
    rw [sum_pow_char, show 2*k+1 = (k+1)+k by omega, sum_range_add]
    dsimp only [Q, A]
    rw [sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, Nat.mul_comm i 2]
    · refine sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_assoc, ← pow_add,
        show (k+1+i)*2 = 2*i+1+(k+1+k) by omega, show k+1+i = k+i+1 by omega]
  have hshift : (∑ i ∈ range k, (C (w (k+i)) * X^(2*i+1) : (ZMod 2)[X])) = Q * X^2 := by
    let h : ℕ → (ZMod 2)[X] := fun i => C (w (k+i)) * X^(2*i+1)
    have h0 : h 0 = 0 := by simp [h, hk]
    have htop : h k = 0 := by simp [h, ← two_mul, he k le_rfl, hk]
    calc
      _ = ∑ i ∈ range (k+1), h i := by rw [sum_range_succ, htop, add_zero]
      _ = ∑ i ∈ range k, h (i+1) := by rw [sum_range_succ', h0, add_zero]
      _ = _ := by
        dsimp only [Q]
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [h]
        rw [mul_assoc, ← pow_add, show 2*(i+1)+1 = 2*i+1+2 by omega, add_assoc k i 1]
  have hp : p = A + (Q + Q * X^2) := by
    dsimp only [p]
    rw [pairWindow, ← hshift]
    dsimp only [A, Q]
    rw [← sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun i hi => ?_
      rw [he i (by have := mem_range.mp hi; omega)]
    · refine sum_congr rfl fun i hi => ?_
      rw [ho i (mem_range.mp hi), map_add, add_mul]
  refine ⟨Q, ?_⟩
  rw [hsq, hp]
  have hz : (2 : (ZMod 2)[X]) = 0 := by simpa using CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination -(Q+Q*X^2) * hz

lemma wordExcludesIrreducible (k : ℕ) (hl : 1 ≤ k)
    (hi : Irreducible (X^(2*k+1) + X^2 + 1 : (ZMod 2)[X]))
    (w : ℕ → ZMod 2) (hk : w k = 0)
    (he : ∀ i, i ≤ k → w (2*i) = w i)
    (ho : ∀ i, i < k → w (2*i+1) = w (k+i+1) + w (k+i)) :
    ∀ j, 0 < j → j ≤ 2*k → w j = 0 := by
  let f := (X^(2*k+1) + X^2 + 1 : (ZMod 2)[X])
  let p : (ZMod 2)[X] := ∑ i ∈ range (2*k+1), C (w i) * X^i
  have hd : f.natDegree = 2*k+1 := by
    have hg : (X^(2*k+1) + X^2 : (ZMod 2)[X]).natDegree = 2*k+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X_pow, natDegree_X_pow]
      omega
    dsimp only [f]
    rw [natDegree_add_eq_left_of_natDegree_lt, hg]
    rw [natDegree_one, hg]
    omega
  have hp : p.natDegree < f.natDegree := by
    rw [hd, Nat.lt_succ_iff]
    apply natDegree_sum_le_of_forall_le
    intro i hi'
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hi'))
  have hdiv : f ∣ p^2 - p := wordProducesIdempotent k w hk he ho
  rw [sq, ← mul_sub_one] at hdiv
  intro j hj hjk
  rw [← coefficientWindow (2*k+1) w j (by omega)]
  change p.coeff j = 0
  rcases hi.prime.dvd_or_dvd hdiv with h | h
  · rw [eq_zero_of_dvd_of_natDegree_lt h hp, coeff_zero]
  · have hs : (p-1).natDegree < f.natDegree :=
      (natDegree_sub_le p 1).trans_lt (max_lt hp (by rw [natDegree_one,hd]; omega))
    rw [sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt h hs), coeff_one, if_neg hj.ne']


/-- Eliminate both integer primality hypotheses by exact tests and produce
    a nonconstant idempotent from the remaining binary equations. -/
theorem exclusion (h1 : H1) (h2 : H2) (n : ℕ) (hn : 107 ≤ n)
    (h3 : n%3 = 2) (h8 : n%8 = 3 ∨ n%8 = 5) (hm : (2^n-1).Prime)
    (hi : Irreducible (X^n + X^2 + 1 : (ZMod 2)[X])) :
    ¬ (2^n + 2^((n+1)/2) + 1).Prime := by
  intro hb
  have lower := finiteLower n hn h3 h8 hm hb
  have hnprime : n.Prime := Nat.Prime.of_mersenne hm
  obtain ⟨k, hk⟩ := hnprime.odd_of_ne_two (by omega)
  rw [hk] at lower h3 h8 hm hi hb hnprime
  have hll := lucas_lehmer_necessity (2*k+1) (by omega) hm
  rw [show (2*k+1+1)/2 = k+1 by omega] at hb
  have hg := (gaussianSeven (k := k) (by omega)).mp hb
  have hc : k%12 = 2 ∨ k%12 = 5 := by omega
  rcases hc with ha | ha
  · obtain ⟨w, hw, he, ho, j, hj, hjk, hne⟩ :=
      h1 k (by omega) ha hnprime hll hg
    exact hne (wordExcludesIrreducible k (by omega) hi w hw he ho j hj hjk)
  · obtain ⟨w, hw, he, ho, j, hj, hjk, hne⟩ :=
      h2 k (by omega) ha hnprime hll hg
    exact hne (wordExcludesIrreducible k (by omega) hi w hw he ho j hj hjk)


theorem main : H1 → H2 → OMA.R_oeis_a291855_R1_H2_R1.H2 := by
  intro h1 h2 n hn h3 h8 hm hi
  exact exclusion h1 h2 n hn h3 h8 hm hi

end OMA.R_oeis_a291855_R1_H2_R1_H2_R1
