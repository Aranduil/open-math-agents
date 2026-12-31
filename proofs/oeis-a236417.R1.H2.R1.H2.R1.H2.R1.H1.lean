import OMAReductions.R_oeis_a236417_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a236417.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a236417.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Aranduil

/-!
## A three-prime certificate for all 498 even inputs in the interval

The primes 53, 83 and 257 suffice. To reach the larger partition argument,
encode the truncated generating series in base B = 2^(2N+1). The coefficient
bound below prevents carries. Adding part j amounts to multiplication by a
geometric sum, evaluated using a single exact division modulo B^(N+1).
This computes ordinary partitions and odd-part partitions, the latter
counting distinct partitions by Euler's theorem. For the largest difference
we use a two-level Lucas primality certificate.
-/

namespace PackedPartition
open OMA.S_oeis_a236417

-- The bounded partition recurrence and the Euler step are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/proofs/oeis-a236417.R1.H3.R1.H1.R1.H2.R1.H1.lean#L108-L192 (via LTS Wiki)
-- Credit: @huurou
-- Credit: @lennyRug
-- Credit: @Sovexe
-- Credit: @kumagi
-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/proofs/oeis-a236417.R1.H1.lean#L8-L138
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/reductions/oeis-a236417.R1.H3.R1.lean#L66-L222
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bba6449b86c6593cc62823b40a7529b22b1f54bc/proofs/oeis-a236417.R1.H3.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/90d50c2cf2877425f1fcbfb5cf2291f1c387cdb2/proofs/oeis-a236417.R1.H2.R1.H2.R1.H1.lean

def S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

theorem S_zero (P : ℕ → Bool) (n : ℕ) :
    (S P 0 n).card = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have : S P 0 0 = Finset.univ := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i hi
      have h1 := x.parts_pos hi
      have h2 := Nat.Partition.le_of_mem_parts hi
      omega
    rw [this, Finset.card_univ, Fintype.card_unique]
  · dsimp only [S]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hne : x.parts ≠ 0 := by
      intro h0
      have := x.parts_sum
      rw [h0] at this
      simp at this
      exact h this.symm
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := x.parts_pos hi
    have h2 := (hx i hi).1
    omega

theorem S_succ (P : ℕ → Bool) (k n : ℕ) :
    (S P (k + 1) n).card = (S P k n).card +
      if P (k + 1) && decide (k + 1 ≤ n) then (S P (k + 1) (n - (k + 1))).card else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (s := S P (k + 1) n)
    (fun x => (k + 1) ∉ x.parts)]
  congr 1
  · congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hk⟩ i hi
      have h3 := h i hi
      refine ⟨?_, h3.2⟩
      have : i ≠ k + 1 := fun e => hk (e ▸ hi)
      omega
    · intro h
      refine ⟨fun i hi => ⟨by have := (h i hi).1; omega, (h i hi).2⟩, fun hk => ?_⟩
      have := (h _ hk).1
      omega
  · split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hP, hle⟩ := hc
      refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle
        ⟨x, not_not.1 (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hx.1 i (Multiset.mem_of_mem_erase hi)
      · intro x hx y hy h
        have := (Equiv.injective _) h
        exact congrArg Subtype.val this
      · intro y hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hp : (((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1).parts
            = (k + 1) ::ₘ y.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
        refine ⟨((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i hi
            rw [hp, Multiset.mem_cons] at hi
            rcases hi with rfl | hi
            · exact ⟨le_rfl, hP⟩
            · exact hy i hi
          · rw [not_not, hp]
            exact Multiset.mem_cons_self _ _
        · exact Equiv.apply_symm_apply _ y
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [not_not] at hk
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(hx _ hk).2, Nat.Partition.le_of_mem_parts hk⟩

theorem pt_eq_count (n N : ℕ) (hn : n ≤ N) :
    pt n = (S (fun _ => true) N n).card := by
  rw [pt, ← Finset.card_univ]
  congr 1
  ext x
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
  intro i hi
  exact (Nat.Partition.le_of_mem_parts hi).trans hn

theorem q_eq_count (n N : ℕ) (hn : n ≤ N) :
    q n = (S (fun i => i % 2 == 1) N n).card := by
  rw [q,
    ← Nat.Partition.card_odds_eq_card_distincts]
  congr 1
  ext x
  simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
  constructor
  · intro h i hi
    exact ⟨(Nat.Partition.le_of_mem_parts hi).trans hn, h i hi⟩
  · intro h i hi
    exact (h i hi).2
def radix (N : ℕ) := 2 ^ (2*N+1)

def truncSeries (B N j : ℕ) :=
  (B ^ (j * (N / j + 1)) - 1) / (B^j - 1)

def compute (P : ℕ → Bool) (B N : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
      let v := compute P B N k
      if P (k+1) then v * truncSeries B N (k+1) % B^(N+1) else v

def digit (B n z : ℕ) : ℕ := z % B^(n+1) / B^n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem check :
    let b := radix 257
    let u := compute (fun _ => true) b 257 257
    let v := compute (fun i => i%2 == 1) b 257 257
    digit b 53 u - digit b 53 v = 324811 ∧
    digit b 83 u - digit b 83 v = 23236771 ∧
    digit b 257 u - digit b 257 v = 394711241760293 := by
  decide +kernel

/-- Encode the first t coefficients of the partition series, allowing parts up to k. -/
def pack (P : ℕ → Bool) (B k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => pack P B k t + (S P k t).card * B^t

theorem pack_zero (P : ℕ → Bool) (B N : ℕ) : pack P B 0 (N+1) = 1 := by
  induction N with
  | zero => simp [pack, S_zero]
  | succ N ih => rw [pack, ih, S_zero]; simp

theorem pack_congr (P : ℕ → Bool) (B k m t : ℕ) (h : m ≤ t) :
    pack P B k t ≡ pack P B k m [MOD B^m] := by
  induction t, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ t ht ih =>
    rw [pack]
    have hz : (S P k t).card * B^t ≡ 0 [MOD B^m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow B ht) _)
    exact (ih.add hz).trans (by rw [add_zero])

theorem pack_same (P : ℕ → Bool) (B k m : ℕ)
    (h : P (k+1) ≠ true ∨ m ≤ k+1) : pack P B (k+1) m = pack P B k m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h' : (P (k+1) && decide (k+1 ≤ m)) ≠ true := by
      simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨hp, hm⟩
      rcases h with hf | hl
      · exact hf hp
      · omega
    rw [pack, pack, ih (h.imp_right (by omega)), S_succ, if_neg h', add_zero]

theorem pack_shift (P : ℕ → Bool) (B k t : ℕ) (hp : P (k+1) = true) :
    pack P B (k+1) (k+1+t) =
      pack P B k (k+1+t) + pack P B (k+1) t * B^(k+1) := by
  induction t with
  | zero => rw [Nat.add_zero, pack_same P B k (k+1) (.inr le_rfl), show pack P B (k+1) 0 = 0 from rfl, zero_mul, add_zero]
  | succ t ih =>
    rw [← Nat.add_assoc, pack, pack, ih, pack, S_succ]
    have h : (P (k+1) && decide (k+1 ≤ k+1+t)) = true := by simp [hp]
    rw [if_pos h, Nat.add_sub_cancel_left, pow_add]
    ring

theorem pack_recurrence (P : ℕ → Bool) (B k N : ℕ) (hk : k ≤ N)
    (hp : P (k+1) = true) :
    pack P B (k+1) (N+1) ≡
      pack P B k (N+1) + pack P B (k+1) (N+1) * B^(k+1) [MOD B^(N+1)] := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ N+1 by omega)
  rw [ht]
  have h := pack_congr P B (k+1) t (k+1+t) (by omega)
  have hc : pack P B (k+1) t * B^(k+1) ≡
      pack P B (k+1) (k+1+t) * B^(k+1) [MOD B^(k+1+t)] := by
    rw [pow_add, mul_comm (B^(k+1)) (B^t)]
    exact h.symm.mul_right' (B^(k+1))
  conv_lhs => rw [pack_shift P B k t hp]
  exact hc.add_left _

/-- The factor 1+B^j+…+B^(j⌊N/j⌋) cancels the shift, including when j divides N. -/
theorem geometric (B N j X Y : ℕ) (hb : 0 < B) (hj : 0 < j)
    (h : X ≡ Y + X * B^j [MOD B^(N+1)]) :
    X ≡ Y * truncSeries B N j [MOD B^(N+1)] := by
  let L := j * (N/j + 1)
  let T := truncSeries B N j
  have hl : N+1 ≤ L := by
    have hm := Nat.mod_lt N hj
    have he := Nat.mod_add_div N j
    dsimp [L]
    rw [mul_add, mul_one]
    omega
  have he : B^j * T + 1 = B^L + T := by
    have e : (B^j - 1) * T = B^L - 1 :=
      Nat.mul_div_cancel' (Nat.pow_sub_one_dvd_pow_sub_one B (dvd_mul_right j _))
    rw [Nat.sub_mul, one_mul] at e
    have ht : T ≤ B^j * T := Nat.le_mul_of_pos_left T (pow_pos hb j)
    have hL : 0 < B^L := pow_pos hb L
    omega
  have hz : X * B^L ≡ 0 [MOD B^(N+1)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow B hl) _)
  have hc : X * T + X ≡ X * T + Y * T [MOD B^(N+1)] := by
    apply ((h.mul_right T).add_right X).trans
    rw [add_mul, add_assoc, mul_assoc X, ← mul_add_one, he, mul_add]
    simpa only [zero_add, add_comm (Y * T)] using (hz.add_right (X * T)).add_left (Y * T)
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hc

theorem compute_spec (P : ℕ → Bool) (B N : ℕ) (hb : 0 < B) :
    ∀ k ≤ N, compute P B N k ≡ pack P B k (N+1) [MOD B^(N+1)] := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [compute, pack_zero]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rw [compute]
    split
    next hp =>
      apply (Nat.mod_modEq _ _).trans
      apply (hprev.mul_right _).trans
      exact (geometric B N (k+1) _ _ hb (Nat.succ_pos k)
        (pack_recurrence P B k N (by omega) hp)).symm
    next hp =>
      rw [pack_same P B k _ (.inl hp)]
      exact hprev

/-- Each child of the bounded partition recurrence decreases k + n. -/
theorem count_bound (P : ℕ → Bool) (k n : ℕ) : (S P k n).card ≤ 2^(k+n) := by
  induction k generalizing n with
  | zero =>
    rw [S_zero]
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.zero_le _
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | h n ih' =>
      rw [S_succ, show k+1+n = k+n+1 by omega, pow_succ, mul_two]
      refine Nat.add_le_add (ih n) ?_
      split
      next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact (ih' (n-(k+1)) (by omega)).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      next => exact Nat.zero_le _

theorem small_digit (P : ℕ → Bool) (N n : ℕ) (hn : n ≤ N) :
    (S P N n).card < radix N := by
  exact (count_bound P N n).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : N+n < 2*N+1))

theorem pack_bound (P : ℕ → Bool) (N m : ℕ) (h : m ≤ N+1) :
    pack P (radix N) N m < (radix N)^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack, pow_succ, mul_comm ((radix N)^m)]
    have hi := small_digit P N m (by omega)
    have hm := Nat.mul_le_mul_right ((radix N)^m) hi
    rw [Nat.succ_mul] at hm
    have := ih (by omega)
    omega

/-- Coefficients through N can therefore be read back with no carries. -/
theorem read_count (P : ℕ → Bool) (N n : ℕ) (hn : n ≤ N) :
    digit (radix N) n (compute P (radix N) N N) = (S P N n).card := by
  have hc := compute_spec P (radix N) N (by unfold radix; positivity) N le_rfl
  have hm := (hc.of_dvd (pow_dvd_pow (radix N) (Nat.succ_le_succ hn))).trans
    (pack_congr P (radix N) N (n+1) (N+1) (by omega))
  unfold digit
  change _ % _ = _ % _ at hm
  rw [hm, Nat.mod_eq_of_lt (pack_bound P N (n+1) (by omega)), pack]
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_left _ _
  · rw [Nat.succ_mul, add_comm]
    exact Nat.add_lt_add_left (pack_bound P N n (by omega)) _

theorem values : r 53 = 324811 ∧ r 83 = 23236771 ∧ r 257 = 394711241760293 := by
  have h := check
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · rw [r, pt_eq_count 53 257 (by omega), q_eq_count 53 257 (by omega),
      ← read_count _ 257 53 (by omega), ← read_count _ 257 53 (by omega)]
    exact h.1
  · rw [r, pt_eq_count 83 257 (by omega), q_eq_count 83 257 (by omega),
      ← read_count _ 257 83 (by omega), ← read_count _ 257 83 (by omega)]
    exact h.2.1
  · rw [r, pt_eq_count 257 257 (by omega), q_eq_count 257 257 (by omega),
      ← read_count _ 257 257 (by omega), ← read_count _ 257 257 (by omega)]
    exact h.2.2

/- Lucas certificates for the largest partition prime. -/
set_option maxHeartbeats 1500000 in
theorem prime257 : Nat.Prime 394711241760293 := by
  have hp : Nat.Prime 194458577 := by
    apply lucas_primality _ (3 : ZMod 194458577)
    · norm_num; reduce_mod_char
    intro q hq hd
    rw [show 194458577 - 1 = 2*2*2*2*13*934897 from by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 934897), or_self] at hd
    rcases hd with (rfl | rfl) | rfl <;> norm_num <;> reduce_mod_char <;> decide +kernel
  apply lucas_primality _ (2 : ZMod 394711241760293)
  · norm_num; reduce_mod_char
  intro q hq hd
  rw [show 394711241760293 - 1 = 2*2*23*22063*194458577 from by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 22063),
    Nat.prime_dvd_prime_iff_eq hq hp, or_self] at hd
  rcases hd with ((rfl | rfl) | rfl) | rfl <;> norm_num <;> reduce_mod_char <;> decide +kernel

theorem special (p : ℕ) (h : p = 53 ∨ p = 83 ∨ p = 257) : p.Prime ∧ (r p).Prime := by
  obtain ⟨h53, h83, h257⟩ := values
  rcases h with rfl | rfl | rfl
  · rw [h53]
    norm_num
  · rw [h83]
    norm_num
  · rw [h257]
    exact ⟨by norm_num, prime257⟩

/- The totient evaluator, certificate format and conversion to prime products
   adapt the preceding even interval. The table below is new. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/90d50c2cf2877425f1fcbfb5cf2291f1c387cdb2/proofs/oeis-a236417.R1.H2.R1.H2.R1.H1.lean#L182-L313
-- Credit: @PythonProgrammer77
-- Adapted recurrence, witness format and products lemma from PR 387675.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387675
-- Credit: @ErwinTxp
-- Source: https://oeis.org/A236417 (Sun's partition-prime conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236417.R1.lean (product formulation)

/-- Three partition primes suffice on the interval. -/
abbrev Fits (n x : ℕ) : Prop :=
  let y := n-x
  let p := 2 * (x.totient / 4 + y.totient / 24) + 1
  0 < x ∧ x < n ∧ 4 ∣ x.totient ∧ 24 ∣ y.totient ∧ (p = 53 ∨ p = 83 ∨ p = 257)

/-- Strip at most s prime factors, with multiplicity. -/
def phi : ℕ → ℕ → ℕ
  | 0, n => n
  | s+1, n =>
    if n≤1 then n else
    let p := n.minFac
    let m := n/p
    (if p ∣ m then p else p-1) * phi s m

theorem phi_eq (s n : ℕ) (hn : n < 2^s) : phi s n = n.totient := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    rfl
  | succ s ih =>
    rw [phi]
    split
    · interval_cases n <;> rfl
    · have hp := Nat.minFac_prime (show n≠1 by omega)
      have hd := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm : n/n.minFac < 2^s := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
        rw [pow_succ] at hn
        exact hn.trans_le (Nat.mul_le_mul_left _ hp.two_le)
      dsimp only
      rw [ih _ hm]
      split
      next h => exact (Nat.totient_mul_of_prime_of_dvd hp h).symm.trans (congrArg Nat.totient hd)
      next h => exact (Nat.totient_mul_of_prime_of_not_dvd hp h).symm.trans (congrArg Nat.totient hd)

/-- For inputs below 2048, eleven divisions suffice. -/
abbrev Check (n x : ℕ) : Prop :=
  let a := phi 11 x
  let b := phi 11 (n-x)
  let p := 2*(a/4+b/24)+1
  0 < x ∧ x < n ∧ 4 ∣ a ∧ 24 ∣ b ∧ (p=53 ∨ p=83 ∨ p=257)

theorem check_iff (n x : ℕ) (hn : n<2048) (hx : x<2048) : Check n x ↔ Fits n x := by
  unfold Check Fits
  rw [phi_eq 11 _ hx,phi_eq 11 _ (by omega : n-x<2048)]

/-- First summands, indexed by n = 998 + 2i. -/
def leftTable : List ℕ :=
  [324, 13, 37, 116, 110, 21, 35, 194, 39, 52, 160, 45, 15, 340, 64, 5,
   68, 56, 70, 72, 99, 88, 5, 52, 51, 56, 174, 17, 78, 68, 88, 17,
   70, 53, 50, 53, 53, 5, 234, 84, 91, 110, 66, 96, 15, 122, 35, 112,
   39, 340, 111, 45, 80, 32, 34, 85, 15, 40, 15, 80, 52, 45, 56, 70,
   72, 64, 5, 17, 26, 28, 26, 28, 37, 36, 44, 36, 42, 50, 42, 90,
   13, 41, 44, 172, 21, 50, 16, 132, 20, 69, 24, 164, 174, 16, 96, 20,
   35, 24, 39, 52, 15, 16, 82, 20, 93, 24, 5, 10, 12, 8, 10, 12,
   78, 138, 78, 32, 34, 16, 82, 20, 90, 24, 51, 48, 30, 26, 28, 88,
   50, 29, 36, 25, 29, 39, 164, 33, 45, 52, 16, 56, 20, 34, 24, 52,
   40, 30, 69, 52, 48, 56, 35, 110, 39, 65, 60, 16, 70, 20, 5, 24,
   44, 25, 30, 25, 138, 33, 82, 33, 110, 48, 136, 66, 26, 28, 92, 60,
   8, 10, 12, 56, 17, 64, 51, 68, 202, 146, 70, 8, 10, 12, 20, 15,
   24, 13, 122, 30, 90, 21, 64, 64, 68, 60, 25, 96, 154, 82, 33, 80,
   88, 26, 28, 116, 8, 10, 12, 15, 140, 42, 102, 68, 164, 5, 92, 100,
   15, 80, 120, 52, 35, 56, 39, 224, 146, 45, 212, 25, 70, 16, 122, 16,
   78, 20, 52, 24, 30, 120, 30, 37, 69, 16, 52, 20, 56, 24, 102, 78,
   30, 57, 84, 52, 8, 10, 12, 78, 35, 52, 39, 56, 70, 15, 110, 20,
   78, 24, 64, 72, 30, 156, 69, 188, 8, 10, 12, 168, 33, 44, 300, 84,
   29, 64, 90, 68, 112, 102, 5, 433, 66, 44, 250, 56, 50, 130, 110, 5,
   122, 96, 44, 72, 66, 50, 64, 76, 68, 84, 74, 76, 90, 66, 32, 34,
   104, 32, 32, 34, 108, 40, 40, 35, 70, 39, 48, 25, 45, 68, 114, 33,
   60, 80, 15, 80, 92, 150, 198, 64, 136, 5, 25, 96, 26, 28, 33, 80,
   64, 36, 58, 120, 42, 120, 180, 60, 26, 28, 102, 138, 914, 36, 106, 202,
   42, 52, 74, 52, 176, 16, 116, 20, 138, 24, 70, 72, 8, 10, 12, 92,
   20, 16, 24, 20, 52, 24, 56, 25, 30, 188, 70, 33, 80, 16, 50, 20,
   66, 24, 561, 102, 30, 44, 66, 64, 50, 32, 34, 8, 10, 12, 8, 10,
   12, 48, 40, 16, 96, 16, 48, 20, 138, 24, 5, 16, 26, 20, 26, 24,
   120, 36, 30, 36, 42, 66, 42, 78, 78, 445, 52, 84, 56, 16, 16, 20,
   20, 24, 24, 52, 30, 30, 114, 78, 160, 52, 84, 56, 70, 72, 892, 78,
   78, 164, 70, 72, 353, 8, 10, 12, 44, 52, 128, 50, 90, 353, 16, 80,
   20, 8, 10, 12, 34, 30, 78, 40, 50, 58, 74, 48, 90, 220, 96, 138,
   66, 8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem table_ok : ∀ i : Fin 498,
    Check (998 + 2*i.val) (leftTable.getD i.val 0) ∧ leftTable.getD i.val 0 ≤ 914 := by
  decide +kernel

theorem cover (n : ℕ) (lo : 998 ≤ n) (hi : n ≤ 1992) (he : n%2=0) :
    ∃ x ≤ 914, Fits n x := by
  let i : Fin 498 := ⟨(n-998)/2,by omega⟩
  have en : 998 + 2*i.val = n := by dsimp [i]; omega
  have ht := table_ok i
  rw [en] at ht
  exact ⟨_,ht.2,(check_iff _ _ (by omega) (by have := ht.2; omega)).mp ht.1⟩


/- At n=1726, the cap of 914 is sharp for this triple. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem sharp : ∀ x < 914, ¬ Fits 1726 x := by
  have h : ∀ i : Fin 914, ¬ Check 1726 i.val := by decide +kernel
  exact fun x hx hf => h ⟨x,hx⟩ ((check_iff _ _ (by decide) (by omega)).mpr hf)

/-- Recover both product identities with a common support from Euler's product formula. -/
lemma products {k : ℕ} (hk : 0 < k) :
    ∃ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime) ∧
      (∏ p ∈ S, p ^ (e p + 1)) = k ∧ (∏ p ∈ S, p ^ e p * (p - 1)) = k.totient := by
  refine ⟨k.primeFactors, fun p => k.factorization p - 1,
    fun _ hp => Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
  · refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hk.ne').symm
    refine Finset.prod_congr rfl fun p hp => ?_
    have h : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k.factorization p)]
  · rw [Nat.totient_eq_prod_factorization hk.ne', Finsupp.prod, Nat.support_factorization]

end PackedPartition

open PackedPartition in
theorem OMA.solution : OMA.R_oeis_a236417_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu he
  obtain ⟨x,_,ht⟩ := cover n (by omega) (by omega) he
  let y := n - x
  obtain ⟨hx, hxn, hd, he', hp⟩ := ht
  have hy : 0 < y := Nat.sub_pos_of_lt hxn
  obtain ⟨S, e, hs, hsx, hse⟩ := products hx
  obtain ⟨T, f, ht, hty, htf⟩ := products hy
  refine ⟨x.totient / 4, y.totient / 24, S, T, e, f, hs, ht,
    hse.trans (Nat.mul_div_cancel' hd).symm,
    htf.trans (Nat.mul_div_cancel' he').symm, ?_, special _ hp⟩
  rw [hsx, hty]
  exact Nat.add_sub_of_le hxn.le
