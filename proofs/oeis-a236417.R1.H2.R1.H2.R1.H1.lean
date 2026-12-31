import OMAReductions.R_oeis_a236417_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
/-!
Two partition primes suffice for all even inputs from 360 to 1094.
For this pair and the required divisibilities the range is maximal
(in both directions), and the bound 330 on the first summand is sharp.
-/
-- Adapted recurrence, witness format and products lemma from PR 387675.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387675
-- Credit: @ErwinTxp
-- Source: https://oeis.org/A236417 (Sun's partition-prime conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236417.R1.lean (product formulation)

namespace Pair4353
open OMA.S_oeis_a236417

/- The bounded partition recurrence below adapts the proofs for the earlier
   interval and the odd branch. Taking all parts gives pt. Taking odd parts
   and applying Euler's partition theorem gives q. -/
-- Credit: @lennyRug
-- Credit: @Sovexe
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/reductions/oeis-a236417.R1.H3.R1.lean#L66-L222 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/proofs/oeis-a236417.R1.H1.lean#L8-L138 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a236417.R1.H3.R1.H1.R1.H1.lean (partition53)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem counts : r 43 = 61651 ∧ r 53 = 324811 := by
  -- Case analysis evaluates the remaining weight before the next call.
  let canon (f : ℕ → ℕ) (n : ℕ) := match n with
    | 0 => f 0
    | i+1 => f (i+1)
  have canon_eq (f : ℕ → ℕ) (n : ℕ) : canon f n = f n := by cases n <;> rfl
  let c (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ prev k n =>
      match k with
      | 0 => if n = 0 then 1 else 0
      | j+1 => prev j n + if P (j+1) && decide (j+1 ≤ n) then canon (prev (j+1)) (n-(j+1)) else 0)
  have c_zero (P : ℕ → Bool) (f n : ℕ) :
      c P (f+1) 0 n = if n = 0 then 1 else 0 := by rfl
  have c_succ (P : ℕ → Bool) (f k n : ℕ) :
      c P (f+1) (k+1) n = c P f k n + if P (k+1) && decide (k+1 ≤ n) then
        c P f (k+1) (n-(k+1)) else 0 := by
    rw [← canon_eq (c P f (k+1)) (n-(k+1))]
  let S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
    Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

  have S_zero (P : ℕ → Bool) (n : ℕ) : (S P 0 n).card = if n = 0 then 1 else 0 := by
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

  have S_succ (P : ℕ → Bool) (k n : ℕ) :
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

  have c_eq (P : ℕ → Bool) : ∀ f k n : ℕ, k + n < f → c P f k n = (S P k n).card := by
    intro f
    induction f with
    | zero => intro k n h; omega
    | succ f ih =>
      intro k n h
      cases k with
      | zero => rw [c_zero P f n, S_zero P n]
      | succ k =>
        rw [c_succ P f k n, S_succ P k n, ih k n (by omega)]
        congr 1
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ih (k + 1) (n - (k + 1)) (by omega)
        · rfl

  have pt_eq (n : ℕ) : pt n = c (fun _ => true) (2 * n + 1) n n := by
    rw [c_eq (fun _ => true) (2*n+1) n n (by omega), pt, ← Finset.card_univ]
    congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
    intro i hi
    exact Nat.Partition.le_of_mem_parts hi

  have q_eq (n : ℕ) : q n = c (fun i => i % 2 == 1) (2 * n + 1) n n := by
    rw [c_eq (fun i => i % 2 == 1) (2*n+1) n n (by omega), q, ← Nat.Partition.card_odds_eq_card_distincts]
    congr 1
    ext x
    simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
    constructor
    · intro h i hi
      exact ⟨Nat.Partition.le_of_mem_parts hi, h i hi⟩
    · intro h i hi
      exact (h i hi).2

  refine ⟨?_, ?_⟩
  all_goals
    rw [r, pt_eq, q_eq]
    unfold c canon
    decide +kernel

lemma special (p : ℕ) (h : p = 43 ∨ p = 53) :
    p.Prime ∧ (r p).Prime := by
  obtain ⟨h43, h53⟩ := counts
  rcases h with rfl | rfl
  · rw [h43]
    norm_num
  · rw [h53]
    norm_num

/-- In this interval the only two primes needed are 43 and 53. -/
abbrev Fits (n x : ℕ) : Prop :=
  let y := n-x
  let p := 2 * (x.totient / 4 + y.totient / 24) + 1
  0 < x ∧ x < n ∧ 4 ∣ x.totient ∧ 24 ∣ y.totient ∧ (p = 43 ∨ p = 53)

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
  0 < x ∧ x < n ∧ 4 ∣ a ∧ 24 ∣ b ∧ (p=43 ∨ p=53)

theorem check_iff (n x : ℕ) (hn : n<2048) (hx : x<2048) : Check n x ↔ Fits n x := by
  unfold Check Fits
  rw [phi_eq 11 _ hx,phi_eq 11 _ (by omega : n-x<2048)]

/-- First summands, indexed by n = 360 + 2i. -/
def leftTable : List ℕ :=
  [37, 77, 51, 29, 146, 148, 85, 69, 41, 93, 57, 91, 99, 63, 208, 55,
   65, 69, 61, 65, 148, 37, 152, 29, 93, 53, 77, 99, 65, 122, 124, 51,
   53, 17, 63, 73, 105, 99, 128, 35, 188, 35, 136, 13, 45, 154, 45, 21,
   105, 154, 116, 35, 65, 39, 111, 65, 15, 117, 69, 128, 165, 105, 51, 29,
   124, 178, 37, 13, 37, 69, 128, 21, 105, 196, 116, 25, 57, 39, 57, 33,
   45, 51, 13, 41, 51, 53, 5, 69, 148, 5, 55, 87, 61, 87, 106, 85,
   37, 106, 124, 13, 53, 35, 69, 21, 35, 182, 39, 92, 25, 35, 85, 39,
   25, 136, 39, 122, 15, 45, 51, 104, 152, 164, 25, 5, 164, 85, 33, 176,
   128, 63, 25, 37, 13, 106, 33, 112, 21, 55, 41, 29, 17, 57, 15, 110,
   63, 55, 170, 75, 160, 74, 25, 25, 92, 39, 33, 13, 45, 29, 5, 13,
   82, 74, 76, 21, 25, 39, 64, 15, 33, 100, 68, 15, 41, 80, 13, 35,
   5, 39, 21, 55, 5, 76, 96, 82, 5, 102, 39, 102, 216, 45, 64, 92,
   68, 58, 120, 35, 82, 13, 80, 35, 5, 21, 29, 112, 45, 100, 96, 330,
   52, 102, 5, 106, 130, 112, 104, 13, 51, 70, 72, 21, 65, 74, 74, 41,
   25, 68, 58, 74, 33, 17, 44, 17, 92, 50, 51, 92, 13, 74, 76, 66,
   21, 58, 13, 116, 106, 32, 21, 64, 32, 34, 88, 56, 40, 5, 13, 51,
   48, 114, 21, 60, 5, 50, 60, 72, 15, 84, 26, 28, 35, 26, 28, 36,
   90, 45, 36, 56, 156, 5, 88, 58, 5, 112, 56, 72, 25, 16, 16, 20,
   20, 24, 24, 110, 30, 30, 204, 35, 76, 39, 144, 13, 45, 66, 76, 21,
   96, 190, 8, 10, 12, 82, 5, 150, 8, 10, 12, 28, 74, 76, 44, 36,
   8, 10, 12, 56, 21, 35, 64, 26, 28, 64, 45, 17, 36, 64, 5, 42,
   56, 70, 66, 58, 88, 78, 52, 70, 26, 28, 17, 78, 68, 36, 44, 8,
   10, 12, 80, 40, 36, 8, 10, 12, 110, 66, 44, 15, 122, 26, 28, 80]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem table_ok : ∀ i : Fin 368,
    Check (360 + 2*i.val) (leftTable.getD i.val 0) ∧ leftTable.getD i.val 0 ≤ 330 := by
  decide +kernel

theorem cover (n : ℕ) (lo : 360 ≤ n) (hi : n ≤ 1094) (he : n%2=0) :
    ∃ x ≤ 330, Fits n x := by
  let i : Fin 368 := ⟨(n-360)/2,by omega⟩
  have en : 360 + 2*i.val = n := by dsimp [i]; omega
  have ht := table_ok i
  rw [en] at ht
  exact ⟨_,ht.2,(check_iff _ _ (by omega) (by have := ht.2; omega)).mp ht.1⟩

/- The first summand bound is optimal. Both adjacent even integers
fail for the pair 43, 53 with these divisibility requirements. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem limits : (∀ x < 330, ¬ Fits 774 x) ∧
    (∀ x, ¬ Fits 358 x) ∧ (∀ x, ¬ Fits 1096 x) := by
  have h : ∀ x : Fin 1096, (x.val < 330 → ¬ Check 774 x.val) ∧
      ¬ Check 358 x.val ∧ ¬ Check 1096 x.val := by decide +kernel
  refine ⟨fun x hx hf => (h ⟨x,by omega⟩).1 hx ((check_iff _ _ (by decide) (by omega)).mpr hf),
    fun x hf => ?_, fun x hf => ?_⟩
  · have hx : x<358 := hf.2.1
    exact (h ⟨x,by omega⟩).2.1 ((check_iff _ _ (by decide) (by omega)).mpr hf)
  · have hx : x<1096 := hf.2.1
    exact (h ⟨x,hx⟩).2.2 ((check_iff _ _ (by decide) (by omega)).mpr hf)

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

end Pair4353

open Pair4353 in
theorem OMA.solution : OMA.R_oeis_a236417_R1_H2_R1_H2_R1.H1 := by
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
