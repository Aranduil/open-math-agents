import OMAReductions.R_oeis_a236417_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# A sharp partition-prime bound for the high-divisibility condition

For n ≡ 1 mod 4 between 1503 and 4817, the two primes 257 and 269
suffice. No smaller uniform bound works even in the requested interval,
since n = 2657 forces p ≥ 269. At 4821 no p ≤ 269 works.

For all n from 1503 through 4434, the same two primes suffice except
at 1619, 1702 and 2078, where we use 53 and 83. We prove that any set
of primes bounded by 269 covering this interval has at least four
elements, and that at 4435 no p ≤ 269 works.

The packed generating functions below count unrestricted partitions and
partitions into odd parts. We check a whole list of possible prime indices
with the same two packed integers, certifying the exclusions as well as
the four positive cases. The totient certificate stores just one summand
per input. Both the other summand and the prime are recovered from it.
-/

-- Credit: @Aranduil
-- Adapted packed series, Lucas proof for r 257 and totient evaluator.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2e1c291750133e6589d2affea60cb18791d1c69/proofs/oeis-a236417.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://oeis.org/A236417


namespace TotientWindows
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


private def valAt (p : ℕ) : ℕ :=
  let B := radix 269
  digit B p (compute (fun _ => true) B 269 269) -
    digit B p (compute (fun i => i%2 == 1) B 269 269)

private theorem valAt_eq {p : ℕ} (hp : p ≤ 269) : valAt p = r p := by
  dsimp only [valAt]
  rw [r, pt_eq_count p 269 hp, q_eq_count p 269 hp,
    read_count _ 269 p hp, read_count _ 269 p hp]

/-- The only four indices we need for positive witnesses. -/
def selected (p : ℕ) : Prop := p = 53 ∨ p = 83 ∨ p = 257 ∨ p = 269

instance (p : ℕ) : Decidable (selected p) := by unfold selected; infer_instance

/-- A superset of the possible prime indices up to 269. -/
def allowed (p : ℕ) : Prop := p = 13 ∨ p = 23 ∨ p = 43 ∨ p = 71 ∨ p = 107 ∨ selected p

instance (p : ℕ) : Decidable (allowed p) := by unfold allowed; infer_instance

private def bad (m : ℕ) : Prop :=
  m ≤ 1 ∨ ∃ d ∈ ([2,3,5,7,13,19,31,37,53,71,113,281,6053] : List ℕ),
    1 < d ∧ d < m ∧ d ∣ m

private instance (m : ℕ) : Decidable (bad m) := by unfold bad; infer_instance

private theorem bad_not_prime {m : ℕ} (h : bad m) : ¬ m.Prime := by
  intro hp
  rcases h with h | ⟨d, _, hd, lt, dv⟩
  · exact (not_lt_of_ge h) hp.one_lt
  · rcases (Nat.dvd_prime hp).mp dv with rfl | rfl <;> omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem partition_check :
    valAt 53 = 324811 ∧ valAt 83 = 23236771 ∧
    valAt 257 = 394711241760293 ∧ valAt 269 = 974810854926641 ∧
    ∀ i : Fin 270, i.val.Prime → allowed i.val ∨ bad (valAt i.val) := by
  decide +kernel

theorem allowed_of_prime {p : ℕ} (hp : p.Prime) (hr : (r p).Prime) (hle : p ≤ 269) :
    allowed p := by
  have h : allowed p ∨ bad (valAt p) :=
    partition_check.2.2.2.2 ⟨p, by omega⟩ hp
  rw [valAt_eq hle] at h
  exact h.resolve_right (fun hb => bad_not_prime hb hr)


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


theorem prime269 : Nat.Prime 974810854926641 := by
  apply lucas_primality _ (3 : ZMod 974810854926641)
  · norm_num; reduce_mod_char
  intro q hq hd
  rw [show 974810854926641 - 1 = 2*2*2*2*5*1367*51599*172751 from by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1367),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 51599),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 172751), or_self] at hd
  rcases hd with (((rfl | rfl) | rfl) | rfl) | rfl <;> norm_num <;> reduce_mod_char <;> decide +kernel

theorem selected_prime {p : ℕ} (h : selected p) : p.Prime ∧ (r p).Prime := by
  have hle : p ≤ 269 := by unfold selected at h; omega
  rw [← valAt_eq hle]
  obtain ⟨h53, h83, h257, h269, _⟩ := partition_check
  rcases h with rfl | rfl | rfl | rfl
  · rw [h53]
    norm_num
  · rw [h83]
    norm_num
  · rw [h257]
    exact ⟨by norm_num, prime257⟩
  · rw [h269]
    exact ⟨by norm_num, prime269⟩


-- Credit: @PythonProgrammer77
-- Adapted recurrence, witness format and products lemma from PR 387675.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387675
-- Credit: @ErwinTxp
-- Source: https://oeis.org/A236417 (Sun's partition-prime conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236417.R1.lean (product formulation)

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

/-- The simultaneous totient conditions before removing powers of two. -/
def Fits (n p : ℕ) : Prop :=
  p.Prime ∧ (r p).Prime ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = n ∧
    4 ∣ u.totient ∧ 24 ∣ v.totient ∧ 12*p = 6*u.totient + v.totient + 12

/-- Store one 13-bit summand at each offset from 1503.
To regenerate, scan u from 1 to n-1, taking the first u satisfying
the row predicate below. Use 0 for unused offsets. The least significant
13 bits are for n = 1503. The proof only uses the checked row predicate. -/
private def pick (i : ℕ) : ℕ :=
  (0x3500000000000374000000000085800000000003b40000000000028000000000006000000000000500000000000040000000000030400000000000c800000000003a00000000000660000000000030400000000004c400000000003340000000000198000000000048400000000000f000000000002f000000000006d000000000000c0000000000033400000000000a00000000000274000000000008000000000003e4000000000010800000000003b000000000002b4000000000022800000000000c800000000001a80000000000894000000000007800000000000e800000000003c00000000000434000000000054c000000000022400000000002f0000000000044c000000000019800000000002ec00000000000f00000000000228000000000039800000000000c0000000000030000000000000a000000000002e00000000000080000000000057800000000005dc00000000006a8000000000053400000000002800000000000030000000000002000000000002c8000000000042400000000001b80000000000220000000000040400000000001e0000000000042c0000000000404000000000045c000000000014800000000002b40000000000180000000000048c00000000003a400000000003200000000000140000000000025400000000005e40000000000110000000000010000000000002c0000000000008800000000003d8000000000029000000000001c80000000000318000000000053400000000001a800000000002e800000000000600000000000050000000000004000000000002d400000000003a4000000000012800000000002a400000000002680000000000374000000058827407208a06183082220b00d902f806a11e08e854c2c80f704d80a814a0a40e501f804a02404f81e84780f604780f018601c0b800681ea0be04685cc02a06c10100c01aa0b60b2046801a098031807834009404482480ba018121008041001403d8350400010007833016212f161054009a04c00881285e40f6065825016209203b83740ea0b201f82e007a0d703784ac0720b2179030417211313002c05c00aa1b303700c205c02f84680ee13c02d828004a16805c87300de12104884506d811e106032015e1130da040008a0b003084600be10b21f02200b61500ce04d414a0a415802001360e804f82c00e60ae03880780f60ec02483140e6018052829055001411600c01fe01000784844f00ee0d600a04e80ee02c854c1ce02219000803b006a02c83804e80e902a81a811a0de0fa033030811800883601d627013c03400f60bc13a03004e41140ca81d04841030fe02e01620c211505281860b206784704a80be187044816e0aa06683644340b60ac81e01220d901a82800ae13f0e2034406a0d110905541760e408982b811a066081837813614704c81801520d804c822013e23007b82500e20920e8020013a0b511c014011a1030e5030410e0cc06183080e610815a011028e0f70ca01000ee0c006a82d80ee0f603a80f011a0ae0e203d806607811e02c84f007402c80c021613f02a82a865811f03080a00be17413401980b601e1480080404060058806040016817800504700d402b804001e17d008830440005015d050c5f008816104643500fc10301e012204403b81d00ea04012d037411213c03782c01ee11a03982b821606601984043e00e405281800c213802f837813e0a402d84c80ae0d804f83043dc14906e81400b21400f404040aa0e207f84a00920dc16601101aa1700d601005b80d408e82f849011313d044c0f612d06082d806606603d84d43f40740ec01802b210419b0ad43680a810601f821213e0ec01981620f812101403a40600b281c853009815100f036606c02b811014a09007380a81b205004f80c01c202404384b41a218f05880a006601c0fe00681b6022048808002a0d007f81800ea04c044812801a07001984104f401e00883080d206801f80601fe05a160005007211402f804001e16202d811016e04e05781003f80ea21900a813a0460fe032804a02416403800660de09181e056001c04d806808212217000d002a0f0082834044812701681c801a01e148039804e06c10100600460c207a80503360be081804001e1320e501c84780b603b814021606c07b84000e60cc03883684a810106e811025e04c1ae01001ae07406782d00c21800e903a013e0b801f82600660e202c819807204c089812817a06006082a82261600ac827010e2d001f80a826a01e163040c04a02405580601820e817e00500ee01c03a804001e04416000a802a0400fe039004a024121038001a05c06a81803d001c01980680be1080f101c002a1870d6834010a0e9034814001a0e81f203f408a14312101081860c2024811043405a048810062813205881500da0b604480c80b204e13f01a806602c0ac81208a004617504803661100208b040420ae13901a819a13903880e003216104c80d00e20aa07f8250112092016862421603c05d828004e15c0df865004624317c01e025e03012100e85480b009a83d006a02815d04f80ee0ee03a80881220200a682100de24004f818006a12107081d01d21100ac858802212103084480be16305d81400b606610683401d610004a81800e212113901104700c009781000ae0c202486d02a60b809f814023e10802a82c806605217e04042a613f06680e8096173101010040014908983d81f20a007283a44a001e07c83c0066125101006006e1ac04c805018a0e60bb804001e1c7101061011e088014840450c11f0df81a868008016604804a000c05d802815a00806a833000a0c803984100ee11512401a82ee10e0b2830041810119305442a616113902e064c0ec0cd84842420b003083f00b20ea16003c40aa0aa0a6839014a0a40ac838006a0de04f82801120ea097836024e1a9125039032a1610c083405900de0c7849806a173161036025203c08482201220bc0b883406580be089820011203003d85d81620b6085855018602808084280e60be16000884f402010d04081d60b610d06640e216016a04845541080a680a802214304c826028e02402c825011a09202a84e41ee01c1f900681da14804c826002a1250a382505c8092098836801a05a12a0cf012a1790bb81500ee13f03a85cc2a604e19404400de18b0cd80781d60460b685680ee01803a848417a01403084000be01000780e00b613f06080d04580ec07c81f816a0ac01684640be0e206685b404e18d02481c80460b00c782b82b205a07884642861791a9015013a0a4024840420a04e07b84642261750978108162046075822810a0cc14e03e81020bc0d9864423a04c14300c825e0c019f00d016202c09784e42220b80168a140da01e03d82c804214f085806004607406b80500321d0139004001e0ae0d680a818205c048842804a024160032811a0ec04480f018201c0ac806825203002b887c02a12b0d980c006a02813d035001a1b506d80881aa020038860060802209180802820660c0826818a07803981800221cc13a01e03660ae00881d05f81430a981c86340d4067814017206c19103a015a06008181f80b207c12501100aa1e5160010013e0f607b81c80ae05015205c02d606c09081400660b616f82281b204403181284a80400a281100ba01e19301000ca0a401f80602ee01e01980500722850a9804001e04c09880504ce066148004001e0920d380a816a13c01f807804a02405885240720180df80a05e001417300682a6010007808002a0ae04883186800c403a811001a1fa044810008a1f400881085800bc03481a02fa1ce04687b80660780cd88940be07416400c80b610003883d021602c09781e0a8007c1e4019853003a07e826804206002481c806a125049838003206602081d01da08a151018011a05003185c03c615016603400ae18b00e81305440441f901403120400898bf41860c20e884c807e04c067803031200a019802016e0c600283c008a18201f87ec07a12019f017006602a13904e411a0e801280904f010809083884e814a089807009a01a04c830004a18400a84a8316042118833011e05c00686a807a09a0b184e45901040fd830024203207484b02d60fc0a680b02e61640b5828008a0b209387802fa0e401083b821607e0fd81f024207a00c84d03ba0d809f81a811a072030822029a0d015801b03360d80a382005c013d0a984800c60d006183081221d202e82208500b00c1882011206e06182002fa13909c82f814a0a402681305e004a04f82d80e616e0918448176140161016006a0e601e83e051805201c83501320981338310096094085824837e21902c832013209802a8678568094012824837e27207e86f406e1b506e82b011a0e8043830031215103b82c00ea11001482e012a11c03784d05a809a03b82900ea0c219105881260aa03784200c213902f849016e1e102d828073011e08e85d80c220302f84483660f602d81f032a07a08884e80921870c785001822020df82200f60ec04c85480920ca0c982006940bc0cd83700c60bc17003e08201bc02e83500e611a0ee861c1620e81e504e812219324f03201ce11c02686640ee10c07088f437e2e20af84401b617902c88042be11201e85cc18a20105682c011a1c903084000e211c04f86a440221005282901da18817e054413e10c1b1086415a1e904a868816e0ec03e85447e81510b6866415e2190bb83a067016213084e45e00e2067866440e0fa09185c019224f03284e40f60ec0d4866412222815a02f028215807586ac1121e40bc875838a1d205885d428219e203064c1aa17906785a815218709c865c1621921ab064c0e218707b867413a0ca22105741ee19d0df86f42421301b10548312191046847024e12805d8ae01621241d80c40152151178058423a1f4048888414213c0bc84e813a19f0448568222182089886c27e1701c907403f618508585681822170808730216152060871037e15103883b086c1da16089b41ea15d08b85d84921420a88a902a61dc03e84f033613a08c85603ae1f106a84a82321b512789546a016006d878424e1bd06b84a86a023503288847b819d08085846101d906586e81da19410c86d437a1480b5872437e1a205886345a8194084843017218d0cd86941b22031e107c02461a016f881c1a21e40bb85a846217508585c024e1700fa861c2161750bb85e43f61bd074859028614c14286405f8184082860816a15d09c874024a1641338c1833e16a0b088d415221707a871024a18d08085e019e1611d2058413a175064854426a2000e5873030e15209085901fa1f106e885021a217074858015a20c09785845821c1090875427a2030fa84f015a13a05488f41fa1d90cd8650650255050852012a1d804e866419a19108987481f21910c086f412a16108586d4242191089853025e1ac05d8bc018a1e508586c443e1a21c30a003021c9103867022a2420e8872824e2030d386f43361a518a080c2261ac0b987841b22531ca05c02161b108187041a225608c878465018707685907901ff07b870c6701fc0d6865048625308085d45be1e10a789282fa16a06c88f016a23e09886641d61ac06888841ba1870a186c438e19907485842ee24f1d5097423e20c18e06c426223f09c871024223c09588f425e18705a86641821d513086642821b108f88503661d005485841fa1db09a89e417624f1188a702e61c404e866422625b09486342be19907888fc2161b50d385843162f20d9865024a20009087c022e1ee0a687a03ea1d508085d41e21b109388845be1ab1c607242e61ab1d0079422a2720b689542ee1f00bc88d46c418d074876028219709c87902261930f186c447a1930b686b07481ff12787e420230938708d44b61751b108e03a229712a86d02821fc06c8b9028621b0a8880c6b01e106886641d222c09c878420618d0cc88802a621718d07c42862e50b08b2c1ee2b00a988302f21c9078866425e20c05a86141ca1751428a883722350c087642562020c0880025a1f11a5075433a1b10b1875421a1fc0b886c422621a0b8885c34221721707642a22531ed085c22a1d90df894c3122430fa870424a2f70d386d43ea1b10a086442e22e509f870c27220c09086944da2990a693f82fa3220a2870421a1ed0a287b42c61990cd89803ae1ed11e8b942ba1ff09e869427a1c309886342fa1a5098863423233e00c098028a1c30c386647482cc1990c5023e1910d3878423e3c81c105d433e1c109385d420223f0da87b46721c109586345be2f01518b803122170a8872435224f08f864420623f121870c27a1f10c1879425a36808086441ee1e507887842021c307886c449e2c20c686c474831b1ab87042861d907e88d422a1b10748ac04321ff09c87241d21ff1c608d41e22210ba86648141ff0b18a7431219111b8b9422a1991188abc2421ff19986c427a1b50ed86442421f9129878437e25d0a886643aa1c311b87846721a51a506642c22a909f89e424a1990c8872425a23f22707fc3ae27209c89745be21b0b0872461218d08c886c3361c91728c2438e2210d586c422a25d25a06c450a2cc10f870c2321e117e864472823f08088d43d21c90bc8974aa02740c986c42e63141c9066443220509e870431a1c91278a6447a2171ed061437a1b108687044ce21716f8c502f223f103876470420309287542ea1910a889fc4aa1e1118872436a21b0b687e47c01f914c8bdc6d03570ed888438a3090d48c682e62bb09c87b44aa1cd0b686c42a22a20de89d033a1c30c38ba829e21511889743f61ed1ed069431a29c15187c42861a50fc88845162e50908a444322cd118888433e1c30d5870c5162e5199863428623f0ee870425619921506c43ae2a909c878440e2030cb864430e1c10c989744e62031488c243ea1ff13088842ba1ff1c6066440e23f0cf87243862350de8abc6121ff22906443ba1911f0078437e1ff0eb87b44a61ed09e86943e22bb19986c42aa1ff0c288d45ee3621c910304862350d4878427a1f11e207b45ca48311887843b22911be08543162bb0c88b945ee20f020078430e29d12786c424a1c10ea888461238c0bc86c443e2bb0d486c42e61ed10f96684f22af0e1872436a1c91c106643ae61e11f89744da2af0c5866433e2af0b0866431a1ff11087b453a1ff16086c44aa1ed0a88a442f221b11f87044aa1a50b989745321c109e88d42ea2bb0c887243b62a90f2878432225d09c87843fe30f0c68a443b60110d88aec6722fc092870439222110987c42a21c11fd0724532332157870446a2210ba88fc30e3680cc897440e3140f28d883622bb10d87642722290e186c447a5500bc86c47882bb12e8f102e620f10b870447a25d0d587b427a23f1848c6832620f0b08ec86722cb15d8b3432e2eb10b8aa43261e10cb8c203aa38c0c98c1042e2c70a888845ee1e10bc869432220520f06943da2cb10d8e503aa1c90cc87043b222914888d42f22c709c885436a1c911e888430a20f1ae8ef030a1ff >>> (13*i)) &&& 8191

/-- Recover the index from the two totient values. -/
private abbrev row (n u : ℕ) : Prop :=
  let a := phi 13 u
  let b := phi 13 (n-u)
  let p := 2*(a/4+b/24)+1
  0 < u ∧ u < n ∧ 4 ∣ a ∧ 24 ∣ b ∧ selected p ∧
    (n ≠ 1619 → n ≠ 1702 → n ≠ 2078 → p = 257 ∨ p = 269)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem rows : ∀ i : Fin 3315,
    let n := 1503 + i.val
    n ≤ 4434 ∨ n%4 = 1 → row n (pick i.val) := by
  decide +kernel

theorem cover (n : ℕ) (lo : 1503 ≤ n) (hi : n ≤ 4817) (zone : n ≤ 4434 ∨ n%4 = 1) :
    ∃ p, selected p ∧ (n ≠ 1619 → n ≠ 1702 → n ≠ 2078 → p = 257 ∨ p = 269) ∧ Fits n p := by
  let i : Fin 3315 := ⟨n - 1503, by omega⟩
  have hi' : 1503 + i.val = n := by dsimp [i]; omega
  have hr : row n (pick i.val) := by
    have ht := rows i
    change (1503 + i.val ≤ 4434 ∨ (1503 + i.val)%4 = 1 → row (1503 + i.val) (pick i.val)) at ht
    rw [hi'] at ht
    exact ht zone
  let u := pick i.val
  let v := n - u
  let p := 2 * (phi 13 u / 4 + phi 13 v / 24) + 1
  obtain ⟨hu, hlu, ha, hb, hp, h2⟩ := hr
  obtain ⟨hprime, hpart⟩ := selected_prime hp
  refine ⟨p, hp, h2, hprime, hpart, u, v, hu, Nat.sub_pos_of_lt hlu,
    Nat.add_sub_of_le hlu.le, ?_⟩
  rw [← phi_eq 13 u (by unfold u; omega), ← phi_eq 13 v (by unfold v; omega)]
  refine ⟨ha, hb, ?_⟩
  change 4 ∣ phi 13 u at ha
  change 24 ∣ phi 13 v at hb
  unfold p
  omega

/-- A necessary restriction on the prime at seven test inputs. -/
private abbrev restricts (n p : ℕ) : Prop :=
  (n = 2657 → p = 269) ∧
  (n = 2903 → p = 257) ∧
  (n = 1619 → p = 53 ∨ p = 71) ∧
  (n = 1702 → p = 53 ∨ p = 83 ∨ p = 107) ∧
  (n = 2078 → p = 71 ∨ p = 83 ∨ p = 107) ∧ n ≠ 4435 ∧ n ≠ 4821

private abbrev test (n u : ℕ) : Prop :=
  let a := phi 13 u
  let b := phi 13 (n-u)
  let p := 2*(a/4+b/24)+1
  0 < u → 4 ∣ a → 24 ∣ b → p ≤ 269 → allowed p → restricts n p

private instance (n p : ℕ) : Decidable (restricts n p) := by
  unfold restricts
  infer_instance

private instance (n u : ℕ) : Decidable (test n u) := by
  dsimp only [test]
  infer_instance

private def samples : List ℕ := [1619,1702,2078,2657,2903,4435,4821]

private def sweep (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (test n k) && sweep n k

private theorem sweep_sound {n k : ℕ} (h : sweep n k = true) :
    ∀ u < k, test n u := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    rw [sweep, Bool.and_eq_true, decide_eq_true_eq] at h
    intro u hu
    by_cases he : u = k
    · exact he.symm ▸ h.1
    · exact ih h.2 u (by omega)

-- Separate certificates keep the kernel's reduction cache bounded.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem c1619 : sweep 1619 1619 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem c1702 : sweep 1702 1702 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem c2078 : sweep 2078 2078 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem c2657 : sweep 2657 2657 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem c2903 : sweep 2903 2903 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem c4435 : sweep 4435 4435 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem c4821 : sweep 4821 4821 = true := by decide +kernel

private theorem checks (n : ℕ) (hn : n ∈ samples) :
    n < 8192 ∧ ∀ u : Fin n, test n u.val := by
  suffices h : n < 8192 ∧ sweep n n = true from
    ⟨h.1, fun u => sweep_sound h.2 u.val u.isLt⟩
  simp only [samples, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, c1619⟩
  · exact ⟨by decide, c1702⟩
  · exact ⟨by decide, c2078⟩
  · exact ⟨by decide, c2657⟩
  · exact ⟨by decide, c2903⟩
  · exact ⟨by decide, c4435⟩
  · exact ⟨by decide, c4821⟩

private lemma necessary {n p : ℕ} (hn : n ∈ samples) (hp : p ≤ 269) (hf : Fits n p) :
    restricts n p := by
  obtain ⟨hpr, hpart, u, v, hu, hv, he, ha, hd, eq⟩ := hf
  obtain ⟨hlim, hall⟩ := checks n hn
  have hw : test n u := hall ⟨u, by omega⟩
  dsimp only [test] at hw
  rw [show n - u = v by omega, phi_eq 13 u (by omega), phi_eq 13 v (by omega)] at hw
  have ep : 2 * (u.totient/4 + v.totient/24) + 1 = p := by omega
  rw [ep] at hw
  exact hw hu ha hd hp (allowed_of_prime hpr hpart hp)

/-- In the requested progression the smallest uniform prime bound is 269.
The two obstructions just beyond the respective ranges are exact. -/
theorem sharp :
    (∀ n : ℕ, 1503 ≤ n → n ≤ 4434 → ∃ p ≤ 269, Fits n p) ∧
    (∀ n : ℕ, 1503 ≤ n → n ≤ 4817 → n%4 = 1 → Fits n 257 ∨ Fits n 269) ∧
    (∀ p ≤ 268, ¬ Fits 2657 p) ∧ (∀ p ≤ 269, ¬ Fits 4435 p) ∧ (∀ p ≤ 269, ¬ Fits 4821 p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n lo hi
    obtain ⟨p, hp, _, hr⟩ := cover n lo (by omega) (Or.inl hi)
    exact ⟨p, by unfold selected at hp; omega, hr⟩
  · intro n lo hi hn
    obtain ⟨p, _, h, hr⟩ := cover n lo hi (Or.inr hn)
    rcases h (by omega) (by omega) (by omega) with rfl | rfl
    · exact Or.inl hr
    · exact Or.inr hr
  · intro p hp hf
    have he := (necessary (by decide) (by omega) hf).1 rfl
    omega
  · intro p hp hf
    exact (necessary (by decide) hp hf).2.2.2.2.2.1 rfl
  · intro p hp hf
    exact (necessary (by decide) hp hf).2.2.2.2.2.2 rfl

/-- Among prime sets bounded by 269, the four indices in the cover
are optimal in number. Two are forced individually. The three remaining
test inputs have no common choice and all exclude the forced indices. -/
theorem four_needed (S : Finset ℕ) (bound : ∀ p ∈ S, p ≤ 269)
    (h : ∀ n : ℕ, 1503 ≤ n → n ≤ 4434 → ∃ p ∈ S, Fits n p) : 4 ≤ S.card := by
  have get (n : ℕ) (hn : n ∈ samples) (lo : 1503 ≤ n) (hi : n ≤ 4434) :
      ∃ p ∈ S, restricts n p := by
    obtain ⟨p, hp, hf⟩ := h n lo hi
    exact ⟨p, hp, necessary hn (bound p hp) hf⟩
  obtain ⟨p, hp, ep⟩ := get 2657 (by decide) (by decide) (by decide)
  obtain ⟨q, hq, eq⟩ := get 2903 (by decide) (by decide) (by decide)
  obtain ⟨a, ha, ea⟩ := get 1619 (by decide) (by decide) (by decide)
  obtain ⟨b, hb, eb⟩ := get 1702 (by decide) (by decide) (by decide)
  obtain ⟨c, hc, ec⟩ := get 2078 (by decide) (by decide) (by decide)
  have h269 : 269 ∈ S := ep.1 rfl ▸ hp
  have h257 : 257 ∈ S := eq.2.1 rfl ▸ hq
  have aa := ea.2.2.1 rfl
  have bb := eb.2.2.2.1 rfl
  have cc := ec.2.2.2.2.1 rfl
  obtain ⟨d, hd, had, hd'⟩ : ∃ d ∈ S, a ≠ d ∧ d ≤ 107 := by
    by_cases e : a = 53
    · exact ⟨c, hc, by omega, by omega⟩
    · exact ⟨b, hb, by omega, by omega⟩
  have sub : ({a, d, 257, 269} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> subst z <;> assumption
  have hc4 : ({a, d, 257, 269} : Finset ℕ).card = 4 := by
    simp [had, show a ≠ 257 by omega, show a ≠ 269 by omega,
      show d ≠ 257 by omega, show d ≠ 269 by omega]
  exact hc4.ge.trans (Finset.card_le_card sub)



private lemma split_even {v : ℕ} (h : 0 < v) (hv : v%2 = 0) :
    ∃ e y : ℕ, y%2 = 1 ∧ v = 2^(e+1)*y := by
  obtain ⟨k, y, ho, hk⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  rw [Nat.odd_iff] at ho
  cases k with
  | zero => simp only [pow_zero, one_mul] at hk; omega
  | succ e => exact ⟨e, y, ho, hk⟩

/-- Reduce either orientation of an odd sum to the odd arguments of the totients. -/
theorem odd_witness {n p : ℕ} (hn : n%2 = 1) (hp : Fits n p) :
    ∃ x y e p : ℕ, x%2 = 1 ∧ y%2 = 1 ∧ x + 2^(e+1)*y = n ∧
      p.Prime ∧ (r p).Prime ∧
      ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧ 12*p = 6*x.totient + 2^e*y.totient + 12) ∨
       (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧ 12*p = 6*(2^e*y.totient) + x.totient + 12)) := by
  obtain ⟨hpr, hr, u, v, hu, hv, hs, h4, h24, he⟩ := hp
  by_cases h : u%2 = 1
  · obtain ⟨e, y, hy, rfl⟩ := split_even hv (by omega)
    rw [OMA.R_oeis_a236417_R1_H3_R1.doubled e y hy] at h24 he
    exact ⟨u, y, e, p, h, hy, hs, hpr, hr, Or.inl ⟨h4, h24, he⟩⟩
  · have vo : v%2 = 1 := by omega
    obtain ⟨e, y, hy, rfl⟩ := split_even hu (by omega)
    rw [OMA.R_oeis_a236417_R1_H3_R1.doubled e y hy] at h4 he
    exact ⟨v, y, e, p, vo, hy, (Nat.add_comm _ _).trans hs, hpr, hr, Or.inr ⟨h24, h4, he⟩⟩

end TotientWindows

theorem OMA.solution : OMA.R_oeis_a236417_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hm
  have ho : n%2 = 1 := by omega
  rcases TotientWindows.sharp.2.1 n (by omega) (by omega) hm with h | h
  · exact TotientWindows.odd_witness ho h
  · exact TotientWindows.odd_witness ho h

