import OMAReductions.R_oeis_a187822_R1
import Mathlib

-- Credit: @Qwert-ly

namespace PrefixCheck
open OMA.S_oeis_a187822 OMA.R_oeis_a187822_R1

/- Merge two increasing lists, retaining a common element once. Adjoining a
prime p replaces the divisor set D by the union of D and pD. This works
even for repeated primes, which occur in the witnesses. -/
def mix (xs : List ℕ) : List ℕ → List ℕ :=
  List.rec id (fun x xt f ys =>
    List.rec (x :: xt) (fun y yt more =>
      if x < y then x :: f (y :: yt)
      else if y < x then y :: more
      else x :: f yt) ys) xs

def step (p : ℕ) (ds : List ℕ) := mix ds (ds.map (p * ·))

-- A necessary primality test for excluding small squarefree inputs.
def small (n : ℕ) : Bool :=
  if n ≤ 7 then n == 2 || n == 3 || n == 5 || n == 7 else n.gcd 5040 == 1

def tally (test : ℕ → Bool) (ds : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun d _ f s =>
    let t := s + d
    (test t).toNat + f t) ds

-- Running maximum of the witness values starting at count 15.
def bound (n : ℕ) : ℕ :=
  if n < 15 then 0 else if n < 17 then 43560 else if n < 19 then 57600 else
  if n < 21 then 81900 else if n < 23 then 112896 else if n < 24 then 177840 else
  if n < 25 then 198000 else if n < 28 then 411840 else if n < 29 then 637560 else
  if n < 31 then 752400 else if n < 34 then 907200 else if n < 35 then 1306800 else
  if n < 37 then 1984500 else if n < 38 then 2948400 else if n < 41 then 3483480 else
  if n < 45 then 6770400 else 7068600

def check (m : ℕ) (ds : List ℕ) : Bool :=
  decide (bound (tally small ds 0) < m)

def scan (f : ℕ → Bool) (a n : ℕ) : Bool :=
  Nat.rec true (fun i b => f (a + i) && b) n

-- In each factorial test the cutoff lies between the square root and n.
def isP (n : ℕ) : Bool :=
  if n ≤ 49 then small n
  else if n ≤ 2401 then n.gcd (Nat.factorial 49) == 1
  else if n ≤ 1000000 then n.gcd (Nat.factorial 1000) == 1
  else if n ≤ 36000000 then n.gcd (Nat.factorial 6000) == 1
  else decide n.Prime

def divs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => step p (divs ps)

def witness (ps : List ℕ) (c : ℕ) : Bool :=
  ps.all isP && (tally isP (divs ps) 0 == c)

def cap (r : ℕ) := if r = 1 then 190 else if r = 2 then 64 else 33

-- Split the search by the product before the last prime is adjoined.
def key (m : ℕ) : List ℕ → ℕ
  | [] => m
  | [_] => m
  | p :: q :: ps => key (m*p) (q :: ps)

/- The scan tries the next prime p in increasing factorizations. With r+1
factors left their product is at least p^(r+1). The first test verifies
that the scan ceiling is sufficient at every node. -/
def walk (B lo hi : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, m, ds => check m ds
  | r+1, a, m, ds =>
    let z := if r = 0 then B / m else cap r
    decide (B < m * (z+1)^(r+1)) &&
    scan (fun p => if m * p^(r+1) ≤ B ∧
        (r ≠ 1 ∨ lo ≤ m*p ∧ m*p ≤ hi) ∧ isP p then
      walk B lo hi r (p+1) (m*p) (step p ds) else true) a (z+1-a)

lemma mix_nil (xs : List ℕ) : mix xs [] = xs := by cases xs <;> rfl

lemma mix_cons (x y : ℕ) (xs ys : List ℕ) :
    mix (x :: xs) (y :: ys) =
      if x < y then x :: mix xs (y :: ys)
      else if y < x then y :: mix (x :: xs) ys
      else x :: mix xs ys := by rfl

lemma mem_mix (d : ℕ) (xs ys : List ℕ) :
    d ∈ mix xs ys ↔ d ∈ xs ∨ d ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [show mix [] ys = ys from rfl]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mix_nil]
    | cons y ys jh =>
      rw [mix_cons]
      split
      · simp only [List.mem_cons, ih]
        tauto
      · split
        · simp only [List.mem_cons, jh]
          tauto
        · have : x = y := by omega
          subst y
          simp only [List.mem_cons, ih]
          tauto

abbrev Inc (xs : List ℕ) := xs.Pairwise (· < ·)

lemma inc_mix {xs ys : List ℕ} (hx : Inc xs) (hy : Inc ys) : Inc (mix xs ys) := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨hx₁, hx₂⟩ := List.pairwise_cons.mp hx
    induction ys with
    | nil => rwa [mix_nil]
    | cons y ys jh =>
      obtain ⟨hy₁, hy₂⟩ := List.pairwise_cons.mp hy
      rw [mix_cons]
      split
      · rename_i h
        refine List.pairwise_cons.mpr ⟨fun d hd => ?_, ih hx₂ hy⟩
        rcases (mem_mix ..).mp hd with hd | hd
        · exact hx₁ d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h
        exact h.trans (hy₁ d hd)
      · split
        · rename_i h
          refine List.pairwise_cons.mpr ⟨fun d hd => ?_, jh hy₂⟩
          rcases (mem_mix ..).mp hd with hd | hd
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact h
            exact h.trans (hx₁ d hd)
          exact hy₁ d hd
        · have : x = y := by omega
          subst y
          refine List.pairwise_cons.mpr ⟨fun d hd => ?_, ih hx₂ hy₂⟩
          exact ((mem_mix ..).mp hd).elim (hx₁ d) (hy₁ d)

structure Correct (m : ℕ) (ds : List ℕ) : Prop where
  pos : 0 < m
  inc : Inc ds
  mem : ∀ d, d ∈ ds ↔ d ∣ m

lemma Correct.step {m p : ℕ} {ds : List ℕ} (h : Correct m ds) (hp : p.Prime) :
    Correct (m*p) (PrefixCheck.step p ds) := by
  refine ⟨Nat.mul_pos h.pos hp.pos, inc_mix h.inc ?_, ?_⟩
  · rw [Inc, List.pairwise_map]
    exact h.inc.imp (fun {_ _} hlt => Nat.mul_lt_mul_of_pos_left hlt hp.pos)
  · intro d
    rw [PrefixCheck.step, mem_mix, List.mem_map, h.mem]
    constructor
    · rintro (hd | ⟨e, he, rfl⟩)
      · exact dvd_mul_of_dvd_left hd p
      rw [mul_comm m]
      exact mul_dvd_mul_left p ((h.mem e).mp he)
    · intro hd
      obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
      rcases (Nat.dvd_prime hp).mp hb with rfl | rfl
      · left
        simpa using ha
      · exact Or.inr ⟨a,(h.mem a).mpr ha, mul_comm ..⟩

lemma correct_one : Correct 1 [1] := by
  exact ⟨by decide, by simp [Inc], by simp⟩

lemma correct_divs (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) :
    Correct ps.prod (divs ps) := by
  induction ps with
  | nil => exact correct_one
  | cons p ps ih =>
    rw [List.prod_cons, mul_comm]
    exact (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))).step (h p (by simp))

lemma Correct.fin {m : ℕ} {ds : List ℕ} (h : Correct m ds) :
    ds.toFinset = m.divisors := by
  ext d
  simp [h.mem, Nat.mem_divisors, h.pos.ne']

lemma sieve {n b : ℕ} (hb : 1 ≤ b) (hn : b < n) (hu : n ≤ b*b) :
    (n.gcd b.factorial == 1) = true ↔ n.Prime := by
  rw [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    by_contra hn'
    have hs := Nat.minFac_sq_le_self (by omega) hn'
    have hl : n.minFac ≤ b := by nlinarith
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_factorial.mpr hl)
    rw [hc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => hn.not_ge (hp.dvd_factorial.mp h))

lemma small_low {n : ℕ} (h : n ≤ 7) : small n = true ↔ n.Prime := by
  interval_cases n <;> decide

lemma small_ok {n : ℕ} (hp : n.Prime) : small n = true := by
  by_cases h : n ≤ 7
  · exact (small_low h).mpr hp
  rw [small, if_neg h, beq_iff_eq]
  exact (hp.coprime_iff_not_dvd.mpr
    (show ¬ n ∣ Nat.factorial 7 from fun hd => h (hp.dvd_factorial.mp hd))).gcd_eq_one

lemma isP_ok (n : ℕ) : isP n = true ↔ n.Prime := by
  unfold isP
  split
  · by_cases h : n ≤ 7
    · exact small_low h
    rw [small, if_neg h]
    exact sieve (b := 7) (by decide) (by omega) (by omega)
  split
  · exact sieve (by decide) (by omega) (by omega)
  split
  · exact sieve (by decide) (by omega) (by omega)
  split
  · exact sieve (by decide) (by omega) (by omega)
  exact decide_eq_true_iff

open Finset

lemma tally_eq (test : ℕ → Bool) {ds : List ℕ} (h : Inc ds) (s : ℕ) :
    tally test ds s =
      ∑ d ∈ ds.toFinset, (test (s + ∑ e ∈ ds.toFinset.filter (· ≤ d), e)).toNat := by
  induction ds generalizing s with
  | nil => simp [tally]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    have hn : x ∉ xs.toFinset := by
      rw [List.mem_toFinset]
      exact fun hh => lt_irrefl _ (hx _ hh)
    have he : xs.toFinset.filter (· ≤ x) = ∅ := by
      ext y
      simp only [mem_filter, List.mem_toFinset, notMem_empty, iff_false]
      exact fun hh => (hx _ hh.1).not_ge hh.2
    change (test (s+x)).toNat + tally test xs (s+x) = _
    rw [ih ht, List.toFinset_cons, sum_insert hn, filter_insert, if_pos le_rfl, he,
      insert_empty_eq, sum_singleton]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    have hxd := hx _ (List.mem_toFinset.mp hd)
    rw [filter_insert, if_pos hxd.le, sum_insert (fun hm => hn (mem_filter.mp hm).1),
      add_assoc]

lemma exact_count {m : ℕ} {ds : List ℕ} (h : Correct m ds) :
    primeCount m = tally isP ds 0 := by
  rw [primeCount, card_filter, tally_eq isP h.inc, h.fin]
  refine sum_congr rfl fun d _ => ?_
  rw [zero_add]
  split
  · rename_i hp
    rw [(isP_ok _).mpr hp]
    rfl
  · rename_i hp
    rw [Bool.eq_false_iff.mpr (mt (isP_ok _).mp hp)]
    rfl

lemma upper_count {m : ℕ} {ds : List ℕ} (h : Correct m ds) :
    primeCount m ≤ tally small ds 0 := by
  rw [primeCount, card_filter, tally_eq small h.inc, h.fin]
  refine sum_le_sum fun d _ => ?_
  rw [zero_add]
  split
  · rename_i hp
    rw [small_ok hp]
    exact le_rfl
  exact Nat.zero_le _

lemma of_witness {ps : List ℕ} {c : ℕ} (h : witness ps c = true) :
    0 < ps.prod ∧ primeCount ps.prod = c := by
  simp only [witness, Bool.and_eq_true, List.all_eq_true, isP_ok, beq_iff_eq] at h
  have hc := correct_divs ps h.1
  exact ⟨hc.pos, (exact_count hc).trans h.2⟩

lemma bound_top (i : ℕ) (h : 45 ≤ i) : bound i = 7068600 := by
  simp only [bound,
    if_neg (show ¬ i < 15 by omega),
    if_neg (show ¬ i < 17 by omega),
    if_neg (show ¬ i < 19 by omega),
    if_neg (show ¬ i < 21 by omega),
    if_neg (show ¬ i < 23 by omega),
    if_neg (show ¬ i < 24 by omega),
    if_neg (show ¬ i < 25 by omega),
    if_neg (show ¬ i < 28 by omega),
    if_neg (show ¬ i < 29 by omega),
    if_neg (show ¬ i < 31 by omega),
    if_neg (show ¬ i < 34 by omega),
    if_neg (show ¬ i < 35 by omega),
    if_neg (show ¬ i < 37 by omega),
    if_neg (show ¬ i < 38 by omega),
    if_neg (show ¬ i < 41 by omega),
    if_neg (show ¬ i < 45 by omega)]

lemma mono_bound : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i ≤ 44
  · interval_cases i <;> decide +kernel
  rw [bound_top i (by omega), bound_top (i+1) (by omega)]

lemma scan_at {f : ℕ → Bool} {a n p : ℕ} (h : scan f a n = true)
    (ha : a ≤ p) (hp : p < a+n) : f p = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f (a+n) && scan f a n) = true at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (show p ≤ a+n by omega) with he | hl
    · exact he.symm ▸ h.1
    exact ih h.2 hl

lemma power_le (p : ℕ) {ps : List ℕ} (h : ∀ q ∈ ps, p ≤ q) :
    p ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h q (by simp)) (ih (fun t ht => h t (by simp [ht])))

lemma walk_ok {B lo hi : ℕ} {ps : List ℕ} {a m : ℕ} {ds : List ℕ}
    (hw : walk B lo hi ps.length a m ds = true)
    (hd : Correct m ds) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hs : Inc ps) (ha : ∀ p ∈ ps, a ≤ p)
    (hk : 0 < ps.length → lo ≤ key m ps ∧ key m ps ≤ hi) (hb : m * ps.prod ≤ B) :
    bound (primeCount (m * ps.prod)) < m * ps.prod := by
  induction ps generalizing m a ds with
  | nil =>
    simp only [List.prod_nil, mul_one]
    exact lt_of_le_of_lt (mono_bound (upper_count hd)) (of_decide_eq_true hw)
  | cons p ps ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hs
    have hpow : m * p^(ps.length+1) ≤ B := by
      apply le_trans _ hb
      apply Nat.mul_le_mul_left
      rw [pow_succ', List.prod_cons]
      exact Nat.mul_le_mul_left p (power_le p (fun q hq => (hl q hq).le))
    simp only [List.length_cons, walk, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hpp := hp p (by simp)
    have hz := hw.1
    have aux := scan_at hw.2 (ha p (by simp)) (by
      by_contra! h
      have hle : (if ps.length = 0 then B / m else cap ps.length) + 1 ≤ p := by omega
      exact (not_le_of_gt hz) ((Nat.mul_le_mul_left m
        (Nat.pow_le_pow_left hle (ps.length+1))).trans hpow))
    have hkey : ps.length ≠ 1 ∨ lo ≤ m*p ∧ m*p ≤ hi := by
      cases ps with
      | nil => simp
      | cons q qs =>
        cases qs with
        | nil => exact Or.inr (hk (by simp))
        | cons => simp
    rw [if_pos ⟨hpow,hkey,(isP_ok p).mpr hpp⟩] at aux
    rw [List.prod_cons, ← mul_assoc] at hb ⊢
    have next : 0 < ps.length → lo ≤ key (m*p) ps ∧ key (m*p) ps ≤ hi := by
      cases ps with
      | nil => simp
      | cons => exact fun _ => hk (by simp)
    exact ih aux (hd.step hpp) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      ht hl next hb

lemma key_le (m : ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
    key m ps ≤ m * ps.prod := by
  induction ps generalizing m with
  | nil => simp [key]
  | cons p ps ih =>
    have h := ih (m*p) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, ← mul_assoc]
    cases ps with
    | nil =>
      rw [key, List.prod_nil, mul_one]
      exact Nat.le_mul_of_pos_right m (hp p (by simp)).pos
    | cons => exact h

def Cover (B r lo hi : ℕ) : Prop :=
  ∀ t : ℕ, lo ≤ t → t ≤ hi →
    ∃ i j, i ≤ t ∧ t ≤ j ∧ walk B i j r 3 2 [1,2] = true

lemma piece {B r i j : ℕ} (h : walk B i j r 3 2 [1,2] = true) : Cover B r i j :=
  fun _ ha hb => ⟨_,_,ha,hb,h⟩

lemma join {B r i j k : ℕ} (l : Cover B r i j) (u : Cover B r j k) :
    Cover B r i k := by
  intro t ha hb
  rcases le_total t j with h | h
  · exact l t ha h
  · exact u t h hb

lemma below {B r k : ℕ} (hc : Cover B r 0 B) (hk : k ≤ B)
    (hs : Squarefree k) (he : Even k) (hr : k.primeFactors.card = r+1) :
    bound (primeCount k) < k := by
  let ps := k.primeFactors.sort (· ≤ ·)
  have hmem : ∀ p : ℕ, p ∈ ps ↔ p ∈ k.primeFactors := fun _ => Finset.mem_sort _
  have hp : ∀ p ∈ ps, Nat.Prime p := fun p h => (Nat.mem_primeFactors.mp ((hmem p).mp h)).1
  have ht : 2 ∈ ps := (hmem 2).mpr (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, even_iff_two_dvd.mp he, hs.ne_zero⟩)
  have hi : Inc ps := (Finset.sortedLT_sort _).pairwise
  have hlen : ps.length = r+1 := (Finset.length_sort _).trans hr
  have hprod : ps.prod = k := by
    have h := List.prod_toFinset (fun x : ℕ => x) hi.nodup
    rw [show ps.toFinset = k.primeFactors from Finset.sort_toFinset _ _,
      Nat.prod_primeFactors_of_squarefree hs] at h
    change k = (List.map id ps).prod at h
    simpa using h.symm
  cases hq : ps with
  | nil => simp [hq] at ht
  | cons p qs =>
    rw [hq] at ht hi hp hlen hprod
    obtain ⟨hl, hqs⟩ := List.pairwise_cons.mp hi
    have h2 := (hp p (by simp)).two_le
    have heq : p = 2 := by
      rcases List.mem_cons.mp ht with h | h
      · exact h.symm
      have := hl 2 h
      omega
    subst p
    rw [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.prod_cons] at hprod
    rw [← hprod] at hk ⊢
    have hpr : ∀ q ∈ qs, Nat.Prime q := fun q h => hp q (List.mem_cons_of_mem _ h)
    obtain ⟨i,j,ha,hb,hw⟩ := hc _ (Nat.zero_le _) ((key_le 2 qs hpr).trans hk)
    rw [← hlen] at hw
    have hd : Correct 2 [1,2] := correct_one.step Nat.prime_two
    exact walk_ok hw hd hpr hqs hl (fun _ => ⟨ha,hb⟩) hk

def sample : ℕ → List ℕ
  | 15 => [11, 11, 5, 3, 3, 2, 2, 2]
  | 16 => [11, 5, 5, 3, 3, 2, 2, 2, 2]
  | 17 => [5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]
  | 18 => [7, 5, 5, 3, 3, 3, 3, 2, 2]
  | 19 => [13, 7, 5, 5, 3, 3, 2, 2]
  | 20 => [7, 5, 5, 3, 3, 2, 2, 2, 2]
  | 21 => [7, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]
  | 22 => [13, 11, 7, 5, 5, 2, 2]
  | 23 => [19, 13, 5, 3, 3, 2, 2, 2, 2]
  | 24 => [11, 5, 5, 5, 3, 3, 2, 2, 2, 2]
  | 25 => [13, 11, 5, 3, 3, 2, 2, 2, 2, 2, 2]
  | 26 => [17, 13, 7, 3, 3, 2, 2, 2, 2]
  | 27 => [7, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2]
  | 28 => [23, 11, 7, 5, 3, 3, 2, 2, 2]
  | 29 => [19, 11, 5, 5, 3, 3, 2, 2, 2, 2]
  | 30 => [17, 13, 7, 5, 3, 3, 2, 2, 2]
  | 31 => [7, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]
  | 32 => [13, 7, 5, 5, 5, 3, 3, 2, 2]
  | 33 => [17, 11, 7, 3, 3, 3, 2, 2, 2, 2]
  | 34 => [11, 11, 5, 5, 3, 3, 3, 2, 2, 2, 2]
  | 35 => [7, 7, 5, 5, 5, 3, 3, 3, 3, 2, 2]
  | 36 => [17, 11, 7, 5, 3, 3, 2, 2, 2, 2, 2]
  | 37 => [13, 7, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2]
  | 38 => [29, 13, 11, 7, 5, 3, 2, 2, 2]
  | 39 => [23, 11, 7, 5, 3, 3, 2, 2, 2, 2, 2]
  | 40 => [13, 7, 7, 5, 5, 3, 3, 2, 2, 2, 2]
  | 41 => [31, 13, 7, 5, 5, 3, 2, 2, 2, 2, 2]
  | 42 => [11, 7, 7, 5, 5, 3, 3, 2, 2, 2, 2]
  | 43 => [19, 11, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2]
  | 44 => [13, 7, 5, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2]
  | 45 => [17, 11, 7, 5, 5, 3, 3, 3, 2, 2, 2]
  | _ => []

lemma available (n : ℕ) (hl : 15 ≤ n) (hu : n ≤ 45) :
    ∃ w : ℕ, 0 < w ∧ w ≤ bound n ∧ primeCount w = n := by
  have hw : witness (sample n) n = true ∧ (sample n).prod ≤ bound n := by
    interval_cases n <;> decide +kernel
  obtain ⟨hp, he⟩ := of_witness hw.1
  exact ⟨_,hp,hw.2,he⟩

-- Separate kernel checks keep the working set small.
lemma five : Cover 112896 4 0 112896 := piece (by decide +kernel)

lemma block1 : Cover 7068600 5 0 2729 := piece (by decide +kernel)
lemma block2 : Cover 7068600 5 2729 3989 := piece (by decide +kernel)
lemma block3 : Cover 7068600 5 3989 4829 := piece (by decide +kernel)
lemma block4 : Cover 7068600 5 4829 6089 := piece (by decide +kernel)
lemma block5 : Cover 7068600 5 6089 6629 := piece (by decide +kernel)
lemma block6 : Cover 7068600 5 6629 7853 := piece (by decide +kernel)
lemma block7 : Cover 7068600 5 7853 9281 := piece (by decide +kernel)
lemma block8 : Cover 7068600 5 9281 10229 := piece (by decide +kernel)
lemma block9 : Cover 7068600 5 10229 12089 := piece (by decide +kernel)
lemma block10 : Cover 7068600 5 12089 13397 := piece (by decide +kernel)
lemma block11 : Cover 7068600 5 13397 14629 := piece (by decide +kernel)
lemma block12 : Cover 7068600 5 14629 16301 := piece (by decide +kernel)
lemma block13 : Cover 7068600 5 16301 17669 := piece (by decide +kernel)
lemma block14 : Cover 7068600 5 17669 20129 := piece (by decide +kernel)
lemma block15 : Cover 7068600 5 20129 21929 := piece (by decide +kernel)
lemma block16 : Cover 7068600 5 21929 23789 := piece (by decide +kernel)
lemma block17 : Cover 7068600 5 23789 26389 := piece (by decide +kernel)
lemma block18 : Cover 7068600 5 26389 28489 := piece (by decide +kernel)
lemma block19 : Cover 7068600 5 28489 31745 := piece (by decide +kernel)
lemma block20 : Cover 7068600 5 31745 34409 := piece (by decide +kernel)
lemma block21 : Cover 7068600 5 34409 37757 := piece (by decide +kernel)
lemma block22 : Cover 7068600 5 37757 41537 := piece (by decide +kernel)
lemma block23 : Cover 7068600 5 41537 46229 := piece (by decide +kernel)
lemma block24 : Cover 7068600 5 46229 52169 := piece (by decide +kernel)
lemma block25 : Cover 7068600 5 52169 58829 := piece (by decide +kernel)
lemma block26 : Cover 7068600 5 58829 68033 := piece (by decide +kernel)
lemma block27 : Cover 7068600 5 68033 81905 := piece (by decide +kernel)
lemma block28 : Cover 7068600 5 81905 113389 := piece (by decide +kernel)
lemma block29 : Cover 7068600 5 113389 7068600 := piece (by decide +kernel)

lemma six : Cover 7068600 5 0 7068600 :=
  (join (join (join (join (join block1 block2) (join block3 block4))
    (join (join block5 block6) (join block7 block8)))
    (join (join (join block9 block10) (join block11 block12))
    (join (join block13 block14) block15)))
    (join (join (join (join block16 block17) (join block18 block19))
    (join (join block20 block21) block22))
    (join (join (join block23 block24) (join block25 block26))
    (join (join block27 block28) block29))))

end PrefixCheck

open PrefixCheck OMA.S_oeis_a187822 OMA.R_oeis_a187822_R1

theorem OMA.solution : OMA.R_oeis_a187822_R1.H2 := by
  intro k hs he h5 h6 h15
  have h := even_squarefree_count_bound_sharp hs he (by omega)
  have aux : primeCount k ≤ 45 ∧ bound (primeCount k) < k := by
    rcases (show k.primeFactors.card = 5 ∨ k.primeFactors.card = 6 by omega) with hr | hr
    · rw [hr] at h
      have hc : primeCount k ≤ 21 := by omega
      refine ⟨by omega, ?_⟩
      by_cases hb : k ≤ 112896
      · exact below five hb hs he hr
      exact lt_of_le_of_lt (mono_bound hc) (show bound 21 < k from Nat.lt_of_not_ge hb)
    · rw [hr] at h
      have hc : primeCount k ≤ 45 := by omega
      refine ⟨hc, ?_⟩
      by_cases hb : k ≤ 7068600
      · exact below six hb hs he hr
      exact lt_of_le_of_lt (mono_bound hc) (show bound 45 < k from Nat.lt_of_not_ge hb)
  obtain ⟨w, hw, hl, hc⟩ := available _ h15 aux.1
  exact ⟨w, hw, hl.trans_lt aux.2, hc⟩
