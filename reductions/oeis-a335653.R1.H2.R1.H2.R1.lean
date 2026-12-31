import OMAReductions.R_oeis_a335653_R1_H2_R1
import Mathlib

-- Reduction oeis-a335653.R1.H2.R1.H2.R1 of step oeis-a335653.R1.H2.R1.H2
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A335653

namespace OMA.R_oeis_a335653_R1_H2_R1_H2_R1

/- The geometric masks follow the same argument as the ones in
https://github.com/lefttosolve2/open-math-agents/pull/404290 by Cube-Oakley. -/
lemma stripe_bit {U d i : ℕ} (hd : 0 < d) (hi : i < U) :
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    (stripe d).testBit i = true ↔ d ∣ i := by
  intro stripe
  let g := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => 2^d * t + 1) k
  have gs (k : ℕ) : g (k+1) = 2^d * g k + 1 := rfl
  have gb (k j : ℕ) : (g k).testBit j = true ↔ ∃ t < k, j = d * t := by
    induction k generalizing j with
    | zero => change (0 : ℕ).testBit j = true ↔ _; simp
    | succ k ih =>
      have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
      rw [gs, Nat.testBit_two_pow_mul_add _ h]
      split
      next hj =>
        rw [show (1:ℕ) = 2^0 by decide, Nat.testBit_two_pow, decide_eq_true_eq]
        constructor
        · rintro rfl
          exact ⟨0, by omega, by simp⟩
        · rintro ⟨_|t, _, ht⟩
          · simpa using ht.symm
          · rw [Nat.mul_succ] at ht
            omega
      next hj =>
        rw [ih]
        constructor
        · rintro ⟨t, ht, e⟩
          exact ⟨t+1, by omega, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨_|t, ht, e⟩
          · simp at e
            omega
          · exact ⟨t, by omega, by rw [Nat.mul_succ] at e; omega⟩
  have ge (k : ℕ) : (2^d-1) * g k + 1 = 2^(d*k) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [gs, Nat.mul_succ d k, pow_add, ← ih]
      have h : 2^d - 1 + 1 = (2:ℕ)^d := Nat.sub_add_cancel
        (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) d))
      calc
        _ = ((2^d - 1) * g k) * 2^d + (2^d - 1 + 1) := by ring
        _ = _ := by rw [h]; ring
  have h : 0 < (2:ℕ)^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  simp only [stripe, Nat.shiftLeft_eq, one_mul]
  rw [← ge, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ h]
  rw [gb ((U - 1) / d + 1) i]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.mul_comm]; omega)), rfl⟩

/-- A union of masks constructed by traversing the first k indices. -/
lemma union_bit (op : ℕ → ℕ → ℕ) (i : ℕ) (Q : ℕ → Prop) (init : ℕ)
    (h : ∀ x j, (op x j).testBit i = true ↔ x.testBit i = true ∨ Q j) (k : ℕ) :
    ((List.range k).foldl op init).testBit i = true ↔
      init.testBit i = true ∨ ∃ j < k, Q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h, ih]
    constructor
    · rintro ((h₀ | ⟨j,hj,hq⟩) | hk)
      · exact .inl h₀
      · exact .inr ⟨j, by omega, hq⟩
      · exact .inr ⟨k, by omega, hk⟩
    · rintro (h₀ | ⟨j,hj,hq⟩)
      · exact .inl (.inl h₀)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact .inl (.inr ⟨j, hlt, hq⟩)
      · exact .inr hq

/-- For an input below 2^22 the possible trial divisors need only go
through 2047. Start with 0 and 1, and remove each divisor from its
own multiples before taking the union. The preliminary filter skips
composite divisors and retains every prime. -/
lemma prime_bit {U : ℕ} (hu : U ≤ 4194304) :
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 44).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      if keep (i+2) then x ||| (stripe (i+2) ^^^ (1 <<< (i+2))) else x
    let P := (List.range 2046).foldl strike 3 ^^^ V
    ∀ m < U, P.testBit m = true ↔ m.Prime := by
  intro V stripe keep strike P m hm
  have hv : V.testBit m = true := by
    simp [V, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hm]
  have safe {d : ℕ} (hp : d.Prime) : keep d = true := by
    unfold keep
    refine List.all_eq_true.mpr ?_
    intro k _
    apply decide_eq_true
    by_cases h : d = k+2
    · exact .inl h
    · apply Or.inr
      intro hdiv
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with h1 | h1
      · omega
      · exact h h1.symm
  have step (x i : ℕ) :
      (strike x i).testBit m = true ↔ x.testBit m = true ∨ keep (i+2) = true ∧ i+2 ≠ m ∧ i+2 ∣ m := by
    have hd : (stripe (i+2)).testBit m = true ↔ i+2 ∣ m := stripe_bit (by omega) hm
    unfold strike
    by_cases hk : keep (i+2) = true
    case neg => simp [hk]
    rw [if_pos hk, and_iff_right hk]
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_xor, Nat.shiftLeft_eq,
      one_mul, Nat.testBit_two_pow]
    by_cases e : i+2 = m
    · have h := hd.mpr (dvd_of_eq e)
      rw [h]
      simp [e]
    · simp [e, hd]
  have h := union_bit strike m (fun i => keep (i+2) = true ∧ i+2 ≠ m ∧ i+2 ∣ m) 3 step 2046
  have init : (3 : ℕ).testBit m = true ↔ m < 2 := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  rw [init] at h
  unfold P
  rw [Nat.testBit_xor, hv, Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, h]
  constructor
  · intro ha
    have h2 : 2 ≤ m := by omega
    by_contra hnp
    have hl := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have hd := hp.two_le
    have hd' : m.minFac ≤ 2047 := by nlinarith
    have hne : m.minFac ≠ m := ne_of_lt ((Nat.not_prime_iff_minFac_lt h2).mp hnp)
    apply ha
    refine .inr ⟨m.minFac-2, by omega, ?_⟩
    rw [Nat.sub_add_cancel hd]
    exact ⟨safe hp, hne, Nat.minFac_dvd m⟩
  · rintro hp (hsmall | ⟨i, _, _, he, hd⟩)
    · exact (not_lt_of_ge hp.two_le) hsmall
    · exact (Nat.prime_def_lt'.mp hp).2 (i+2) (by omega)
        (lt_of_le_of_ne (Nat.le_of_dvd hp.pos hd) he) hd

/-- Changing an unset bit has no carry. -/
lemma flip_up {m j : ℕ} (h : m.testBit j = false) :
    m ^^^ 2 ^ j = m + 2 ^ j := by
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  have he : Even (m / 2 ^ j) := by
    rw [Nat.even_iff]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
    omega
  have ha := Nat.mod_add_div m (2 ^ j)
  have hb := Nat.mod_add_div (m ^^^ 2 ^ j) (2 ^ j)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_self, Nat.div_self hp,
    Nat.xor_zero, Nat.xor_one_of_even he, Nat.mul_add, Nat.mul_one] at hb
  omega

lemma flip_down {m j : ℕ} (h : m.testBit j = true) :
    2 ^ j ≤ m ∧ m ^^^ 2 ^ j = m - 2 ^ j := by
  have e : (m ^^^ 2 ^ j).testBit j = false := by simp [Nat.testBit_xor, h]
  have a := flip_up e
  rw [Nat.xor_xor_cancel_right] at a
  omega

/-- A mask alternating with a shift by 2^j selects the zero bit at j. -/
lemma low_correct {U L j : ℕ}
    (h : (L ^^^ (L <<< (2 ^ j))) = 2 ^ U - 1) :
    ∀ i < U, L.testBit i = !(i.testBit j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e := congrArg (fun t : ℕ => t.testBit i) h
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi] at e
    by_cases hle : i ≥ 2 ^ j
    · have hp : 0 < (2 : ℕ) ^ j := by positivity
      rw [decide_eq_true hle, Bool.true_and, ih (i - 2^j) (by omega) (by omega)] at e
      have a := Nat.testBit_two_pow_add_eq (i - 2^j) j
      rw [Nat.add_sub_of_le hle] at a
      rw [a]
      cases hv : L.testBit i <;> cases he : (i - 2^j).testBit j <;> simp_all
    · rw [decide_eq_false hle, Bool.false_and, Bool.xor_false] at e
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hle), e]
      rfl

lemma flip_bit {U L j : ℕ} (h : (L ^^^ (L <<< (2 ^ j))) = 2 ^ U - 1)
    (P i : ℕ) (hi : i < U) :
    (((P >>> (2 ^ j)) &&& L) ||| ((P &&& L) <<< (2 ^ j))).testBit i =
      P.testBit (i ^^^ 2 ^ j) := by
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.testBit_and, low_correct h _ hi, low_correct h _ (show i - 2^j < U from lt_of_le_of_lt (Nat.sub_le _ _) hi)]
  cases he : i.testBit j with
  | true =>
    obtain ⟨hs, hx⟩ := flip_down he
    have ht : (i - 2^j).testBit j = false := by
      rw [← hx, Nat.testBit_xor, he, Nat.testBit_two_pow_self]
      rfl
    simp [hx, ht, hs]
  | false =>
    have ht : (decide (i ≥ 2^j) && !(i - 2^j).testBit j) = false := by
      by_cases hs : i ≥ 2^j
      · have h' := Nat.testBit_two_pow_add_eq (i - 2^j) j
        rw [Nat.add_sub_of_le hs, he] at h'
        rw [← h', Bool.and_false]
      simp [hs]
    rw [flip_up he, add_comm i (2 ^ j)]
    cases a : decide (i ≥ 2^j) <;> cases b : (i - 2^j).testBit j <;> simp_all

lemma interval_bit {b u : ℕ} (hb : b ≤ u) (i : ℕ) (hi : i < u) :
    ((1 <<< u) - (1 <<< b) : ℕ).testBit i = true ↔ b ≤ i := by
  have hp : 1 ≤ (2 : ℕ)^b := Nat.succ_le_of_lt (by positivity)
  have hu : 2^b ≤ (2 : ℕ)^u := Nat.pow_le_pow_right (by decide) hb
  have hl : (2:ℕ)^b - 1 < 2^u := by omega
  have hf := Nat.testBit_two_pow_sub_succ hl i
  rw [Nat.sub_add_cancel hp, Nat.testBit_two_pow_sub_one, decide_eq_true hi] at hf
  simp only [Nat.shiftLeft_eq, one_mul, hf, Bool.true_and]
  simp

/-- Identify the exceptional odd inputs without enumerating a million instances
of Nat.Prime. There is one lookup for each position in the complete 22-bit word. -/
lemma missing_bit {U : ℕ} (hU : U = 4194304) (P : ℕ)
    (hp : ∀ m < U, P.testBit m = true ↔ m.Prime)
    (low : ℕ → ℕ) (hl : ∀ j < 22, (low j ^^^ (low j <<< 2^j)) = 2^U - 1) :
    let V := (1 <<< U : ℕ) - 1
    let flip := fun (x j : ℕ) =>
      x ||| (((P >>> (2 ^ j)) &&& low j) ||| ((P &&& low j) <<< (2 ^ j)))
    let H := (List.range 22).foldl flip 0
    let E := (H ^^^ V) &&& ((1 <<< 2131099) - (1 <<< 603)) &&& (low 0 <<< 1)
    let bad := fun m : ℕ => 603 ≤ m ∧ Odd m ∧ ∀ j : Fin 22, ¬(m ^^^ 2 ^ j.val).Prime
    ∀ m < 2131099, E.testBit m = true ↔ bad m := by
  intro V flip H E bad m hm
  have hu : m < U := by omega
  have hv : V.testBit m = true := by
    simp [V, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hu]
  have he (j : ℕ) (hj : j < 22) :
      (((P >>> (2 ^ j)) &&& low j) ||| ((P &&& low j) <<< (2 ^ j))).testBit m = true ↔
        (m ^^^ 2 ^ j).Prime := by
    rw [flip_bit (hl j hj) _ _ hu, hp]
    rw [hU] at hu ⊢
    exact Nat.xor_lt_two_pow (n := 22) hu (Nat.pow_lt_pow_right (by decide) hj)
  have hs (x j : ℕ) : (flip x j).testBit m = true ↔ x.testBit m = true ∨
      (((P >>> (2 ^ j)) &&& low j) ||| ((P &&& low j) <<< (2 ^ j))).testBit m = true := by
    unfold flip
    rw [Nat.testBit_or, Bool.or_eq_true]
  have hh : H.testBit m = true ↔ ∃ j : Fin 22, (m ^^^ 2 ^ j.val).Prime := by
    unfold H
    rw [union_bit flip m (fun j => (((P >>> (2 ^ j)) &&& low j) |||
        ((P &&& low j) <<< (2 ^ j))).testBit m = true) 0 hs, Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨⟨j,hj⟩, (he j hj).mp h⟩
    · rintro ⟨j,h⟩
      exact ⟨j.val,j.isLt,(he j.val j.isLt).mpr h⟩
  have ho : (low 0 <<< 1).testBit m = true ↔ Odd m := by
    have a := congrArg (fun t : ℕ => t.testBit m) (hl 0 (by decide))
    rw [Nat.testBit_xor, low_correct (hl 0 (by decide)) _ hu, Nat.testBit_two_pow_sub_one,
      decide_eq_true hu, pow_zero] at a
    rw [Nat.odd_iff]
    rw [Nat.testBit_zero] at a
    cases hb : (low 0 <<< 1).testBit m <;> by_cases hn : m % 2 = 1 <;> simp [hb, hn] at a ⊢
  unfold E bad
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
    interval_bit (by decide) m hm, ho, Nat.testBit_xor, hv, Bool.xor_true,
    Bool.not_eq_true', ← Bool.not_eq_true, hh, not_exists]
  tauto

lemma bits_sum (x n : ℕ) :
    x % 2^n = ∑ i ∈ Finset.range n, if x.testBit i then 2^i else 0 := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.testBit_eq_decide_div_mod_eq, pow_succ, Nat.mod_mul]
    rcases show x / 2^n % 2 = 0 ∨ x / 2^n % 2 = 1 by omega with h | h <;> simp [h]

lemma add_fold (a : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun s i => s + a i) 0 = ∑ i ∈ Finset.range k, a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

lemma lane_bit {U i t : ℕ} (hi : i < 22) (ht : t < U) :
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    (stripe 22 <<< i).testBit t = true ↔ t % 22 = i := by
  intro stripe
  have he : (stripe 22).testBit (t-i) = true ↔ 22 ∣ t-i :=
    stripe_bit (by decide) (lt_of_le_of_lt (Nat.sub_le _ _) ht)
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, he, Nat.dvd_iff_mod_eq_zero]
  omega

/-- A single shifted lane places every surviving bit in a position divisible by 22. -/
lemma lane_sum {U N i : ℕ} (hn : N ≤ U) (hi : i < 22) (x : ℕ) :
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    ((x % (1 <<< N) &&& (stripe 22 <<< i)) <<< (22-i)) =
      ∑ t ∈ Finset.range N, if t % 22 = i then
        (if x.testBit t then 2^t * 2^(22-i) else 0) else 0 := by
  intro stripe
  let z := x % (1 <<< N) &&& (stripe 22 <<< i)
  have hl : z < 2^N := by
    apply lt_of_le_of_lt Nat.and_le_left
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_lt _ (by positivity)
  change z <<< (22-i) = _
  rw [Nat.shiftLeft_eq, ← Nat.mod_eq_of_lt hl, bits_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have he : (stripe 22 <<< i).testBit t = true ↔ t % 22 = i :=
    lane_bit hi (lt_of_lt_of_le ht' hn)
  unfold z
  rw [Nat.testBit_and, show (1 <<< N : ℕ) = 2^N by rw [Nat.shiftLeft_eq, one_mul],
    Nat.testBit_mod_two_pow, decide_eq_true ht', Bool.true_and]
  simp only [Bool.and_eq_true, he]
  split_ifs <;> first | rfl | exact zero_mul _ | tauto

/-- Count the set bits below N with one aggregate remainder operation.
After separation into residue classes, each selected bit contributes
a power of 2^22 and thus exactly one modulo 2^22 - 1. -/
lemma packed_count {U N : ℕ} (hn : N ≤ U) (hsize : N < 4194303) (x : ℕ) :
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let total := fun x : ℕ => ((List.range 22).foldl
      (fun s i => s + (((x % (1 <<< N)) &&& (stripe 22 <<< i)) <<< (22 - i))) 0) % ((1 <<< 22) - 1)
    total x = ((Finset.range N).filter fun t => x.testBit t = true).card := by
  intro stripe total
  let a := fun i : ℕ => (((x % (1 <<< N)) &&& (stripe 22 <<< i)) <<< (22-i))
  let w := fun t : ℕ => if x.testBit t then 2^t * 2^(22 - t%22) else 0
  have fold : (List.range 22).foldl (fun s i => s + a i) 0 =
      ∑ t ∈ Finset.range N, w t := by
    calc
      _ = ∑ i ∈ Finset.range 22, a i := add_fold a 22
      _ = ∑ i ∈ Finset.range 22, ∑ t ∈ Finset.range N, if t % 22 = i then
            (if x.testBit t then 2^t * 2^(22-i) else 0) else 0 := by
          exact Finset.sum_congr rfl fun i hi => lane_sum hn (Finset.mem_range.mp hi) x
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_eq_single (t%22)]
        · simp [w]
        · intro i _ hi
          exact if_neg (Ne.symm hi)
        · intro h
          exact False.elim (h (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have hmod : (∑ t ∈ Finset.range N, w t) ≡
      ((Finset.range N).filter fun t => x.testBit t = true).card [MOD 4194303] := by
    rw [Finset.card_filter]
    apply Nat.ModEq.sum
    intro t _
    unfold w
    by_cases hb : x.testBit t = true
    · rw [if_pos hb, if_pos hb, ← pow_add,
        show t + (22-t%22) = 22 * (t/22 + 1) by omega, pow_mul]
      simpa only [one_pow] using
        (show (2:ℕ)^22 ≡ 1 [MOD 4194303] by decide).pow (t/22 + 1)
    · rw [if_neg hb, if_neg hb]
  have small := lt_of_le_of_lt (Finset.card_filter_le (Finset.range N)
    (fun t => x.testBit t = true)) (by simpa using hsize : (Finset.range N).card < 4194303)
  change ((List.range 22).foldl (fun s i => s + a i) 0) % 4194303 = _
  rw [fold]
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt small] at hmod
  exact hmod

lemma split_count {U : ℕ} (hU : U = 4194304) :
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 44).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      if keep (i+2) then x ||| (stripe (i+2) ^^^ (1 <<< (i+2))) else x
    let P := (List.range 2046).foldl strike 3 ^^^ V
    let low := fun j : ℕ => V / ((1 <<< (2 ^ j) : ℕ) + 1)
    let flip := fun (x j : ℕ) =>
      x ||| (((P >>> (2 ^ j)) &&& low j) ||| ((P &&& low j) <<< (2 ^ j)))
    let H := (List.range 22).foldl flip 0
    let E := (H ^^^ V) &&& ((1 <<< 2131099) - (1 <<< 603)) &&& (low 0 <<< 1)
    let total := fun x : ℕ => ((List.range 22).foldl
      (fun s i => s + (((x % (1 <<< 2131099)) &&& (stripe 22 <<< i)) <<< (22 - i))) 0) % ((1 <<< 22) - 1)
    (∀ j : Fin 22, (low j.val ^^^ (low j.val <<< (2 ^ j.val))) = V) ∧
    total (E &&& P) = 17286 ∧ total (E &&& (P ^^^ V)) = 46296 →
    let bad := fun m : ℕ => 603 ≤ m ∧ Odd m ∧ ∀ j : Fin 22, ¬(m ^^^ 2 ^ j.val).Prime
    ((Finset.range 2131099).filter fun m => bad m ∧ m.Prime).card = 17286 ∧
    ((Finset.range 2131099).filter fun m => bad m ∧ ¬m.Prime).card = 46296 := by
  intro V stripe keep strike P low flip H E total checks bad
  have hn : 2131099 ≤ U := by omega
  have hp : ∀ m < U, P.testBit m = true ↔ m.Prime := prime_bit hU.le
  have hl : ∀ j < 22, (low j ^^^ (low j <<< 2^j)) = 2^U - 1 := by
    intro j hj
    have h : (low j ^^^ (low j <<< 2^j)) = V := checks.1 ⟨j,hj⟩
    simpa only [V, Nat.shiftLeft_eq, one_mul] using h
  have he : ∀ m < 2131099, E.testBit m = true ↔ bad m :=
    missing_bit hU P hp low hl
  have count (x : ℕ) (q : ℕ → Prop) [DecidablePred q]
      (hx : ∀ m < 2131099, x.testBit m = true ↔ q m) :
      ((Finset.range 2131099).filter q).card = total x := by
    have eq : total x = ((Finset.range 2131099).filter fun m => x.testBit m = true).card :=
      packed_count hn (by decide) x
    rw [eq]
    apply congrArg Finset.card
    exact Finset.filter_congr fun m hm => (hx m (Finset.mem_range.mp hm)).symm
  constructor
  · refine (count (E &&& P) _ ?_).trans checks.2.1
    intro m hm
    rw [Nat.testBit_and, Bool.and_eq_true, he m hm, hp m (lt_of_lt_of_le hm hn)]
  · refine (count (E &&& (P ^^^ V)) _ ?_).trans checks.2.2
    intro m hm
    have hu := lt_of_lt_of_le hm hn
    have hv : V.testBit m = true := by
      simp [V, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hu]
    rw [Nat.testBit_and, Bool.and_eq_true, he m hm, Nat.testBit_xor, hv,
      Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, hp m hu]

/- Check the 22 alternating masks and evaluate both packed counts in the kernel. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
lemma verify_sieve :
    let U := 4194304
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 44).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      if keep (i+2) then x ||| (stripe (i+2) ^^^ (1 <<< (i+2))) else x
    let P := (List.range 2046).foldl strike 3 ^^^ V
    let low := fun j : ℕ => V / ((1 <<< (2 ^ j) : ℕ) + 1)
    let flip := fun (x j : ℕ) =>
      x ||| (((P >>> (2 ^ j)) &&& low j) ||| ((P &&& low j) <<< (2 ^ j)))
    let H := (List.range 22).foldl flip 0
    let E := (H ^^^ V) &&& ((1 <<< 2131099) - (1 <<< 603)) &&& (low 0 <<< 1)
    let total := fun x : ℕ => ((List.range 22).foldl
      (fun s i => s + (((x % (1 <<< 2131099)) &&& (stripe 22 <<< i)) <<< (22 - i))) 0) % ((1 <<< 22) - 1)
    (∀ j : Fin 22, (low j.val ^^^ (low j.val <<< (2 ^ j.val))) = V) ∧
    total (E &&& P) = 17286 ∧ total (E &&& (P ^^^ V)) = 46296 := by
  decide +kernel

/-- There are exactly 63,582 unresolved odd inputs after all low flips. -/
lemma counts :
    let bad := fun m : ℕ => 603 ≤ m ∧ Odd m ∧ ∀ j : Fin 22, ¬(m ^^^ 2 ^ j.val).Prime
    ((Finset.range 2131099).filter fun m => bad m ∧ m.Prime).card = 17286 ∧
    ((Finset.range 2131099).filter fun m => bad m ∧ ¬m.Prime).card = 46296 :=
  split_count (U := 4194304) rfl verify_sieve

/-- Remaining composite inputs in increasing order. -/
def H1 : Prop :=
  let bad := fun m : ℕ => 603 ≤ m ∧ Odd m ∧ ∀ j : Fin 22, ¬(m ^^^ 2 ^ j.val).Prime
  let s := ((Finset.range 2131099).filter fun m => bad m ∧ ¬m.Prime).sort (· ≤ ·)
  ∀ i < 46296, ∃ j : ℕ, 22 ≤ j ∧ (s.getD i 0 + 2 ^ j).Prime

/-- Remaining prime inputs in increasing order. -/
def H2 : Prop :=
  let bad := fun m : ℕ => 603 ≤ m ∧ Odd m ∧ ∀ j : Fin 22, ¬(m ^^^ 2 ^ j.val).Prime
  let s := ((Finset.range 2131099).filter fun m => bad m ∧ m.Prime).sort (· ≤ ·)
  ∀ i < 17286, ∃ j : ℕ, 22 ≤ j ∧ (s.getD i 0 + 2 ^ j).Prime

/-- The default in getD is never used at any of the requested indices. -/
lemma ranked {s : Finset ℕ} {k : ℕ} (h : s.card = k) (q : ℕ → Prop) :
    (∀ i < k, q ((s.sort (· ≤ ·)).getD i 0)) ↔ ∀ m ∈ s, q m := by
  have hl : (s.sort (· ≤ ·)).length = k := (Finset.length_sort _).trans h
  constructor
  · intro a m hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hm)
    have b := a i (hl ▸ hi)
    rwa [List.getD_eq_getElem _ _ hi, he] at b
  · intro a i hi
    have hi' : i < (s.sort (· ≤ ·)).length := by rwa [hl]
    rw [List.getD_eq_getElem _ _ hi']
    exact a _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))

/-- Equivalently, the high-bit task can be proved directly for each exceptional
odd integer. The ordering and the partition cause no loss. -/
lemma residual_iff :
    let bad := fun m : ℕ => 603 ≤ m ∧ Odd m ∧ ∀ j : Fin 22, ¬(m ^^^ 2 ^ j.val).Prime
    H1 ∧ H2 ↔ ∀ m < 2131099, bad m → ∃ j : ℕ, 22 ≤ j ∧ (m + 2^j).Prime := by
  intro bad
  let q := fun m : ℕ => ∃ j : ℕ, 22 ≤ j ∧ (m + 2^j).Prime
  have a : H1 ↔ ∀ m ∈ (Finset.range 2131099).filter (fun m => bad m ∧ ¬m.Prime), q m :=
    ranked counts.2 q
  have b : H2 ↔ ∀ m ∈ (Finset.range 2131099).filter (fun m => bad m ∧ m.Prime), q m :=
    ranked counts.1 q
  rw [a, b]
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ha,hb⟩ m hm hbad
    by_cases hp : m.Prime
    · exact hb m ⟨hm,hbad,hp⟩
    · exact ha m ⟨hm,hbad,hp⟩
  · intro h
    exact ⟨fun m hm => h m hm.1 hm.2.1, fun m hm => h m hm.1 hm.2.1⟩

/-- A prime at a single differing bit amounts to primality of the flipped input. -/
lemma one_bit (m : ℕ) :
    (∃ p j : ℕ, p.Prime ∧ p ^^^ m = 2 ^ j) ↔ ∃ j : ℕ, (m ^^^ 2 ^ j).Prime := by
  constructor
  · rintro ⟨p,j,hp,e⟩
    refine ⟨j, ?_⟩
    rwa [← e, Nat.xor_left_comm, Nat.xor_self, Nat.xor_zero]
  · rintro ⟨j,hp⟩
    refine ⟨_, j, hp, ?_⟩
    rw [Nat.xor_right_comm, Nat.xor_self, Nat.zero_xor]

lemma high_bit {m j : ℕ} (hm : m < 2131099) (hj : 22 ≤ j) :
    m ^^^ 2 ^ j = m + 2 ^ j := by
  have h : m < 2^22 := by omega
  exact flip_up (Nat.testBit_lt_two_pow (lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) hj)))

/-- Any solution of the original covering task must solve both remaining lists. -/
lemma necessary (h : ∀ n : ℕ, 300 < n → n < 1065549 →
    ∃ p j : ℕ, p.Prime ∧ p ^^^ (2 * n + 1) = 2 ^ j) : H1 ∧ H2 := by
  apply residual_iff.mpr
  rintro m hm ⟨hlo, ho, miss⟩
  obtain ⟨n, rfl⟩ := ho
  obtain ⟨j,hj⟩ := (one_bit _).mp (h n (by omega) (by omega))
  have h22 : 22 ≤ j := by
    by_contra! hlt
    exact miss ⟨j,hlt⟩ hj
  exact ⟨j,h22, by rwa [← high_bit hm h22]⟩

theorem main : H1 → H2 → OMA.R_oeis_a335653_R1_H2_R1.H2 := by
  intro h₁ h₂ n hlo hhi
  apply (one_bit _).mpr
  let m := 2 * n + 1
  have hm : m < 2131099 := by omega
  by_cases h : ∃ i : Fin 22, (m ^^^ 2 ^ i.val).Prime
  · obtain ⟨i, hi⟩ := h
    exact ⟨i.val,hi⟩
  push Not at h
  obtain ⟨j,h22,hj⟩ := residual_iff.mp ⟨h₁,h₂⟩ m hm ⟨by omega, ⟨n,rfl⟩,h⟩
  exact ⟨j, by rwa [high_bit hm h22]⟩

end OMA.R_oeis_a335653_R1_H2_R1_H2_R1
