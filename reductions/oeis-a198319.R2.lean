import OMAStatements.S_oeis_a198319

-- Credit: @er3s56
-- Source: https://oeis.org/A198319
namespace OMA.R_oeis_a198319_R2

-- The geometric quotient has a 1 exactly at the multiples of d below d*t.
private theorem stripe_bit (d t i : ℕ) (hd : 0 < d) (hi : i < d * t) :
    Nat.testBit (((1 <<< (d * t)) - 1) / ((1 <<< d) - 1)) i = true ↔ d ∣ i := by
  have hgt : 1 < 2 ^ d := Nat.one_lt_two_pow hd.ne'
  have divsum (k : ℕ) : ((1 <<< (d * k)) - 1) / ((1 <<< d) - 1) =
      ∑ j ∈ Finset.range k, (2 ^ d : ℕ) ^ j := by
    have h := geom_sum_mul_add ((2 : ℕ) ^ d - 1) k
    rw [Nat.sub_add_cancel hgt.le, ← pow_mul] at h
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, ← h, Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (by omega)]
  rw [divsum]
  induction t generalizing i with
  | zero => simp at hi
  | succ t ih =>
    have s : ∑ j ∈ Finset.range (t + 1), (2 ^ d : ℕ) ^ j =
        1 + 2 ^ d * (∑ j ∈ Finset.range t, (2 ^ d : ℕ) ^ j) := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      exact congrArg (1 + ·) (Finset.sum_congr rfl (fun j _ => pow_succ' _ _))
    rw [s]
    by_cases h : i < d
    · have hh : (1 + 2 ^ d * (∑ j ∈ Finset.range t, (2 ^ d : ℕ) ^ j)) % 2 ^ d = 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgt]
      have hb := Nat.testBit_mod_two_pow
        (1 + 2 ^ d * (∑ j ∈ Finset.range t, (2 ^ d : ℕ) ^ j)) d i
      simp only [hh, h, decide_true, Bool.true_and] at hb
      rw [← hb]
      have done : d ∣ i ↔ i = 0 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h]
      rw [done, show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      have hj : j < d * t := by rw [Nat.mul_succ] at hi; omega
      rw [Nat.add_comm d j, Nat.testBit_add, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hgt, zero_add, Nat.dvd_add_left (dvd_refl _)]
      exact ih j hj

private theorem sieve_correct (L N R : ℕ) (hr : L + N < (R + 1) ^ 2)
    (ps : List ℕ) (hpos : ∀ d ∈ ps, 2 ≤ d)
    (hpr : ∀ d : ℕ, d.Prime → d ≤ R → d ∈ ps) :
    let stripe := fun d : ℕ =>
      let S := ((1 <<< (d * (N / d + 2))) - 1) / ((1 <<< d) - 1)
      if L < 2 * d then S <<< (2 * d - L) else S >>> (L % d)
    let composite := ps.foldl (fun a d => a ||| stripe d) (3 >>> L)
    let m := composite ^^^ ((1 <<< (N + 1)) - 1)
    ∀ i : ℕ, i ≤ N → (m.testBit i = true ↔ (L + i).Prime) := by
  intro stripe composite m i hi
  have hs (d : ℕ) (hd : 2 ≤ d) :
      (stripe d).testBit i = true ↔ 2 * d ≤ L + i ∧ d ∣ L + i := by
    dsimp only [stripe]
    have hmul : N < d * (N / d + 1) := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (Nat.lt_succ_self _)
    have hmul' : d * (N / d + 2) = d * (N / d + 1) + d := Nat.mul_succ d _
    split
    next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        stripe_bit _ _ _ (by omega) (by omega)]
      have he : i - (2 * d - L) = L + i - 2 * d := by omega
      rw [he, show i ≥ 2 * d - L ↔ 2 * d ≤ L + i by omega]
      exact and_congr_right fun h' => Nat.dvd_sub_iff_left h' (dvd_mul_left _ _)
    next h =>
      have : L % d < d := Nat.mod_lt L (by omega)
      rw [Nat.testBit_shiftRight, stripe_bit _ _ _ (by omega) (by omega),
        and_iff_right (by omega : 2 * d ≤ L + i), Nat.dvd_iff_mod_eq_zero,
        Nat.mod_add_mod, Nat.dvd_iff_mod_eq_zero]
  have hf (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (a : ℕ) :
      (l.foldl (fun x d => x ||| stripe d) a).testBit i = true ↔
        a.testBit i = true ∨ ∃ d ∈ l, 2 * d ≤ L + i ∧ d ∣ L + i := by
    induction l generalizing a with
    | nil => simp
    | cons d l ih =>
      rw [List.foldl_cons, ih (fun p h => hl p (List.mem_cons_of_mem _ h)),
        Nat.testBit_or, Bool.or_eq_true, hs d (hl d (by simp))]
      simp [or_assoc]
  have hc : composite.testBit i = true ↔ ¬ (L + i).Prime := by
    have h3 : ((3 : ℕ) >>> L).testBit i = true ↔ L + i < 2 := by
      rw [Nat.testBit_shiftRight, show (3 : ℕ) = 2 ^ 2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    change (ps.foldl (fun x d => x ||| stripe d) (3 >>> L)).testBit i = true ↔ _
    rw [hf ps hpos, h3]
    constructor
    · rintro (hlt | ⟨d, hd, hle, hdvd⟩) hp
      · exact (Nat.not_lt_of_ge hp.two_le) hlt
      have := hp.eq_one_or_self_of_dvd d hdvd
      have := hpos d hd
      omega
    · intro h
      by_cases hl : L + i < 2
      · exact .inl hl
      have hp := Nat.minFac_prime (by omega : L + i ≠ 1)
      have hu := Nat.minFac_sq_le_self (by omega : 0 < L + i) h
      have h₂ := hp.two_le
      have hb : (L + i).minFac ≤ R := by
        by_contra! hb
        exact (Nat.not_le_of_lt ((hu.trans (Nat.add_le_add_left hi L)).trans_lt hr)) (Nat.pow_le_pow_left hb 2)
      exact .inr ⟨_, hpr _ hp hb, by nlinarith, Nat.minFac_dvd (L + i)⟩
  dsimp only [m]
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have hlt : i < N + 1 := by omega
  simp [hlt]
  simpa using not_congr hc

private theorem primes_mask (L N R : ℕ) (hr : L + N < (R + 1) ^ 2) :
    let ps := ((List.range (R + 1)).filter (fun d =>
      decide (2 ≤ d) && (decide (d ≤ 47) || Nat.gcd d (Nat.factorial 47) == 1)))
    let stripe := fun d : ℕ =>
      let S := ((1 <<< (d * (N / d + 2))) - 1) / ((1 <<< d) - 1)
      if L < 2 * d then S <<< (2 * d - L) else S >>> (L % d)
    let composite := ps.foldl (fun a d => a ||| stripe d) (3 >>> L)
    let m := composite ^^^ ((1 <<< (N + 1)) - 1)
    ∀ i : ℕ, i ≤ N → (m.testBit i = true ↔ (L + i).Prime) := by
  intro ps
  apply sieve_correct L N R hr ps
  · intro d hd
    have hm := (List.mem_filter.mp hd).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1
  · intro d hp hd
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le hd), ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hp.two_le, ?_⟩
    by_cases h : d ≤ 47
    · exact Or.inl h
    exact Or.inr (Nat.coprime_iff_gcd_eq_one.mp
      (hp.coprime_iff_not_dvd.mpr fun h' => h (hp.dvd_factorial.mp h')))

-- Read a single bit of a union of masks.
private theorem fold_bits (f : ℕ → ℕ) (l : List ℕ) (x a : ℕ) :
    (l.foldl (fun b i => b ||| f i) a).testBit x = true ↔
    a.testBit x = true ∨ ∃ i ∈ l, (f i).testBit x = true := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or]
    simp [or_assoc]

private theorem count_split (a b k : ℕ) (hk : 0 < k) :
    (k ≤ a ∨ k ≤ b) ∨ (∃ i < k - 1, i + 1 ≤ a ∧ k - 1 - i ≤ b) ↔ k ≤ a + b := by
  constructor
  · rintro ((h | h) | ⟨i, hi, ha, hb⟩) <;> omega
  · intro h
    by_cases h₁ : k ≤ a
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : k ≤ b
    · exact Or.inl (Or.inr h₂)
    exact Or.inr ⟨a - 1, by omega, by omega, by omega⟩

-- Bit x of component k asserts that the window at x has at least k primes.
-- Concatenation tests all the ways the two halves can supply k of them.
private theorem join_masks {N : ℕ} {P : ℕ → Prop} [DecidablePred P] (a b : ℕ × (ℕ → ℕ))
    (ha : (∀ x k : ℕ, x + a.1 ≤ N + 1 → 0 < k → ((a.2 k).testBit x = true ↔
          k ≤ ((Finset.Ico x (x + a.1)).filter P).card)))
    (hb : (∀ x k : ℕ, x + b.1 ≤ N + 1 → 0 < k → ((b.2 k).testBit x = true ↔
          k ≤ ((Finset.Ico x (x + b.1)).filter P).card))) :
    let c : ℕ × (ℕ → ℕ) := (a.1 + b.1, fun k =>
        (List.range (k - 1)).foldl (fun acc i =>
          acc ||| (a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)))
          (a.2 k ||| (b.2 k >>> a.1)))
    (∀ x k : ℕ, x + c.1 ≤ N + 1 → 0 < k → ((c.2 k).testBit x = true ↔
        k ≤ ((Finset.Ico x (x + c.1)).filter P).card)) := by
  intro c x k hx hk
  change x + (a.1 + b.1) ≤ N + 1 at hx
  have hax : x + a.1 ≤ N + 1 := by omega
  have hbx : x + a.1 + b.1 ≤ N + 1 := by omega
  dsimp only [c]
  rw [fold_bits (fun i => a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)),
    Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, Nat.add_comm a.1 x,
    ha x k hax hk, hb (x + a.1) k hbx hk, ← Nat.add_assoc x a.1 b.1,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right x a.1) (Nat.le_add_right _ b.1),
    Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
    ← count_split _ _ k hk]
  apply or_congr_right
  apply exists_congr
  intro i
  rw [List.mem_range]
  apply and_congr_right
  intro hi
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_comm a.1 x,
    ha _ _ hax (by omega), hb _ _ hbx (by omega)]

private theorem build_masks {N m : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hm : ∀ i : ℕ, i ≤ N → (m.testBit i = true ↔ P i)) (bits : List Bool) :
    let start : ℕ × (ℕ → ℕ) := (1, fun k => if k = 1 then m else 0)
    let join : ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) :=
      fun a b => (a.1 + b.1, fun k =>
        (List.range (k - 1)).foldl (fun acc i =>
          acc ||| (a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)))
          (a.2 k ||| (b.2 k >>> a.1)))
    let step := fun a (bit : Bool) => if bit then join (join a a) start else join a a
    let v := bits.foldl step start
    (∀ x k : ℕ, x + v.1 ≤ N + 1 → 0 < k → ((v.2 k).testBit x = true ↔
        k ≤ ((Finset.Ico x (x + v.1)).filter P).card)) := by
  intro start join step
  let good := fun a : ℕ × (ℕ → ℕ) =>
    (∀ x k : ℕ, x + a.1 ≤ N + 1 → 0 < k → ((a.2 k).testBit x = true ↔
        k ≤ ((Finset.Ico x (x + a.1)).filter P).card))
  have hs : good start := by
    intro x k hx hk
    change x + 1 ≤ N + 1 at hx
    dsimp only [start]
    rw [Nat.Ico_succ_singleton]
    rw [Finset.filter_singleton]
    by_cases hp : P x
    · have hb := (hm x (by omega)).mpr hp
      by_cases he : k = 1
      · simp [hp, he, hb]
      · simp [hp, he]; omega
    · have hb := mt (hm x (by omega)).mp hp
      by_cases he : k = 1
      · simp [hp, he, hb]
      · simp [hp, he]; omega
  have hj : ∀ a b, good a → good b → good (join a b) :=
    fun a b ha hb => join_masks a b ha hb
  have iter (l : List Bool) (a : ℕ × (ℕ → ℕ)) (ha : good a) :
      good (l.foldl step a) := by
    induction l generalizing a with
    | nil => exact ha
    | cons f l ih =>
      rw [List.foldl_cons]
      apply ih
      cases f
      · exact hj _ _ ha ha
      · exact hj _ _ (hj _ _ ha ha) hs
  exact iter bits start hs

private theorem low_bits {a M x : ℕ} (h : a % (1 <<< M) = (1 <<< M) - 1)
    (hx : x < M) : a.testBit x = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have ht := congrArg (fun z : ℕ => z.testBit x) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at ht
  simpa only [hx, decide_true, Bool.true_and] using ht

-- A segmented sieve. All counts refer to [L+x, L+x+width).
private theorem window_bits (L N R : ℕ) (bits : List Bool)
    (hr : L + N < (R + 1) ^ 2) :
    let ps := ((List.range (R + 1)).filter (fun d =>
      decide (2 ≤ d) && (decide (d ≤ 47) || Nat.gcd d (Nat.factorial 47) == 1)))
    let stripe := fun d : ℕ =>
      let S := ((1 <<< (d * (N / d + 2))) - 1) / ((1 <<< d) - 1)
      if L < 2 * d then S <<< (2 * d - L) else S >>> (L % d)
    let composite := ps.foldl (fun a d => a ||| stripe d) (3 >>> L)
    let m := composite ^^^ ((1 <<< (N + 1)) - 1)
    let start : ℕ × (ℕ → ℕ) := (1, fun k => if k = 1 then m else 0)
    let join : ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) :=
      fun a b => (a.1 + b.1, fun k =>
        (List.range (k - 1)).foldl (fun acc i =>
          acc ||| (a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)))
          (a.2 k ||| (b.2 k >>> a.1)))
    let step := fun a (bit : Bool) => if bit then join (join a a) start else join a a
    let v := bits.foldl step start
    ∀ x k : ℕ, x + v.1 ≤ N + 1 → 0 < k →
      ((v.2 k).testBit x = true ↔ k ≤
        ((Finset.Ico (L + x) (L + x + v.1)).filter Nat.Prime).card) := by
  intro ps stripe composite m start join step v x k hx hk
  have hm : ∀ i : ℕ, i ≤ N → (m.testBit i = true ↔ (L + i).Prime) :=
    primes_mask L N R hr
  have hv : (v.2 k).testBit x = true ↔ k ≤
      ((Finset.Ico x (x + v.1)).filter (fun i => (L + i).Prime)).card :=
    build_masks (P := fun i => (L + i).Prime) hm bits x k hx hk
  rw [hv]
  apply iff_of_eq
  apply congrArg (fun b => k ≤ b)
  apply Finset.card_bij (fun i _ => L + i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro i _ j _ he
    omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    refine ⟨t - L, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico, show L + (t - L) = t by omega]
    exact ⟨by omega, ht.2⟩

private theorem cover (L N R w M : ℕ) (bits : List Bool)
    (hr : L + N < (R + 1) ^ 2) (hs : M + w ≤ N + 2)
    (hc :
    let ps := ((List.range (R + 1)).filter (fun d =>
      decide (2 ≤ d) && (decide (d ≤ 47) || Nat.gcd d (Nat.factorial 47) == 1)))
    let stripe := fun d : ℕ =>
      let S := ((1 <<< (d * (N / d + 2))) - 1) / ((1 <<< d) - 1)
      if L < 2 * d then S <<< (2 * d - L) else S >>> (L % d)
    let composite := ps.foldl (fun a d => a ||| stripe d) (3 >>> L)
    let m := composite ^^^ ((1 <<< (N + 1)) - 1)
    let start : ℕ × (ℕ → ℕ) := (1, fun k => if k = 1 then m else 0)
    let join : ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) :=
      fun a b => (a.1 + b.1, fun k =>
        (List.range (k - 1)).foldl (fun acc i =>
          acc ||| (a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)))
          (a.2 k ||| (b.2 k >>> a.1)))
    let step := fun a (bit : Bool) => if bit then join (join a a) start else join a a
    let v := bits.foldl step start
    v.1 = w ∧ v.2 7 % (1 <<< M) = (1 <<< M) - 1) :
    ∀ y : ℕ, L ≤ y → y < L + M →
      7 ≤ ((Finset.Ico y (y + w)).filter Nat.Prime).card := by
  intro y hy hu
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h := window_bits L N R bits hr
  obtain ⟨hw, hc'⟩ := hc
  have hh := h x 7 (by rw [hw]; omega) (by decide)
  rw [hw] at hh
  apply hh.mp
  exact low_bits hc' (by omega)

private theorem six (L N R : ℕ) (bits : List Bool)
    (hr : L + N < (R + 1) ^ 2)
    (hc :
    let ps := ((List.range (R + 1)).filter (fun d =>
      decide (2 ≤ d) && (decide (d ≤ 47) || Nat.gcd d (Nat.factorial 47) == 1)))
    let stripe := fun d : ℕ =>
      let S := ((1 <<< (d * (N / d + 2))) - 1) / ((1 <<< d) - 1)
      if L < 2 * d then S <<< (2 * d - L) else S >>> (L % d)
    let composite := ps.foldl (fun a d => a ||| stripe d) (3 >>> L)
    let m := composite ^^^ ((1 <<< (N + 1)) - 1)
    let start : ℕ × (ℕ → ℕ) := (1, fun k => if k = 1 then m else 0)
    let join : ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) :=
      fun a b => (a.1 + b.1, fun k =>
        (List.range (k - 1)).foldl (fun acc i =>
          acc ||| (a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)))
          (a.2 k ||| (b.2 k >>> a.1)))
    let step := fun a (bit : Bool) => if bit then join (join a a) start else join a a
    let v := bits.foldl step start
    v.1 = N + 1 ∧ (v.2 6).testBit 0 = true ∧ (v.2 7).testBit 0 = false) :
    ((Finset.Ico L (L + (N + 1))).filter Nat.Prime).card = 6 := by
  have h := window_bits L N R bits hr
  obtain ⟨hw, ha, hb⟩ := hc
  have h₆ := h 0 6 (by rw [hw]; omega) (by decide)
  have h₇ := h 0 7 (by rw [hw]; omega) (by decide)
  rw [hw, Nat.add_zero] at h₆ h₇
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge
    (mt h₇.mpr (Bool.eq_false_iff.mp hb)))) (h₆.mp ha)

private theorem short_cover (n B N R : ℕ) (bits : List Bool)
    (hn : 1 ≤ n) (hr : N < (R + 1) ^ 2) (hs : n * (B + 4) ≤ N)
    (hc :
    let L : ℕ := 0
    let ps := ((List.range (R + 1)).filter (fun d =>
      decide (2 ≤ d) && (decide (d ≤ 47) || Nat.gcd d (Nat.factorial 47) == 1)))
    let stripe := fun d : ℕ =>
      let S := ((1 <<< (d * (N / d + 2))) - 1) / ((1 <<< d) - 1)
      if L < 2 * d then S <<< (2 * d - L) else S >>> (L % d)
    let composite := ps.foldl (fun a d => a ||| stripe d) (3 >>> L)
    let m := composite ^^^ ((1 <<< (N + 1)) - 1)
    let start : ℕ × (ℕ → ℕ) := (1, fun k => if k = 1 then m else 0)
    let join : ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) :=
      fun a b => (a.1 + b.1, fun k =>
        (List.range (k - 1)).foldl (fun acc i =>
          acc ||| (a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)))
          (a.2 k ||| (b.2 k >>> a.1)))
    let step := fun a (bit : Bool) => if bit then join (join a a) start else join a a
    let v := bits.foldl step start
    v.1 = 4 * n - 1 ∧ (List.range (B + 1)).all (fun p =>
      !decide (Nat.Prime p) || (v.2 7).testBit (n * p + 1)) = true) :
    ∀ p : ℕ, p.Prime → p ≤ B →
      7 ≤ ((Finset.Ioo (n * p) (n * (p + 4))).filter Nat.Prime).card := by
  intro p hp hb
  have h := window_bits 0 N R bits (by omega)
  obtain ⟨hw, hc'⟩ := hc
  have he : n * p + 1 + (4 * n - 1) = n * (p + 4) := by
    rw [Nat.mul_add, Nat.mul_comm n 4]; omega
  have hx := Nat.mul_le_mul_left n (Nat.add_le_add_right hb 4)
  have hv := h (n * p + 1) 7 (by rw [hw, he]; omega) (by decide)
  rw [Nat.zero_add, hw, he, show n * p + 1 = Order.succ (n * p) by rfl,
    Finset.Ico_succ_left_eq_Ioo] at hv
  apply hv.mp
  have hm := List.all_eq_true.mp hc' p (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  simp only [hp, decide_true, Bool.not_true, Bool.false_or] at hm
  exact hm

private theorem infinite_primes : (Set.ofPred Nat.Prime).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp', hp⟩

private theorem adjacent {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p = 2 ∧ q = 3 ∨ p + 2 = q) :
    ∃ i : ℕ, Nat.nth Nat.Prime i = p ∧ Nat.nth Nat.Prime (i + 1) = q := by
  rcases he with ⟨rfl, rfl⟩ | rfl
  · exact ⟨0, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three⟩
  have h₁ := hp.two_le
  have h₂ := hp.eq_two_or_odd
  have h₃ := hq.eq_two_or_odd
  have hn : ¬ (p + 1).Prime := fun h => by have := h.eq_two_or_odd; omega
  refine ⟨Nat.count Nat.Prime p, Nat.nth_count hp, ?_⟩
  have hh := Nat.nth_count hq
  rw [show p + 2 = (p + 1) + 1 by rfl, Nat.count_succ, Nat.count_succ,
    if_pos hp, if_neg hn, Nat.add_zero] at hh
  exact hh

private theorem witnessed (n p q N R : ℕ) (bits : List Bool)
    (hp : p.Prime) (hq : q.Prime) (he : p = 2 ∧ q = 3 ∨ p + 2 = q)
    (hN : n * p + 1 + (N + 1) = n * q) (hr : n * p + 1 + N < (R + 1) ^ 2)
    (hc :
    let L := n * p + 1
    let ps := ((List.range (R + 1)).filter (fun d =>
      decide (2 ≤ d) && (decide (d ≤ 47) || Nat.gcd d (Nat.factorial 47) == 1)))
    let stripe := fun d : ℕ =>
      let S := ((1 <<< (d * (N / d + 2))) - 1) / ((1 <<< d) - 1)
      if L < 2 * d then S <<< (2 * d - L) else S >>> (L % d)
    let composite := ps.foldl (fun a d => a ||| stripe d) (3 >>> L)
    let m := composite ^^^ ((1 <<< (N + 1)) - 1)
    let start : ℕ × (ℕ → ℕ) := (1, fun k => if k = 1 then m else 0)
    let join : ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) :=
      fun a b => (a.1 + b.1, fun k =>
        (List.range (k - 1)).foldl (fun acc i =>
          acc ||| (a.2 (i + 1) &&& (b.2 (k - 1 - i) >>> a.1)))
          (a.2 k ||| (b.2 k >>> a.1)))
    let step := fun a (bit : Bool) => if bit then join (join a a) start else join a a
    let v := bits.foldl step start
    v.1 = N + 1 ∧ (v.2 6).testBit 0 = true ∧ (v.2 7).testBit 0 = false) :
    ∃ i : ℕ, Nat.nth Nat.Prime i = p ∧
      ((Finset.Ioo (n * Nat.nth Nat.Prime i)
        (n * Nat.nth Nat.Prime (i + 1))).filter Nat.Prime).card = 6 := by
  obtain ⟨i, hi, hi'⟩ := adjacent hp hq he
  refine ⟨i, hi, ?_⟩
  have hv := six _ _ _ bits hr hc
  rw [hN, show n * p + 1 = Order.succ (n * p) by rfl, Finset.Ico_succ_left_eq_Ioo] at hv
  rw [hi, hi']
  exact hv

-- Every prime gap starting after 2 that is not a twin gap has length at least 4.
-- It is enough to bound the height of one six-prime witness and to check all
-- windows of width 4n starting at n times a prime below that height.
private theorem by_height {n B : ℕ}
    (hex : ∃ j : ℕ, Nat.nth Nat.Prime j ≤ B ∧
      ((Finset.Ioo (n * Nat.nth Nat.Prime j)
        (n * Nat.nth Nat.Prime (j + 1))).filter Nat.Prime).card = 6)
    (hwin : ∀ r : ℕ, r.Prime → 2 < r → r ≤ B →
      7 ≤ ((Finset.Ioo (n * r) (n * (r + 4))).filter Nat.Prime).card)
    (i : ℕ) (hleast : IsLeast {k : ℕ |
      ((Finset.Ioo (n * Nat.nth Nat.Prime k)
        (n * Nat.nth Nat.Prime (k + 1))).filter Nat.Prime).card = 6} i) :
    let p := Nat.nth Nat.Prime i
    p = 2 ∨ (p.Prime ∧ (p + 2).Prime) := by
  intro p
  let q := Nat.nth Nat.Prime (i + 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite infinite_primes i
  have hq : q.Prime := Nat.nth_mem_of_infinite infinite_primes (i + 1)
  by_cases ht : p = 2
  · exact .inl ht
  refine .inr ⟨hp, ?_⟩
  by_contra hbad
  have hm := Nat.nth_strictMono infinite_primes
  have hpq : p < q := hm (Nat.lt_succ_self _)
  have hg : p + 4 ≤ q := by
    have hn : p + 2 ≠ q := fun h => hbad (h.symm ▸ hq)
    have hp2 := hp.two_le
    have hpo := hp.eq_two_or_odd
    have hqo := hq.eq_two_or_odd
    omega
  obtain ⟨j, hj, h6⟩ := hex
  have hij : i ≤ j := hleast.2 h6
  have hB : p ≤ B := (hm.monotone hij).trans hj
  have hw := hwin p hp (lt_of_le_of_ne hp.two_le (Ne.symm ht)) hB
  have hl : ((Finset.Ioo (n * p) (n * q)).filter Nat.Prime).card = 6 := hleast.1
  have hf : (Finset.Ioo (n * p) (n * (p + 4))).filter Nat.Prime ⊆
      (Finset.Ioo (n * p) (n * q)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioo_subset_Ioo le_rfl (Nat.mul_le_mul_left n hg))
  have := Finset.card_le_card hf
  omega

private theorem via_band {n B w M : ℕ}
    (hw : w + 1 ≤ 4 * n) (hb : n * B + 1 < M)
    (hd : ∀ y : ℕ, y < M → 7 ≤ ((Finset.Ico y (y + w)).filter Nat.Prime).card) :
    ∀ r : ℕ, r.Prime → 2 < r → r ≤ B →
      7 ≤ ((Finset.Ioo (n * r) (n * (r + 4))).filter Nat.Prime).card := by
  intro r _ _ h
  have hx : n * r + 1 < M :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left n h) 1) hb
  refine (hd _ hx).trans (Finset.card_le_card ?_)
  apply Finset.filter_subset_filter
  intro x hh
  rw [Finset.mem_Ico] at hh
  rw [Finset.mem_Ioo, Nat.mul_add, Nat.mul_comm n 4]
  omega

private theorem one_term {n B : ℕ}
    (hwit : ∃ i : ℕ, Nat.nth Nat.Prime i = B ∧
      ((Finset.Ioo (n * Nat.nth Nat.Prime i)
        (n * Nat.nth Nat.Prime (i + 1))).filter Nat.Prime).card = 6)
    (hwin : ∀ r : ℕ, r.Prime → 2 < r → r ≤ B →
      7 ≤ ((Finset.Ioo (n * r) (n * (r + 4))).filter Nat.Prime).card) :
    (∃ j : ℕ, IsLeast {k : ℕ | ((Finset.Ioo (n * Nat.nth Nat.Prime k)
        (n * Nat.nth Nat.Prime (k + 1))).filter Nat.Prime).card = 6} j) ∧
    ∀ i : ℕ, IsLeast {k : ℕ | ((Finset.Ioo (n * Nat.nth Nat.Prime k)
        (n * Nat.nth Nat.Prime (k + 1))).filter Nat.Prime).card = 6} i →
      let p := Nat.nth Nat.Prime i
      p = 2 ∨ (p.Prime ∧ (p + 2).Prime) := by
  obtain ⟨i, he, hi⟩ := hwit
  refine ⟨?_, by_height (B := B) ⟨i, he.le, hi⟩ hwin⟩
  let S : Set ℕ := {k : ℕ | ((Finset.Ioo (n * Nat.nth Nat.Prime k)
      (n * Nat.nth Nat.Prime (k + 1))).filter Nat.Prime).card = 6}
  exact ⟨sInf S, Nat.sInf_mem (s := S) ⟨i, hi⟩, fun _ hx => Nat.sInf_le hx⟩

-- The table contains a six-prime witness on every row. In this range an
-- actual least witness exists, with no infinite-prime-pairs assumption.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem through_100 (n : ℕ) (hn : 12 ≤ n) (hu : n ≤ 100) :
    (∃ j : ℕ, IsLeast {k : ℕ | ((Finset.Ioo (n * Nat.nth Nat.Prime k)
        (n * Nat.nth Nat.Prime (k + 1))).filter Nat.Prime).card = 6} j) ∧
    ∀ i : ℕ, IsLeast {k : ℕ | ((Finset.Ioo (n * Nat.nth Nat.Prime k)
        (n * Nat.nth Nat.Prime (k + 1))).filter Nat.Prime).card = 6} i →
      let p := Nat.nth Nat.Prime i
      p = 2 ∨ (p.Prime ∧ (p + 2).Prime) := by
  have dense12at0 : ∀ y : ℕ, 0 ≤ y → y < 178 →
      7 ≤ ((Finset.Ico y (y + 47)).filter Nat.Prime).card :=
    cover 0 223 14 47 178
      [false, true, true, true, true] (by decide) (by decide) (by decide +kernel)

  have dense12 : ∀ y : ℕ, y < 178 →
      7 ≤ ((Finset.Ico y (y + 47)).filter Nat.Prime).card := by
    intro y hy
    exact dense12at0 y (by omega) hy

  have dense17at0 : ∀ y : ℕ, 0 ≤ y → y < 1182 →
      7 ≤ ((Finset.Ico y (y + 67)).filter Nat.Prime).card :=
    cover 0 1247 35 67 1182
      [false, false, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense17 : ∀ y : ℕ, y < 1182 →
      7 ≤ ((Finset.Ico y (y + 67)).filter Nat.Prime).card := by
    intro y hy
    exact dense17at0 y (by omega) hy

  have narrow21 : ∀ p : ℕ, p.Prime → p ≤ 107 →
      7 ≤ ((Finset.Ioo (21 * p) (21 * (p + 4))).filter Nat.Prime).card :=
    short_cover 21 107 2331 48 [false, true, false, false, true, true]
      (by decide) (by decide) (by decide) (by decide +kernel)

  have dense22at0 : ∀ y : ℕ, 0 ≤ y → y < 669 →
      7 ≤ ((Finset.Ico y (y + 87)).filter Nat.Prime).card :=
    cover 0 754 27 87 669
      [false, true, false, true, true, true] (by decide) (by decide) (by decide +kernel)

  have dense22 : ∀ y : ℕ, y < 669 →
      7 ≤ ((Finset.Ico y (y + 87)).filter Nat.Prime).card := by
    intro y hy
    exact dense22at0 y (by omega) hy

  have narrow24 : ∀ p : ℕ, p.Prime → p ≤ 71 →
      7 ≤ ((Finset.Ioo (24 * p) (24 * (p + 4))).filter Nat.Prime).card :=
    short_cover 24 71 1800 42 [false, true, true, true, true, true]
      (by decide) (by decide) (by decide) (by decide +kernel)

  have dense25at0 : ∀ y : ℕ, 0 ≤ y → y < 54 →
      7 ≤ ((Finset.Ico y (y + 99)).filter Nat.Prime).card :=
    cover 0 151 12 99 54
      [true, false, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense25 : ∀ y : ℕ, y < 54 →
      7 ≤ ((Finset.Ico y (y + 99)).filter Nat.Prime).card := by
    intro y hy
    exact dense25at0 y (by omega) hy

  have dense27at0 : ∀ y : ℕ, 0 ≤ y → y < 8845 →
      7 ≤ ((Finset.Ico y (y + 107)).filter Nat.Prime).card :=
    cover 0 8950 94 107 8845
      [true, false, true, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense27 : ∀ y : ℕ, y < 8845 →
      7 ≤ ((Finset.Ico y (y + 107)).filter Nat.Prime).card := by
    intro y hy
    exact dense27at0 y (by omega) hy

  have dense38at0 : ∀ y : ℕ, 0 ≤ y → y < 50646 →
      7 ≤ ((Finset.Ico y (y + 151)).filter Nat.Prime).card :=
    cover 0 50795 225 151 50646
      [false, false, true, false, true, true, true] (by decide) (by decide) (by decide +kernel)

  have dense38 : ∀ y : ℕ, y < 50646 →
      7 ≤ ((Finset.Ico y (y + 151)).filter Nat.Prime).card := by
    intro y hy
    exact dense38at0 y (by omega) hy

  have dense48at0 : ∀ y : ℕ, 0 ≤ y → y < 191344 →
      7 ≤ ((Finset.Ico y (y + 191)).filter Nat.Prime).card :=
    cover 0 191533 437 191 191344
      [false, true, true, true, true, true, true] (by decide) (by decide) (by decide +kernel)

  have dense48 : ∀ y : ℕ, y < 191344 →
      7 ≤ ((Finset.Ico y (y + 191)).filter Nat.Prime).card := by
    intro y hy
    exact dense48at0 y (by omega) hy

  have dense59at0 : ∀ y : ℕ, 0 ≤ y → y < 450000 →
      7 ≤ ((Finset.Ico y (y + 235)).filter Nat.Prime).card :=
    cover 0 450233 670 235 450000
      [true, true, false, true, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense59at450000 : ∀ y : ℕ, 450000 ≤ y → y < 573574 →
      7 ≤ ((Finset.Ico y (y + 235)).filter Nat.Prime).card :=
    cover 450000 123807 757 235 123574
      [true, true, false, true, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense59 : ∀ y : ℕ, y < 573574 →
      7 ≤ ((Finset.Ico y (y + 235)).filter Nat.Prime).card := by
    intro y hy
    by_cases h0 : y < 450000
    · exact dense59at0 y (by omega) h0
    exact dense59at450000 y (by omega) hy

  have dense77at0 : ∀ y : ℕ, 0 ≤ y → y < 450000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 0 450305 671 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at450000 : ∀ y : ℕ, 450000 ≤ y → y < 900000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 450000 450305 948 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at900000 : ∀ y : ℕ, 900000 ≤ y → y < 1350000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 900000 450305 1162 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at1350000 : ∀ y : ℕ, 1350000 ≤ y → y < 1800000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 1350000 450305 1341 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at1800000 : ∀ y : ℕ, 1800000 ≤ y → y < 2250000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 1800000 450305 1500 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at2250000 : ∀ y : ℕ, 2250000 ≤ y → y < 2700000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 2250000 450305 1643 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at2700000 : ∀ y : ℕ, 2700000 ≤ y → y < 3150000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 2700000 450305 1774 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at3150000 : ∀ y : ℕ, 3150000 ≤ y → y < 3600000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 3150000 450305 1897 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at3600000 : ∀ y : ℕ, 3600000 ≤ y → y < 4050000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 3600000 450305 2012 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at4050000 : ∀ y : ℕ, 4050000 ≤ y → y < 4500000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 4050000 450305 2121 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at4500000 : ∀ y : ℕ, 4500000 ≤ y → y < 4950000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 4500000 450305 2224 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at4950000 : ∀ y : ℕ, 4950000 ≤ y → y < 5400000 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 4950000 450305 2323 307 450000
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77at5400000 : ∀ y : ℕ, 5400000 ≤ y → y < 5845102 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card :=
    cover 5400000 445407 2417 307 445102
      [false, false, true, true, false, false, true, true] (by decide) (by decide) (by decide +kernel)

  have dense77 : ∀ y : ℕ, y < 5845102 →
      7 ≤ ((Finset.Ico y (y + 307)).filter Nat.Prime).card := by
    intro y hy
    by_cases h0 : y < 450000
    · exact dense77at0 y (by omega) h0
    by_cases h1 : y < 900000
    · exact dense77at450000 y (by omega) h1
    by_cases h2 : y < 1350000
    · exact dense77at900000 y (by omega) h2
    by_cases h3 : y < 1800000
    · exact dense77at1350000 y (by omega) h3
    by_cases h4 : y < 2250000
    · exact dense77at1800000 y (by omega) h4
    by_cases h5 : y < 2700000
    · exact dense77at2250000 y (by omega) h5
    by_cases h6 : y < 3150000
    · exact dense77at2700000 y (by omega) h6
    by_cases h7 : y < 3600000
    · exact dense77at3150000 y (by omega) h7
    by_cases h8 : y < 4050000
    · exact dense77at3600000 y (by omega) h8
    by_cases h9 : y < 4500000
    · exact dense77at4050000 y (by omega) h9
    by_cases h10 : y < 4950000
    · exact dense77at4500000 y (by omega) h10
    by_cases h11 : y < 5400000
    · exact dense77at4950000 y (by omega) h11
    exact dense77at5400000 y (by omega) hy

  interval_cases n
  · exact one_term
      (witnessed 12 3 5 22 7 [false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 47) (M := 178) (by decide) (by decide) dense12)
  · exact one_term
      (witnessed 13 3 5 24 8 [true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 47) (M := 178) (by decide) (by decide) dense12)
  · exact one_term
      (witnessed 14 3 5 26 8 [true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 47) (M := 178) (by decide) (by decide) dense12)
  · exact one_term
      (witnessed 15 5 7 28 10 [true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 47) (M := 178) (by decide) (by decide) dense12)
  · exact one_term
      (witnessed 16 11 13 30 14 [true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 47) (M := 178) (by decide) (by decide) dense12)
  · exact one_term
      (witnessed 17 59 61 32 32 [false, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 67) (M := 1182) (by decide) (by decide) dense17)
  · exact one_term
      (witnessed 18 5 7 34 11 [false, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 67) (M := 1182) (by decide) (by decide) dense17)
  · exact one_term
      (witnessed 19 17 19 36 18 [false, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 67) (M := 1182) (by decide) (by decide) dense17)
  · exact one_term
      (witnessed 20 59 61 38 34 [false, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 67) (M := 1182) (by decide) (by decide) dense17)
  · exact one_term
      (witnessed 21 107 109 40 47 [false, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (fun r hr _ h => narrow21 r hr h)
  · exact one_term
      (witnessed 22 17 19 42 20 [false, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 87) (M := 669) (by decide) (by decide) dense22)
  · exact one_term
      (witnessed 23 29 31 44 26 [false, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 87) (M := 669) (by decide) (by decide) dense22)
  · exact one_term
      (witnessed 24 71 73 46 41 [false, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (fun r hr _ h => narrow24 r hr h)
  · exact one_term
      (witnessed 25 2 3 23 8 [true, false, false, false]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 99) (M := 54) (by decide) (by decide) dense25)
  · exact one_term
      (witnessed 26 2 3 24 8 [true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 99) (M := 54) (by decide) (by decide) dense25)
  · exact one_term
      (witnessed 27 2 3 25 8 [true, false, true, false]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 28 239 241 54 82 [true, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 29 101 103 56 54 [true, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 30 191 193 58 76 [true, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 31 2 3 29 9 [true, true, true, false]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 32 2 3 30 9 [true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 33 41 43 64 37 [false, false, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 34 227 229 66 88 [false, false, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 35 137 139 68 69 [false, false, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 36 179 181 70 80 [false, false, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 37 239 241 72 94 [false, false, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 107) (M := 8845) (by decide) (by decide) dense27)
  · exact one_term
      (witnessed 38 419 421 74 126 [false, false, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 39 281 283 76 105 [false, false, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 40 149 151 78 77 [false, false, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 41 179 181 80 86 [false, true, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 42 227 229 82 98 [false, true, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 43 137 139 84 77 [false, true, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 44 1151 1153 86 225 [false, true, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 45 239 241 88 104 [false, true, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 46 347 349 90 126 [false, true, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 47 809 811 92 195 [false, true, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 151) (M := 50646) (by decide) (by decide) dense38)
  · exact one_term
      (witnessed 48 569 571 94 165 [false, true, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 49 1091 1093 96 231 [true, false, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 50 1289 1291 98 254 [true, false, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 51 1427 1429 100 269 [true, false, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 52 191 193 102 100 [true, false, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 53 827 829 104 209 [true, false, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 54 1697 1699 106 302 [true, false, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 55 1721 1723 108 307 [true, false, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 56 1049 1051 110 242 [true, false, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 57 1049 1051 112 244 [true, true, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 58 3299 3301 114 437 [true, true, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 191) (M := 191344) (by decide) (by decide) dense48)
  · exact one_term
      (witnessed 59 2111 2113 116 353 [true, true, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 60 1877 1879 118 335 [true, true, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 61 2729 2731 120 408 [true, true, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 62 2111 2113 122 361 [true, true, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 63 2237 2239 124 375 [true, true, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 64 3359 3361 126 463 [true, true, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 65 4127 4129 128 518 [false, false, false, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 66 1301 1303 130 293 [false, false, false, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 67 1091 1093 132 270 [false, false, false, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 68 4019 4021 134 522 [false, false, false, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 69 3581 3583 136 497 [false, false, false, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 70 4721 4723 138 574 [false, false, false, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 71 4787 4789 140 583 [false, false, false, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 72 2657 2659 142 437 [false, false, false, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 73 4049 4051 144 543 [false, false, true, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 74 4799 4801 146 596 [false, false, true, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 75 3467 3469 148 510 [false, false, true, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 76 7547 7549 150 757 [false, false, true, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 235) (M := 573574) (by decide) (by decide) dense59)
  · exact one_term
      (witnessed 77 20147 20149 152 1245 [false, false, true, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 78 11171 11173 154 933 [false, false, true, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 79 5231 5233 156 642 [false, false, true, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 80 8819 8821 158 840 [false, false, true, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 81 7457 7459 160 777 [false, true, false, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 82 20147 20149 162 1285 [false, true, false, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 83 7547 7549 164 791 [false, true, false, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 84 23831 23833 166 1414 [false, true, false, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 85 10709 10711 168 954 [false, true, false, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 86 21587 21589 170 1362 [false, true, false, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 87 11549 11551 172 1002 [false, true, false, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 88 18911 18913 174 1290 [false, true, false, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 89 27749 27751 176 1571 [false, true, true, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 90 14867 14869 178 1156 [false, true, true, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 91 27239 27241 180 1574 [false, true, true, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 92 55439 55441 182 2258 [false, true, true, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 93 8429 8431 184 885 [false, true, true, true, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 94 30389 30391 186 1690 [false, true, true, true, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 95 41957 41959 188 1996 [false, true, true, true, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 96 22157 22159 190 1458 [false, true, true, true, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 97 19139 19141 192 1362 [true, false, false, false, false, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 98 10529 10531 194 1015 [true, false, false, false, false, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 99 13709 13711 196 1165 [true, false, false, false, true, false, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)
  · exact one_term
      (witnessed 100 58451 58453 198 2417 [true, false, false, false, true, true, true]
        (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (via_band (w := 307) (M := 5845102) (by decide) (by decide) dense77)

-- A height estimate only in the case where there is already some witness.
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} →
    ∀ n : ℕ, 100 < n →
      (∃ i : ℕ, ((Finset.Ioo (n * Nat.nth Nat.Prime i)
        (n * Nat.nth Nat.Prime (i + 1))).filter Nat.Prime).card = 6) →
      ∃ j : ℕ, Nat.nth Nat.Prime j ≤ 2 ^ Nat.sqrt (5 * n) / (2 * Nat.sqrt n) ∧
        ((Finset.Ioo (n * Nat.nth Nat.Prime j)
          (n * Nat.nth Nat.Prime (j + 1))).filter Nat.Prime).card = 6

-- This fixed-length interval estimate involves no least index or twin condition.
def H2 : Prop :=
  ∀ n p : ℕ, 100 < n → p.Prime → 2 < p → p ≤ 2 ^ Nat.sqrt (5 * n) / (2 * Nat.sqrt n) →
    7 ≤ ((Finset.Ioo (n * p) (n * (p + 4))).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198319.main := by
  intro h₁ h₂ ht n i hn hi
  by_cases hu : n ≤ 100
  · exact (through_100 n (by omega) hu).2 i hi
  have h := Nat.lt_of_not_ge hu
  exact by_height (h₁ ht n h ⟨i, hi.1⟩) (fun p => h₂ n p h) i hi

end OMA.R_oeis_a198319_R2
