import OMAStatements.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
import Mathlib
-- Credit: @Qwert-ly

/-!
# A spatial tail criterion for the fixed walk

Let D(n) be the maximum over dyadic radii 2^j of 4^j times the total
probability outside that radius (boundary included) through time 2^n.
Then D(n) ≤ 2^n M₂(2^n) ≤ 4(n+1) D(n). A one-sided comparison along
multiples suffices for convergence of log D(n)/n. Two independent tests
on unbounded sets of windows exclude the endpoint exponents. The converse
is proved in `necessary`, so this criterion loses no cases.

The separate resonance calculation proves quantitative prefix estimates
at i for this very word. No comparison between a single spectral parameter
and a time-averaged probability is assumed in that calculation.
-/

namespace OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R4

open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Filter Finset
open scoped Topology

noncomputable section

/-! The orbit, including the parity constraint and conservation of probability. -/

private lemma step (t : ℕ) : stateAt (t+1) = walkStep (stateAt t) := by
  unfold stateAt
  rw [Function.iterate_succ_apply']

private lemma real_orbit (t : ℕ) (x : ℤ) :
    (stateAt t x).1.im = 0 ∧ (stateAt t x).2.im = 0 := by
  induction t generalizing x with
  | zero => simp [stateAt, initState]; split <;> simp
  | succ t ih =>
    rw [step]
    simp only [walkStep, Complex.add_im, Complex.mul_im, (ih (x-1)).1, (ih (x-1)).2,
      (ih (x+1)).1, (ih (x+1)).2, coinU, coinV]
    split_ifs <;> norm_num

private lemma outside (t : ℕ) (x : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ x % 2 ≠ (t : ℤ) % 2) :
    stateAt t x = (0, 0) := by
  induction t generalizing x with
  | zero => simp [stateAt, initState, show x ≠ 0 by omega]
  | succ t ih =>
    rw [step]
    simp [walkStep, ih (x-1) (by omega), ih (x+1) (by omega)]

private def cone (t : ℕ) := Icc (-(t : ℤ)) (t : ℤ)

private lemma off (t : ℕ) (x : ℤ) (hx : x ∉ cone t) : stateAt t x = (0, 0) := by
  simp only [cone, mem_Icc] at hx
  exact outside t x (by omega)

private lemma prob_nn (t : ℕ) (x : ℤ) : 0 ≤ probAt t x :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private lemma coin_norm (x : ℤ) (a b : ℂ) :
    Complex.normSq (coinU x * a + coinV x * b) +
    Complex.normSq (-coinV x * a + coinU x * b) =
    Complex.normSq a + Complex.normSq b := by
  unfold coinU coinV
  split <;> simp only [Complex.normSq_apply] <;> norm_num [Complex.mul_re, Complex.mul_im] <;> ring

private lemma mass (t : ℕ) : ∑' x : ℤ, probAt t x = 1 := by
  induction t with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [probAt, stateAt, initState]
    · intro x hx
      simp [probAt, stateAt, initState, hx]
  | succ t ih =>
    let a := fun x => Complex.normSq (stateAt (t+1) x).1
    let b := fun x => Complex.normSq (stateAt (t+1) x).2
    have ha : Summable a := summable_of_ne_finset_zero (s := cone (t+1))
      fun x hx => by simp [a, off _ _ hx]
    have hb : Summable b := summable_of_ne_finset_zero (s := cone (t+1))
      fun x hx => by simp [b, off _ _ hx]
    let r := Equiv.addRight (1 : ℤ)
    let l := Equiv.addRight (-1 : ℤ)
    change ∑' x, (a x + b x) = 1
    rw [ha.tsum_add hb, ← r.tsum_eq a, ← l.tsum_eq b]
    change (∑' x, (a ∘ r) x) + (∑' x, (b ∘ l) x) = 1
    rw [← (ha.comp_injective r.injective).tsum_add (hb.comp_injective l.injective), ← ih]
    apply tsum_congr
    intro x
    simpa [a, b, r, l, step, walkStep, probAt] using
      coin_norm x (stateAt t x).1 (stateAt t x).2

/-! Sharp deterministic envelopes for the cumulative moment. -/

private def instant (t : ℕ) := ∑' x : ℤ, (x : ℝ)^2 * probAt t x
private def total (T : ℕ) := ∑ t ∈ Icc 1 T, instant t

private lemma in_cone (t : ℕ) (w : ℤ → ℝ) :
    ∑' x, w x * probAt t x = ∑ x ∈ cone t, w x * probAt t x :=
  tsum_eq_sum fun x hx => by simp [probAt, off _ _ hx]

private lemma mass_cone (t : ℕ) : ∑ x ∈ cone t, probAt t x = 1 := by
  simpa using (in_cone t (fun _ => 1)).symm.trans (by simpa using mass t :
    (∑' x, (1 : ℝ) * probAt t x) = 1)

private lemma instant_bounds (t : ℕ) : ((t % 2 : ℕ) : ℝ) ≤ instant t ∧
    instant t ≤ (t : ℝ)^2 := by
  unfold instant
  rw [in_cone]
  constructor
  · calc
      _ = ∑ x ∈ cone t, ((t % 2 : ℕ) : ℝ) * probAt t x := by
        rw [← mul_sum, mass_cone, mul_one]
      _ ≤ _ := by
        refine sum_le_sum fun x _ => ?_
        by_cases hp : x % 2 = (t : ℤ) % 2
        · apply mul_le_mul_of_nonneg_right _ (prob_nn _ _)
          by_cases hz : x = 0
          · rw [show t % 2 = 0 by omega]
            simp [sq_nonneg]
          have h : (t % 2 : ℕ) ≤ x^2 := by
            have hx : 1 ≤ x^2 := by
              rcases lt_or_gt_of_ne hz with h | h
              · nlinarith [show x ≤ -1 by omega]
              · nlinarith [show 1 ≤ x by omega]
            omega
          simpa only [Int.cast_natCast, Int.cast_pow] using (Int.cast_le (R := ℝ)).mpr h
        · simp [probAt, outside t x (by omega)]
  · calc
      _ ≤ ∑ x ∈ cone t, (t : ℝ)^2 * probAt t x := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (prob_nn _ _)
        obtain ⟨ha, hb⟩ := mem_Icc.mp hx
        have h : x^2 ≤ (t : ℤ)^2 := by nlinarith
        exact_mod_cast h
      _ = _ := by rw [← mul_sum, mass_cone, mul_one]

private lemma total_mono : Monotone total := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hab)
    fun t _ _ => le_trans (by positivity) (instant_bounds t).1

private lemma total_bounds (T : ℕ) :
    (T : ℝ) + ((T % 2 : ℕ) : ℝ) ≤ 2 * total T ∧
    6 * total T ≤ T * ((T : ℝ)+1) * (2*T+1) := by
  induction T with
  | zero => simp [total]
  | succ T ih =>
    have e : total (T+1) = total T + instant (T+1) := by
      unfold total
      rw [sum_Icc_succ_top (by omega : 1 ≤ T+1)]
    have p : ((T % 2 : ℕ) : ℝ) + (((T+1) % 2 : ℕ) : ℝ) = 1 := by
      exact_mod_cast (show T % 2 + (T+1) % 2 = 1 by omega)
    rw [e]
    have h := instant_bounds (T+1)
    simp only [Nat.cast_add, Nat.cast_one] at h ⊢
    constructor
    · linarith [ih.1, h.1]
    · linarith [ih.2, h.2]

private lemma total_pos {T : ℕ} (h : 0 < T) : 0 < total T := by
  have : 0 < (T : ℝ) := by exact_mod_cast h
  linarith [(total_bounds T).1, Nat.cast_nonneg (α := ℝ) (T % 2)]

private lemma moment_eq (T : ℕ) : moment2 T = total T / T := by
  change 1 / (T : ℝ) * total T = _
  ring

private lemma moment_bounds {T : ℕ} (h : 0 < T) :
    1 / 2 ≤ moment2 T ∧ moment2 T ≤ ((T : ℝ)+1) * (2*T+1) / 6 := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast h
  rw [moment_eq, le_div_iff₀ ht, div_le_iff₀ ht]
  constructor
  · linarith [(total_bounds T).1, Nat.cast_nonneg (α := ℝ) (T % 2)]
  · linarith [(total_bounds T).2]

/-! The actual half-line word and its substitution. The strict floor
inequality here matters because the initial phase at site zero is exceptional. -/

private lemma golden : 1/2 < alpha ∧ alpha < 1 ∧ alpha^2 + alpha = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  unfold alpha
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private lemma strict_floor {x : ℤ} (hx : x ≠ 0) :
    (⌊(x:ℝ) * alpha⌋ : ℝ) < x * alpha := by
  have hs : Irrational (Real.sqrt 5) := by
    simpa using (by decide : Nat.Prime 5).irrational_sqrt
  have ha : Irrational alpha := by
    simpa [alpha] using (hs.sub_intCast 1).div_natCast (by decide : (2:ℕ) ≠ 0)
  exact (Int.floor_le _).lt_of_ne ((ha.intCast_mul hx).ne_int _).symm

private def start (x : ℤ) := x + ⌊(x:ℝ) * alpha⌋

private lemma digit {x : ℤ} (hx : 0 < x) : fibWord x = 0 ∨ fibWord x = 1 := by
  have a := strict_floor hx.ne'
  have b := Int.lt_floor_add_one ((x:ℝ)*alpha)
  have c := Int.floor_le (((x+1:ℤ):ℝ)*alpha)
  have d := Int.lt_floor_add_one (((x+1:ℤ):ℝ)*alpha)
  have e : ((x+1:ℤ):ℝ)*alpha = x*alpha + alpha := by push_cast; ring
  have lo : (-1:ℝ) < fibWord x := by
    unfold fibWord
    rw [Int.cast_sub]
    linarith [golden.1]
  have hi : (fibWord x:ℝ) < 2 := by
    unfold fibWord
    rw [Int.cast_sub]
    linarith [golden.2.1]
  have hl : -1 < fibWord x := by exact_mod_cast lo
  have hu : fibWord x < 2 := by exact_mod_cast hi
  omega

private lemma start_digits {x : ℤ} (hx : 0 < x) :
    fibWord (start x) = 1 ∧ (fibWord x = 1 → fibWord (start x + 1) = 0) := by
  let r := x * alpha - ⌊(x:ℝ) * alpha⌋
  have hr : 0 < r := sub_pos.mpr (strict_floor hx.ne')
  have hr' : r < 1 := by dsimp only [r]; linarith [Int.lt_floor_add_one ((x:ℝ)*alpha)]
  have ha : 0 < alpha := by linarith [golden.1]
  have hab := golden.2.1
  have he : (start x:ℝ)*alpha = x - alpha*r := by
    unfold start
    rw [Int.cast_add]
    dsimp only [r]
    linarith [congrArg (fun z => (x:ℝ)*z) golden.2.2]
  have h0 : ⌊(start x:ℝ)*alpha⌋ = x-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> nlinarith
  have h1 : ⌊((start x+1:ℤ):ℝ)*alpha⌋ = x := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> nlinarith
  constructor
  · unfold fibWord
    rw [h0, h1]
    omega
  intro hd
  have hr2 : 1 < r + alpha := by
    have ht := strict_floor (show x+1 ≠ 0 by omega)
    unfold fibWord at hd
    rw [show ⌊((x+1:ℤ):ℝ)*alpha⌋ = ⌊(x:ℝ)*alpha⌋+1 by omega] at ht
    push_cast at ht
    dsimp only [r]
    linarith
  have h2 : ⌊((start x+1+1:ℤ):ℝ)*alpha⌋ = x := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> nlinarith [golden.2.2]
  unfold fibWord
  rw [h2, h1, sub_self]

private def reads : ℤ → List ℤ → Prop
  | _, [] => True
  | i, d :: w => fibWord i = d ∧ reads (i+1) w

private def substLetter (d : ℤ) : List ℤ := if d = 0 then [1] else [1,0]

private lemma reads_subst {w : List ℤ} {i : ℤ} (hi : 0 < i) (h : reads i w) :
    reads (start i) (w.flatMap substLetter) := by
  induction w generalizing i with
  | nil => trivial
  | cons d w ih =>
    obtain ⟨rfl, hw⟩ := h
    have ht := ih (by omega) hw
    have he : start (i+1) = start i + 1 + fibWord i := by unfold start fibWord; omega
    rw [he] at ht
    obtain ⟨ha, hb⟩ := start_digits hi
    rcases digit hi with hd | hd
    · simpa [List.flatMap_cons, substLetter, reads, hd, ha] using ht
    · simpa [List.flatMap_cons, substLetter, reads, hd, ha, hb hd] using ht

private def word : ℕ → List ℤ
  | 0 => [0]
  | 1 => [1]
  | n+2 => word (n+1) ++ word n

private lemma word_next (n : ℕ) : word (n+2) = word (n+1) ++ word n := by rw [word]

private lemma subst_word (n : ℕ) : (word n).flatMap substLetter = word (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    rw [word_next n, List.flatMap_append, h₁, h₀, ← word_next (n+1)]

private lemma fib_prefix (n : ℕ) : reads 1 (word (n+1)) := by
  have hs : start 1 = 1 := by
    have hz : ⌊alpha⌋ = 0 := Int.floor_eq_iff.mpr (by
      push_cast
      constructor <;> linarith [golden.1, golden.2.1])
    simp [start, hz]
  induction n with
  | zero =>
    have hd := (start_digits (by decide : (0:ℤ) < 1)).1
    rw [hs] at hd
    exact ⟨hd, trivial⟩
  | succ n ih =>
    have h := reads_subst (by decide) ih
    rwa [hs, subst_word] at h

/-! Resonance at i. In the basis (1,i), (1,-i), each transfer swaps
the lines. The two gains below are squared amplitude multipliers. A block
also records the sums of these gains over all proper prefixes, including
the empty prefix. These are the two diagonal entries of the prefix Gram
matrix in the normalized basis. -/

private def transfer (x : ℤ) (z : ℂ) (a b : ℂ) : ℂ × ℂ :=
  ((z⁻¹*a + coinV x*b) / coinU x, (coinV x*a + z*b) / coinU x)

private lemma elimination (x : ℤ) {z a b c d : ℂ} (hz : z ≠ 0)
    (hr : z*c = coinU x*a + coinV x*d)
    (hl : z*b = -coinV x*a + coinU x*d) :
    transfer x z a b = (c,d) := by
  have hu : coinU x ≠ 0 := by unfold coinU; split <;> norm_num
  have he : coinU x ^ 2 + coinV x ^ 2 = 1 := by
    unfold coinU coinV
    split <;> norm_num
  unfold transfer
  apply Prod.ext
  · dsimp
    apply (div_eq_iff hu).mpr
    field_simp
    linear_combination -coinU x * hr + coinV x * hl - a * he
  · dsimp
    apply (div_eq_iff hu).mpr
    linear_combination hl

private def factor (d : ℤ) : ℝ := if d = 0 then 3 else 3/2

private lemma resonant_letter (x : ℤ) :
    let r : ℂ := factor (fibWord x)
    transfer x Complex.I 1 Complex.I = (-Complex.I * r⁻¹, -r⁻¹) ∧
    transfer x Complex.I 1 (-Complex.I) = (-Complex.I * r, r) := by
  dsimp [transfer, coinU, coinV, factor]
  split <;> norm_num [Complex.I_mul_I] <;> constructor <;> ring

private structure Block where
  swap : Bool
  p : ℝ
  q : ℝ
  a : ℝ
  b : ℝ

private def joinBlocks (u v : Block) : Block :=
  if u.swap then
    ⟨!v.swap, u.p*v.q, u.q*v.p, u.a+u.p*v.b, u.b+u.q*v.a⟩
  else
    ⟨v.swap, u.p*v.p, u.q*v.q, u.a+u.p*v.a, u.b+u.q*v.b⟩

private lemma join_assoc (u v w : Block) :
    joinBlocks (joinBlocks u v) w = joinBlocks u (joinBlocks v w) := by
  cases hu : u.swap <;> cases hv : v.swap <;>
    simp [joinBlocks, hu, hv, mul_add, mul_assoc, add_assoc]

private def block : List ℤ → Block
  | [] => ⟨false, 1, 1, 0, 0⟩
  | d :: w => joinBlocks ⟨true, (factor d)⁻¹^2, (factor d)^2, 1, 1⟩ (block w)

private lemma block_append (w v : List ℤ) :
    block (w ++ v) = joinBlocks (block w) (block v) := by
  induction w with
  | nil => simp [block, joinBlocks]
  | cons d w ih => rw [List.cons_append, block, block, ih, join_assoc]

private def pair (n : ℕ) := (block (word (n+1)), block (word n))
private def advance (v : Block × Block) := (joinBlocks v.1 v.2, v.1)

private lemma pair_step (n : ℕ) : pair (n+1) = advance (pair n) := by
  unfold pair advance
  rw [word_next n, block_append]

private def phase (a b c d : ℝ) : Block × Block :=
  (⟨true, 4/9, 9/4, a, b⟩, ⟨true, 1/9, 9, c, d⟩)

private lemma six_steps (a b c d : ℝ) :
    advance (advance (advance (advance (advance (advance (phase a b c d)))))) =
    phase ((1089*a + 420*b + 900*c + 100*d)/144)
      ((8505*a + 3924*b + 8100*c + 900*d)/144)
      ((900*a + 400*b + 864*c + 80*d)/144)
      ((2025*a + 900*b + 1620*c + 324*d)/144) := by
  norm_num [advance, phase, joinBlocks]
  all_goals repeat' apply And.intro
  all_goals ring

/-- The positive comparison vector (4,36,4,9) gives rational bounds
without adjoining the Perron eigenvalue. -/
private lemma gram_cycle (k : ℕ) :
    ∃ a b c d : ℝ, pair (6*k) = phase a b c d ∧
      4 * 38^k ≤ 36*a ∧ 36 * 38^k ≤ 36*b ∧ 4 * 38^k ≤ 36*c ∧ 9 * 38^k ≤ 36*d ∧
      a ≤ 4 * 42^k ∧ b ≤ 36 * 42^k ∧ c ≤ 4 * 42^k ∧ d ≤ 9 * 42^k := by
  induction k with
  | zero =>
    refine ⟨1, 1, 1, 1, ?_⟩
    norm_num [pair, phase, word, block, factor, joinBlocks]
  | succ k ih =>
    obtain ⟨a,b,c,d,he,ha,hb,hc,hd,ha',hb',hc',hd'⟩ := ih
    rw [Nat.mul_succ, show 6*k+6 = 6*k+1+1+1+1+1+1 from rfl,
      pair_step, pair_step, pair_step, pair_step, pair_step,
      pair_step, he, six_steps]
    refine ⟨_, _, _, _, rfl, ?_⟩
    have h : (0:ℝ) < 38^k := by positivity
    have h' : (0:ℝ) < 42^k := by positivity
    rw [pow_succ (38:ℝ), pow_succ (42:ℝ)]
    constructor
    · linarith only [ha,hb,hc,hd,h]
    constructor
    · linarith only [ha,hb,hc,hd,h]
    constructor
    · linarith only [ha,hb,hc,hd,h]
    constructor
    · linarith only [ha,hb,hc,hd,h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha',hb',hc',hd',h']

private lemma resonant_prefix (k : ℕ) :
    let w := word (6*k+1)
    reads 1 w ∧ (block w).swap = true ∧
      (block w).p = 4/9 ∧ (block w).q = 9/4 ∧
      (38:ℝ)^k ≤ 9 * (block w).a ∧ (38:ℝ)^k ≤ (block w).b ∧
      (block w).a ≤ 4 * 42^k ∧ (block w).b ≤ 36 * 42^k := by
  obtain ⟨a,b,c,d,he,ha,hb,_,_,ha',hb',_,_⟩ := gram_cycle k
  dsimp only
  refine ⟨fib_prefix (6*k), ?_⟩
  have hf : block (word (6*k+1)) = (phase a b c d).1 := congrArg Prod.fst he
  rw [hf]
  exact ⟨rfl, rfl, rfl, by dsimp [phase]; linarith, by dsimp [phase]; linarith, ha', hb'⟩

/-- Sum over the first n prefix vectors, before applying each letter. -/
private def energy (x : ℤ) (v : ℂ × ℂ) : ℕ → ℝ
  | 0 => 0
  | n+1 => Complex.normSq v.1 + Complex.normSq v.2 +
    energy (x+1) (transfer x Complex.I v.1 v.2) n

private lemma scale_transfer (x : ℤ) (c u : ℂ) :
    transfer x Complex.I c (c*u) =
      (c * (transfer x Complex.I 1 u).1, c * (transfer x Complex.I 1 u).2) := by
  simp only [transfer, Prod.mk.injEq]
  constructor <;> ring

private lemma energy_formula {w : List ℤ} {x : ℤ} (hw : reads x w) (c : ℂ) :
    energy x (c, c*Complex.I) w.length = 2*Complex.normSq c * (block w).a ∧
    energy x (c, c*(-Complex.I)) w.length = 2*Complex.normSq c * (block w).b := by
  induction w generalizing x c with
  | nil => simp [energy, block]
  | cons d w ih =>
    obtain ⟨rfl, h⟩ := hw
    let r : ℂ := factor (fibWord x)
    obtain ⟨hp, hm⟩ := resonant_letter x
    have ep : c * (-r⁻¹) = c * (-Complex.I * r⁻¹) * (-Complex.I) := by
      linear_combination -c * r⁻¹ * Complex.I_sq
    have em : c * r = c * (-Complex.I * r) * Complex.I := by
      linear_combination c * r * Complex.I_sq
    rw [List.length_cons, energy, energy, scale_transfer, scale_transfer, hp, hm]
    change _ + energy _ (_, c * (-r⁻¹)) _ = _ ∧ _ + energy _ (_, c * r) _ = _
    rw [ep, em, (ih h _).2, (ih h _).1]
    simp [block, joinBlocks]
    constructor <;> ring

private lemma word_length (n : ℕ) : (word n).length = Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    rw [word_next, List.length_append, h₁, h₀, show Nat.fib (n+2+1) =
      Nat.fib (n+1) + Nat.fib (n+2) from Nat.fib_add_two, Nat.add_comm]

private lemma prefix_estimates (k : ℕ) :
    let N := Nat.fib (6*k+2)
    let A := energy 1 (1, Complex.I) N
    let B := energy 1 (1, -Complex.I) N
    2 * 38^k ≤ 9*A ∧ 2 * 38^k ≤ B ∧ A ≤ 8 * 42^k ∧ B ≤ 72 * 42^k := by
  obtain ⟨hw, _, _, _, ha, hb, ha', hb'⟩ := resonant_prefix k
  have h := energy_formula hw 1
  rw [word_length] at h
  simp only [one_mul, map_one] at h
  dsimp only
  rw [h.1, h.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! Passing between geometric samples and arbitrary times. Work with the
cumulative moment until the last step so that both numerator and denominator
are monotone and nonnegative. -/

private def growth (T : ℕ) := Real.log (total T) / Real.log T
private def exponent (T : ℕ) := Real.log (moment2 T) / (2 * Real.log T)

private lemma growth_eq {T : ℕ} (h : 1 < T) :
    growth T = 2 * exponent T + 1 := by
  have ht : (1 : ℝ) < T := by exact_mod_cast h
  have hl := Real.log_pos ht
  unfold growth exponent
  rw [moment_eq, Real.log_div (total_pos (by omega : 0 < T)).ne' (by positivity)]
  field_simp
  ring

private lemma log_total_nn {T : ℕ} (h : 0 < T) : 0 ≤ Real.log (total T) := by
  apply Real.log_nonneg
  apply le_trans _ (total_mono (show 1 ≤ T from h))
  have b := (total_bounds 1).1
  norm_num at b
  linarith

private lemma interpolate {n T : ℕ} (hn : 0 < n) (ha : 2^n ≤ T) (hb : T ≤ 2^(n+1)) :
    growth (2^n) * ((n : ℝ) / (n+1)) ≤ growth T ∧
    growth T ≤ growth (2^(n+1)) / ((n : ℝ) / (n+1)) := by
  have ha' : 1 < (2:ℕ)^n := one_lt_pow₀ (by norm_num) hn.ne'
  have hp : 1 < T := ha'.trans_le ha
  have h1 := Real.log_pos (show (1 : ℝ) < ((2^n : ℕ) : ℝ) by exact_mod_cast ha')
  have h2 := Real.log_pos (show (1 : ℝ) < (T : ℝ) by exact_mod_cast hp)
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : ((n : ℝ) / (n+1)) =
      Real.log ((2^n : ℕ) : ℝ) / Real.log ((2^(n+1) : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
    field_simp
  unfold growth
  rw [he, div_mul_div_cancel₀ h1.ne', div_div_div_cancel_right₀
    (Real.log_pos (show (1 : ℝ) < ((2^(n+1) : ℕ) : ℝ) by
      exact_mod_cast hp.trans_le hb)).ne']
  constructor
  · exact div_le_div₀ (log_total_nn (by omega))
      (Real.log_le_log (total_pos (by positivity)) (total_mono ha)) h2
      (Real.log_le_log (by positivity) (by exact_mod_cast hb))
  · exact div_le_div₀ (log_total_nn (by positivity))
      (Real.log_le_log (total_pos (by omega)) (total_mono hb)) h1
      (Real.log_le_log (by positivity) (by exact_mod_cast ha))

private lemma extend_growth {L : ℝ}
    (h : Tendsto (fun n : ℕ => growth (2^n)) atTop (𝓝 L)) :
    Tendsto growth atTop (𝓝 L) := by
  have ht : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    exact (eventually_ge_atTop (2^n)).mono fun _ hx => Nat.le_log_of_pow_le (by decide) hx
  have hr := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp ht
  have lo := (h.comp ht).mul hr
  have hi := (h.comp ((tendsto_add_atTop_nat 1).comp ht)).div hr one_ne_zero
  rw [mul_one] at lo
  rw [div_one] at hi
  have bounds := (eventually_ge_atTop (1 : ℕ)).and (ht.eventually (eventually_ge_atTop 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (bounds.mono fun T hT => (interpolate hT.2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hT.1))
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le).1)
    (bounds.mono fun T hT => (interpolate hT.2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hT.1))
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le).2)

private lemma from_growth {L : ℝ} (h : Tendsto growth atTop (𝓝 L)) :
    Tendsto exponent atTop (𝓝 ((L - 1) / 2)) := by
  refine ((h.sub_const 1).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with T ht
  rw [growth_eq ht]
  ring

private lemma dyadic_iff (b : ℝ) : Tendsto exponent atTop (𝓝 b) ↔
    Tendsto (fun n : ℕ => exponent (2^n)) atTop (𝓝 b) := by
  have hp : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨fun h => h.comp hp, fun h => ?_⟩
  have hg : Tendsto (fun n : ℕ => growth (2^n)) atTop (𝓝 (2*b+1)) := by
    refine ((h.const_mul 2).add_const 1).congr' ?_
    filter_upwards [hp.eventually (eventually_gt_atTop 1)] with n hn
    exact (growth_eq hn).symm
  simpa only [show (2*b+1-1)/2 = b by ring] using from_growth (extend_growth hg)

/-! A finite tail statistic. At time horizon 2^n, maximize radius squared
times cumulative outside probability over the n+1 dyadic radii. The loss
compared to the entire cumulative moment is at most 4(n+1). -/

private def weight (k : ℕ) (x : ℤ) : ℝ :=
  if (4:ℝ)^k ≤ (x:ℝ)^2 then 1 else 0

private def outerMass (T k : ℕ) :=
  ∑ t ∈ Icc 1 T, ∑ x ∈ cone t, weight k x * probAt t x

private def score (n k : ℕ) := (4:ℝ)^k * outerMass (2^n) k
private def peak (n : ℕ) := (range (n+1)).sup' nonempty_range_add_one (score n)
private def rate (n : ℕ) := Real.log (peak n) / n

private lemma score_le {k n : ℕ} (h : k ≤ n) : score n k ≤ peak n :=
  le_sup' (score n) (mem_range.mpr (by omega : k < n+1))

private lemma unit_weight (k : ℕ) (x : ℤ) : 0 ≤ weight k x ∧ weight k x ≤ 1 := by
  unfold weight
  split <;> simp

private lemma outer_nn (T k : ℕ) : 0 ≤ outerMass T k :=
  sum_nonneg fun t _ => sum_nonneg fun x _ =>
    mul_nonneg (unit_weight _ _).1 (prob_nn t x)

private lemma outer_le (T k : ℕ) : outerMass T k ≤ T := by
  calc
    _ ≤ ∑ _t ∈ Icc 1 T, (1:ℝ) := by
      refine sum_le_sum fun t _ => ?_
      rw [← mass_cone t]
      exact sum_le_sum fun x _ => mul_le_of_le_one_left (prob_nn _ _) (unit_weight _ _).2
    _ = _ := by simp

private lemma outer_anti (T : ℕ) : Antitone (outerMass T) := by
  intro i j h
  refine sum_le_sum fun t _ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right ?_ (prob_nn t x)
  have : (4:ℝ)^i ≤ 4^j := by gcongr; norm_num
  unfold weight
  split_ifs <;> linarith

private lemma peak_mono : Monotone peak := by
  intro m n h
  refine sup'_le _ _ fun k hk => le_trans ?_ (score_le
    (show k ≤ n by have := mem_range.mp hk; omega))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hT : (2:ℕ)^m ≤ 2^n := by gcongr; decide
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hT) fun t _ _ =>
    sum_nonneg fun x _ => mul_nonneg (unit_weight _ _).1 (prob_nn t x)

private lemma peak_one (n : ℕ) : 1 ≤ peak n := by
  apply le_trans _ (peak_mono (Nat.zero_le n))
  apply le_trans _ (score_le (le_refl 0))
  simp only [score, outerMass, pow_zero, one_mul, Icc_self, sum_singleton]
  rw [← mass_cone 1]
  apply le_of_eq
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst x
    simp [probAt, outside 1 0 (by decide)]
  have h : (1:ℝ) ≤ (x:ℝ)^2 := by
    have hx' : 1 ≤ x^2 := by
      rcases lt_or_gt_of_ne hx with h | h
      · nlinarith [show x ≤ -1 by omega]
      · nlinarith [show 1 ≤ x by omega]
    exact_mod_cast hx'
  simp [weight, h]

private lemma score_sum (n k : ℕ) :
    score n k = ∑ t ∈ Icc 1 (2^n), ∑ x ∈ cone t,
      (4:ℝ)^k * weight k x * probAt t x := by
  simp only [score, outerMass, mul_sum, mul_assoc]

private lemma peak_le (n : ℕ) : peak n ≤ total (2^n) := by
  refine sup'_le _ _ fun k _ => ?_
  rw [score_sum]
  refine sum_le_sum fun t _ => ?_
  unfold instant
  rw [in_cone]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (prob_nn t x)
  unfold weight
  split <;> simp_all [sq_nonneg]

private lemma cover (n : ℕ) (x : ℤ) (hx : (x:ℝ)^2 ≤ 4^n) :
    (x:ℝ)^2 ≤ 4 * ∑ k ∈ range (n+1), (4:ℝ)^k * weight k x := by
  have nn (k : ℕ) : 0 ≤ (4:ℝ)^k * weight k x :=
    mul_nonneg (by positivity) (unit_weight _ _).1
  by_cases hz : x = 0
  · subst x
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (sum_nonneg (s := range (n+1)) fun k _ => nn k)
  let k := Nat.log 4 (x.natAbs^2)
  have he : ((x.natAbs^2 : ℕ) : ℝ) = (x:ℝ)^2 := by simp
  have hlo : (4:ℝ)^k ≤ (x:ℝ)^2 := by
    rw [← he]
    exact_mod_cast Nat.pow_log_le_self 4 (show x.natAbs^2 ≠ 0 by positivity)
  have hhi : (x:ℝ)^2 < (4:ℝ)^(k+1) := by
    rw [← he]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) (x.natAbs^2)
  have hk : k ≤ n := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 4)).mp (hlo.trans hx)
  have hs := single_le_sum (s := range (n+1)) (fun j _ => nn j)
    (mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [show weight k x = 1 by simp [weight, hlo], mul_one] at hs
  rw [pow_succ (4:ℝ)] at hhi
  linarith

private lemma total_le_peak (n : ℕ) :
    total (2^n) ≤ 4 * ((n:ℝ)+1) * peak n := by
  calc
    _ ≤ 4 * ∑ k ∈ range (n+1), score n k := by
      simp_rw [score_sum]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun t ht => ?_
      unfold instant
      rw [in_cone, sum_comm, mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (prob_nn t x)
      apply cover
      have ht' := (mem_Icc.mp ht).2
      obtain ⟨ha, hb⟩ := mem_Icc.mp hx
      have hh : x^2 ≤ (t:ℤ)^2 := by nlinarith
      calc
        _ ≤ (t:ℝ)^2 := by exact_mod_cast hh
        _ ≤ ((2:ℝ)^n)^2 := by exact_mod_cast Nat.pow_le_pow_left ht' 2
        _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ 4 * ∑ _k ∈ range (n+1), peak n := by
      gcongr with k hk
      exact score_le (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp [mul_assoc]

/-- Uniform one-sided comparison with integer multiples of a scale.
The allowed loss in log peak per scale tends to zero. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
    rate (k*n) ≤ rate n + ε

/-- Escape on arbitrarily large dyadic time windows. The witnessing
spatial radius may be different in each window. -/
def H2 : Prop :=
  ∃ a : ℝ, 2 < a ∧ ∃ᶠ n : ℕ in atTop, ∃ k ≤ n,
    a^n ≤ (4:ℝ)^k * outerMass (2^n) k

/-- A subballistic cutoff with polynomially small outside probability
on arbitrarily large windows, possibly disjoint from the escape windows. -/
def H3 : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 8 ∧ ∃ᶠ n : ℕ in atTop, ∃ j ≤ n,
    (2:ℝ)^n * 4^j ≤ b^n ∧ (4:ℝ)^n * outerMass (2^n) j ≤ b^n

section Asymptotics

/-! A one-sided variant of the subadditive limit argument. A bound on
multiples of any one fixed scale controls every sufficiently large scale.
Taking the infimum over such bounds permits a vanishing error in H1. -/

private lemma rate_nn (n : ℕ) : 0 ≤ rate n :=
  div_nonneg (Real.log_nonneg (peak_one n)) (Nat.cast_nonneg n)

private def bounds : Set ℝ :=
  {c | ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → rate (k*n) ≤ c}

private lemma bound_nn {c : ℝ} (h : c ∈ bounds) : 0 ≤ c := by
  obtain ⟨n, _, hn⟩ := h
  exact (rate_nn _).trans (hn 1 (by decide))

private lemma uniform_upper {c d : ℝ} (hc : c ∈ bounds) (hd : c < d) :
    ∀ᶠ m in atTop, rate m < d := by
  have hc0 := bound_nn hc
  obtain ⟨n, hn, H⟩ := hc
  have ht : Tendsto (fun m : ℕ => c * (1 + (n:ℝ) / m)) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (n:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.const_add 1 |>.const_mul c)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hd)] with m hm hd'
  let k := m / n + 1
  have hk : 0 < k := Nat.succ_pos _
  have hlo : m ≤ k*n := by
    dsimp [k]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (m/n)]
    have := Nat.mod_add_div m n
    have := Nat.mod_lt m hn
    omega
  have hhi : k*n ≤ m+n := by
    dsimp [k]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self m n) n
  have hlog := Real.log_le_log (zero_lt_one.trans_le (peak_one m)) (peak_mono hlo)
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < ((k*n : ℕ) : ℝ))).mp (H k hk)
  apply lt_of_le_of_lt _ hd'
  unfold rate
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
  calc
    _ ≤ _ := hlog.trans hu
    _ ≤ c * ((m:ℝ)+n) := mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) hc0
    _ = _ := by field_simp

private lemma rate_limit (h : H1) : ∃ L : ℝ, Tendsto rate atTop (𝓝 L) := by
  have hl : BddBelow bounds := ⟨0, fun _ hc => bound_nn hc⟩
  have approx (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, rate n + ε ∈ bounds := by
    filter_upwards [h ε he, eventually_gt_atTop 0] with n hn hn'
    exact ⟨n, hn', hn⟩
  have hne : bounds.Nonempty := by
    obtain ⟨n, hn⟩ := (approx 1 one_pos).exists
    exact ⟨_, hn⟩
  refine ⟨sInf bounds, tendsto_order.2 ⟨fun l hlt => ?_, fun u hut => ?_⟩⟩
  · filter_upwards [approx ((sInf bounds - l)/2) (by linarith)] with n hn
    linarith [csInf_le hl hn]
  · obtain ⟨c, hc, hcu⟩ := exists_lt_of_csInf_lt hne hut
    exact uniform_upper hc hcu

private lemma escape {L : ℝ} (h : Tendsto rate atTop (𝓝 L)) (he : H2) :
    Real.log 2 < L := by
  obtain ⟨a, ha, hf⟩ := he
  apply lt_of_lt_of_le (Real.log_lt_log (by norm_num : (0:ℝ) < 2) ha)
  by_contra! hl
  obtain ⟨n, ⟨k, hk, hscore⟩, hn, hn'⟩ :=
    (hf.and_eventually ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hl)))).exists
  have hc := Real.log_le_log (by positivity : 0 < a^n) (hscore.trans (score_le hk))
  rw [Real.log_pow] at hc
  exact hn'.not_ge ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith))

private lemma cutoff {n j : ℕ} {B : ℝ}
    (hi : (2:ℝ)^n * 4^j ≤ B) (ho : (4:ℝ)^n * outerMass (2^n) j ≤ B) :
    peak n ≤ B := by
  refine sup'_le _ _ fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  unfold score
  rcases le_total k j with h | h
  · rw [mul_comm]
    exact le_trans (mul_le_mul (by simpa using outer_le (2^n) k)
      (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)) hi
  · exact le_trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hkn)
      (outer_anti _ h) (outer_nn _ _) (by positivity)) ho

private lemma confinement {L : ℝ} (h : Tendsto rate atTop (𝓝 L)) (he : H3) :
    L < 3 * Real.log 2 := by
  obtain ⟨b, hb, hb', hf⟩ := he
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [← h8]
  apply lt_of_le_of_lt _ (Real.log_lt_log hb hb')
  by_contra! hl
  obtain ⟨n, ⟨j, _, hi, ho⟩, hn, hn'⟩ :=
    (hf.and_eventually ((eventually_gt_atTop 0).and (h.eventually (lt_mem_nhds hl)))).exists
  have hc := Real.log_le_log (zero_lt_one.trans_le (peak_one n)) (cutoff hi ho)
  rw [Real.log_pow] at hc
  exact hn'.not_ge ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith))

private lemma log_loss :
    Tendsto (fun n : ℕ => Real.log (8 * (n:ℝ)) / n) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => Real.log 8 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := hc.add hl
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0), add_div]

private lemma log_comparison {n : ℕ} (hn : 0 < n) :
    rate n ≤ Real.log (total (2^n)) / n ∧
    Real.log (total (2^n)) / n ≤ rate n + Real.log (8 * (n:ℝ)) / n := by
  have hp := zero_lt_one.trans_le (peak_one n)
  refine ⟨div_le_div_of_nonneg_right (Real.log_le_log hp (peak_le n)) (by positivity), ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : total (2^n) ≤ peak n * (8 * n) := by
    apply (total_le_peak n).trans
    rw [mul_comm _ (peak n)]
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  unfold rate
  rw [← add_div, ← Real.log_mul hp.ne' (by positivity)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (total_pos (by positivity)) hu)
    (by positivity)

private lemma transport {L : ℝ} (h : Tendsto rate atTop (𝓝 L)) :
    Tendsto exponent atTop (𝓝 ((L / Real.log 2 - 1) / 2)) := by
  have hu := h.add log_loss
  rw [add_zero] at hu
  have ht : Tendsto (fun n : ℕ => Real.log (total (2^n)) / n) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
      ((eventually_gt_atTop 0).mono fun _ hn => (log_comparison hn).1)
      ((eventually_gt_atTop 0).mono fun _ hn => (log_comparison hn).2)
  apply from_growth
  apply extend_growth
  refine (ht.div_const (Real.log 2)).congr (fun n => ?_)
  simp only [growth, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, div_div]

/-! Sharpness of the reduction. Each of the three tests is necessary too.
The cutoff is obtained by balancing the peak bound with the speed bound. -/

private lemma reverse_transport {β : ℝ} (h : Tendsto exponent atTop (𝓝 β)) :
    Tendsto rate atTop (𝓝 ((2*β+1) * Real.log 2)) := by
  have ht := (dyadic_iff β).mp h
  have hu : Tendsto (fun n : ℕ => Real.log (total (2^n)) / n) atTop
      (𝓝 ((2*β+1) * Real.log 2)) := by
    refine (((ht.const_mul 2).add_const 1).mul_const (Real.log 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← growth_eq (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne')]
    unfold growth
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    field_simp
  have hl := hu.sub log_loss
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    ((eventually_gt_atTop 0).mono fun _ hn => sub_le_iff_le_add.mpr (log_comparison hn).2)
    ((eventually_gt_atTop 0).mono fun _ hn => (log_comparison hn).1)

private lemma necessary_scaling {L : ℝ} (h : Tendsto rate atTop (𝓝 L)) : H1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.eventually (Ioo_mem_nhds (show L - ε/2 < L by linarith)
      (show L < L + ε/2 by linarith)))
  filter_upwards [eventually_ge_atTop N] with n hn k hk
  have hkn : N ≤ k*n := hn.trans (Nat.le_mul_of_pos_left n hk)
  linarith [(hN _ hkn).2, (hN _ hn).1]

private lemma necessary_escape {L : ℝ} (h : Tendsto rate atTop (𝓝 L))
    (hl : Real.log 2 < L) : H2 := by
  obtain ⟨c, hc, hc'⟩ := exists_between hl
  refine ⟨Real.exp c, (Real.log_lt_iff_lt_exp (by norm_num)).mp hc, Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop 0, h.eventually (lt_mem_nhds hc')] with n hn hn'
  have hle : (Real.exp c)^n ≤ peak n := by
    apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le (peak_one n))).mp
    rw [Real.log_pow, Real.log_exp, mul_comm]
    exact ((lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hn').le
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range (n+1)) (score n) nonempty_range_add_one
  exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), hle.trans (sup'_le _ _ hmax)⟩

private lemma select_cutoff {n : ℕ} {B : ℝ} (hlo : (2:ℝ)^n ≤ B)
    (hhi : B < (8:ℝ)^n) (hp : 4 * peak n * 8^n ≤ B^2) :
    ∃ j ≤ n, (2:ℝ)^n * 4^j ≤ B ∧ (4:ℝ)^n * outerMass (2^n) j ≤ B := by
  let s := (range (n+1)).filter fun j => (2:ℝ)^n * 4^j ≤ B
  have hs : s.Nonempty := ⟨0, by simp [s, hlo]⟩
  let j := s.max' hs
  obtain ⟨hj, hj'⟩ := mem_filter.mp (max'_mem s hs)
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (2:ℝ)^n * 4^n = 8^n := by rw [← mul_pow]; norm_num
  have hjlt : j < n := by
    apply lt_of_le_of_ne hjn
    intro heq
    change (2:ℝ)^n * 4^j ≤ B at hj'
    rw [heq, he] at hj'
    exact hhi.not_ge hj'
  have hnext : B ≤ (2:ℝ)^n * 4^(j+1) := by
    by_contra! hlt
    have : j+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hlt.le⟩
    exact (Nat.lt_succ_self j).not_ge (le_max' s _ this)
  refine ⟨j, hjn, hj', ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hlo
  apply le_of_mul_le_mul_left _ hb
  have hm := outer_nn (2^n) j
  calc
    _ ≤ (2:ℝ)^n * 4^(j+1) * (4^n * outerMass (2^n) j) :=
      mul_le_mul_of_nonneg_right hnext (by positivity)
    _ = 4 * score n j * 8^n := by unfold score; rw [← he, pow_succ (4:ℝ) j]; ring
    _ ≤ 4 * peak n * 8^n := by gcongr; exact score_le hjn
    _ ≤ B * B := by simpa [sq] using hp

private lemma necessary_cutoff {L : ℝ} (h : Tendsto rate atTop (𝓝 L))
    (hl : Real.log 2 < L) (hu : L < Real.log 8) : H3 := by
  obtain ⟨c, hc, hc'⟩ := exists_between hu
  let b := Real.exp ((c + Real.log 8)/2)
  have hb : 2 < b := (Real.log_lt_iff_lt_exp (by norm_num)).mp (by linarith)
  have hb' : b < 8 := (Real.lt_log_iff_exp_lt (by norm_num)).mp (by linarith)
  have h0 : Tendsto (fun n : ℕ => Real.log 4 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := h0.add h
  rw [zero_add] at ht
  refine ⟨b, by linarith, hb', Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hc)] with n hn hn'
  apply select_cutoff (pow_le_pow_left₀ (by norm_num) hb.le n)
    (pow_lt_pow_left₀ hb' (by linarith) hn.ne')
  have hpn := zero_lt_one.trans_le (peak_one n)
  change Real.log 4 / (n:ℝ) + Real.log (peak n) / n < c at hn'
  rw [← add_div, div_lt_iff₀ (by positivity : (0:ℝ) < n)] at hn'
  unfold b
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hpn.ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
  push_cast
  linarith

private lemma necessary {β : ℝ} (hp : 0 < β) (hb : β < 1)
    (h : Tendsto exponent atTop (𝓝 β)) : H1 ∧ H2 ∧ H3 := by
  have ht := reverse_transport h
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlo : Real.log 2 < (2*β+1) * Real.log 2 := by nlinarith
  have hhi : (2*β+1) * Real.log 2 < Real.log 8 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    push_cast
    nlinarith
  exact ⟨necessary_scaling ht, necessary_escape ht hlo, necessary_cutoff ht hlo hhi⟩

end Asymptotics

theorem main : H1 → H2 → H3 → type_of% @OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108.main := by
  intro h₁ h₂ h₃
  obtain ⟨L, hl⟩ := rate_limit h₁
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : 1 < L / Real.log 2 := (lt_div_iff₀ hp).mpr (by simpa using escape hl h₂)
  have hhi : L / Real.log 2 < 3 := (div_lt_iff₀ hp).mpr (confinement hl h₃)
  exact ⟨(L / Real.log 2 - 1) / 2, by linarith, by linarith, transport hl⟩

end

end OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R4