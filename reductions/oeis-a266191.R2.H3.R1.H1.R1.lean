import OMAReductions.R_oeis_a266191_R2_H3_R1

/-!
# A266191. Midpoint supply from small-product supply and lower-half 1-bit zero-bias
Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: OMA.R_oeis_a266191_R2_H3_R1.H1 (from PR #400074).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.
-/

namespace OMA.R_oeis_a266191_R2_H3_R1_H1_R1

open OMA.S_oeis_a266191
open Classical

/-- Unbounded small-product supply divided by 10^d in the residue class of u mod 4,
restricted to already-seen odd multipliers u in terms n. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∀ K : ℕ, ∃ d : ℕ,
    K * 10^d < ((Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)).card

/-- One-sided 1-bit zero-bias after a zero bit, restricted to already-seen odd
multipliers u in terms n and to bit positions below the midpoint byte, with
error decay 9^(d - (k - 2) / 8). -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∃ C : ℕ, ∀ d k : ℕ,
    2 ≤ k → k < 8 * (d / 2) + 2 →
    let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = false)
    let Z := T.filter (fun i => (u * P i).testBit k = false)
    49 * T.card ≤ 100 * Z.card + C * 9^(d - (k - 2) / 8)

/-- One-sided 1-bit zero-bias after a one bit, restricted to already-seen odd
multipliers u in terms n and to bit positions below the midpoint byte, with
error decay 9^(d - (k - 2) / 8). -/
def H3 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∃ C : ℕ, ∀ d k : ℕ,
    2 ≤ k → k < 8 * (d / 2) + 2 →
    let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = true)
    let Z := T.filter (fun i => (u * P i).testBit k = false)
    49 * T.card ≤ 100 * Z.card + C * 9^(d - (k - 2) / 8)

lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i + 1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

lemma fib_add_iff {x y r : ℕ} (hr : 1 ≤ r) (hx : x < 2^r) :
    IsFibbinary (x + 2^r * y) ↔
      IsFibbinary x ∧ IsFibbinary y ∧ (x.testBit (r - 1) && y.testBit 0) = false := by
  have low (i : ℕ) (hi : i < r) : (x + 2^r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2^r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2^r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hx, zero_add]
  constructor
  · intro h
    have hb := (fib_bits _).mp h
    refine ⟨(fib_bits _).mpr fun i => ?_, (fib_bits _).mpr fun i => ?_, ?_⟩
    · by_cases hi : i + 1 < r
      · rw [← low i (by omega), ← low (i + 1) hi]
        exact hb i
      · have hx0 : x.testBit (i + 1) = false :=
          Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hx0, Bool.and_false]
    · have := hb (i + r)
      rwa [high i, show i + r + 1 = (i + 1) + r by omega, high (i + 1)] at this
    · have := hb (r - 1)
      rwa [low (r - 1) (by omega), show r - 1 + 1 = 0 + r by omega, high 0] at this
  · rintro ⟨hfx, hfy, hseam⟩
    apply (fib_bits _).mpr
    intro i
    rcases lt_trichotomy (i + 1) r with hi | hi | hi
    · rw [low i (by omega), low (i + 1) hi]
      exact (fib_bits _).mp hfx i
    · rw [show i = r - 1 by omega, low (r - 1) (by omega),
        show r - 1 + 1 = 0 + r by omega, high 0]
      exact hseam
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
      rw [hm, high m, show m + r + 1 = (m + 1) + r by omega, high (m + 1)]
      exact (fib_bits _).mp hfy m

lemma fib_mod_succ {x r : ℕ} (hr : 1 ≤ r) :
    IsFibbinary (x % 2^(r + 1)) ↔
      IsFibbinary (x % 2^r) ∧ (x.testBit (r - 1) && x.testBit r) = false := by
  let b := (x / 2^r) % 2
  have hsplit : x % 2^(r + 1) = x % 2^r + 2^r * b := by
    have hdiv : x = (x % 2^r + 2^r * b) + 2^(r + 1) * (x / 2^r / 2) := by
      calc
        x = x % 2^r + 2^r * (x / 2^r) := (Nat.mod_add_div x (2^r)).symm
        _ = x % 2^r + 2^r * (b + 2 * (x / 2^r / 2)) := by
              rw [Nat.mod_add_div (x / 2^r) 2]
        _ = (x % 2^r + 2^r * b) + 2^(r + 1) * (x / 2^r / 2) := by
              rw [pow_succ]; ring
    have hlt : x % 2^r + 2^r * b < 2^(r + 1) := by
      have hm : x % 2^r < 2^r := Nat.mod_lt x (by positivity)
      have hb : b ≤ 1 := by omega
      have hmul : 2^r * b ≤ 2^r := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2^r) hb
      rw [pow_succ]
      omega
    calc
      x % 2^(r + 1) = ((x % 2^r + 2^r * b) + 2^(r + 1) * (x / 2^r / 2)) % 2^(r + 1) :=
        congrArg (· % 2^(r + 1)) hdiv
      _ = (x % 2^r + 2^r * b) % 2^(r + 1) := Nat.add_mul_mod_self_left _ _ _
      _ = x % 2^r + 2^r * b := Nat.mod_eq_of_lt hlt
  have hfb : IsFibbinary b := by
    have : b = 0 ∨ b = 1 := by omega
    rcases this with hb | hb <;> rw [hb] <;> unfold IsFibbinary <;> decide
  have hlow : (x % 2^r).testBit (r - 1) = x.testBit (r - 1) := by
    rw [Nat.testBit_mod_two_pow]
    simp [show r - 1 < r by omega]
  have hhigh : b.testBit 0 = x.testBit r := by
    rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_mod]
  rw [hsplit, fib_add_iff hr (Nat.mod_lt x (by positivity)), hlow, hhigh]
  simp only [hfb, true_and]

lemma bit_step (S : Finset ℕ) (P : ℕ → ℕ) (u r : ℕ) (hr : 1 ≤ r) :
    let f0 := fun k : ℕ => (S.filter (fun i =>
      IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = false)).card
    let f1 := fun k : ℕ => (S.filter (fun i =>
      IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = true)).card
    let a0 := (S.filter (fun i =>
      IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false ∧
      (u * P i).testBit r = false)).card
    let a1 := (S.filter (fun i =>
      IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = true ∧
      (u * P i).testBit r = false)).card
    f0 (r + 1) = a0 + a1 ∧ f1 (r + 1) + a0 = f0 r := by
  dsimp only
  constructor
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := S.filter (fun i => IsFibbinary (u * P i % 2^(r + 1)) ∧ (u * P i).testBit r = false))
      (p := fun i => (u * P i).testBit (r - 1) = false)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have hA0 :
        S.filter (fun i => (IsFibbinary (u * P i % 2^(r + 1)) ∧ (u * P i).testBit r = false) ∧
          (u * P i).testBit (r - 1) = false) =
        S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false ∧
          (u * P i).testBit r = false) := by
      ext i
      simp only [Finset.mem_filter, fib_mod_succ hr]
      cases (u * P i).testBit (r - 1) <;> cases (u * P i).testBit r <;> simp
    have hA1 :
        S.filter (fun i => (IsFibbinary (u * P i % 2^(r + 1)) ∧ (u * P i).testBit r = false) ∧
          ¬ (u * P i).testBit (r - 1) = false) =
        S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = true ∧
          (u * P i).testBit r = false) := by
      ext i
      simp only [Finset.mem_filter, fib_mod_succ hr]
      cases (u * P i).testBit (r - 1) <;> cases (u * P i).testBit r <;> simp
    rw [hA0, hA1] at hsplit
    simpa only [Nat.add_sub_cancel] using hsplit.symm
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false))
      (p := fun i => (u * P i).testBit r = false)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have hA0 :
        S.filter (fun i => (IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false) ∧
          (u * P i).testBit r = false) =
        S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false ∧
          (u * P i).testBit r = false) := by
      ext i
      simp only [Finset.mem_filter]
      tauto
    have hF1 :
        S.filter (fun i => (IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false) ∧
          ¬ (u * P i).testBit r = false) =
        S.filter (fun i => IsFibbinary (u * P i % 2^(r + 1)) ∧ (u * P i).testBit r = true) := by
      ext i
      simp only [Finset.mem_filter, fib_mod_succ hr]
      cases (u * P i).testBit (r - 1) <;> cases (u * P i).testBit r <;> simp
    rw [hA0, hF1] at hsplit
    simp only [Nat.add_sub_cancel]
    omega

lemma potential_step {f0 f1 f0' f1' a0 a1 E : ℕ}
    (hrec0 : f0' = a0 + a1) (hrec1 : f1' + a0 = f0)
    (hb0 : 49 * f0 ≤ 100 * a0 + E) (hb1 : 49 * f1 ≤ 100 * a1 + E) :
    4 * (100 * f0 + 61 * f1) ≤ 5 * (100 * f0' + 61 * f1') + 7 * E := by
  omega

lemma iterate_potential {w : ℕ → ℕ} {k0 E : ℕ}
    (h : ∀ s : ℕ, s < 8 → 4 * w (k0 + s) ≤ 5 * w (k0 + s + 1) + 7 * E) :
    4^8 * w k0 ≤ 5^8 * w (k0 + 8) + 7 * (5^8 - 4^8) * E := by
  have hs : ∀ s : ℕ, s < 8 → 4 * w (k0 + s) ≤ 5 * w (k0 + (s + 1)) + 7 * E := by
    intro s hs
    simpa only [Nat.add_assoc] using h s hs
  have h0 : 4 * w k0 ≤ 5 * w (k0 + 1) + 7 * E := by simpa only [Nat.add_zero] using hs 0 (by decide)
  have h1 : 4 * w (k0 + 1) ≤ 5 * w (k0 + 2) + 7 * E := hs 1 (by decide)
  have h2 : 4 * w (k0 + 2) ≤ 5 * w (k0 + 3) + 7 * E := hs 2 (by decide)
  have h3 : 4 * w (k0 + 3) ≤ 5 * w (k0 + 4) + 7 * E := hs 3 (by decide)
  have h4 : 4 * w (k0 + 4) ≤ 5 * w (k0 + 5) + 7 * E := hs 4 (by decide)
  have h5 : 4 * w (k0 + 5) ≤ 5 * w (k0 + 6) + 7 * E := hs 5 (by decide)
  have h6 : 4 * w (k0 + 6) ≤ 5 * w (k0 + 7) + 7 * E := hs 6 (by decide)
  have h7 : 4 * w (k0 + 7) ≤ 5 * w (k0 + 8) + 7 * E := hs 7 (by decide)
  norm_num
  omega

lemma split_last_bit (S : Finset ℕ) (P : ℕ → ℕ) (u m : ℕ) :
    (S.filter (fun i => IsFibbinary (u * P i % 2^m) ∧ (u * P i).testBit (m - 1) = false)).card +
    (S.filter (fun i => IsFibbinary (u * P i % 2^m) ∧ (u * P i).testBit (m - 1) = true)).card =
    (S.filter (fun i => IsFibbinary (u * P i % 2^m))).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun i => IsFibbinary (u * P i % 2^m)))
    (p := fun i => (u * P i).testBit (m - 1) = false)
  have hfalse :
      (S.filter (fun i => IsFibbinary (u * P i % 2^m))).filter
        (fun i => (u * P i).testBit (m - 1) = false) =
      S.filter (fun i => IsFibbinary (u * P i % 2^m) ∧ (u * P i).testBit (m - 1) = false) := by
    ext i; simp only [Finset.mem_filter, and_assoc]
  have htrue :
      (S.filter (fun i => IsFibbinary (u * P i % 2^m))).filter
        (fun i => ¬ (u * P i).testBit (m - 1) = false) =
      S.filter (fun i => IsFibbinary (u * P i % 2^m) ∧ (u * P i).testBit (m - 1) = true) := by
    ext i
    simp only [Finset.mem_filter]
    cases (u * P i).testBit (m - 1) <;> simp
  rw [hfalse, htrue] at hsplit
  exact hsplit

lemma geom_sum_9_10 (k : ℕ) :
    ∑ j ∈ Finset.range k, 10^j * 9^(k - j) ≤ 9 * 10^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hprev :
        ∑ j ∈ Finset.range k, 10^j * 9^(k + 1 - j) =
        9 * ∑ j ∈ Finset.range k, 10^j * 9^(k - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
      ring
    rw [hprev, show k + 1 - k = 1 by omega, pow_one, pow_succ]
    omega

lemma start_zero_one {u p : ℕ} (hu : Odd u) (hmod : p % 4 = u % 4) :
    IsFibbinary (u * p % 2^2) ∧ (u * p).testBit 1 = false := by
  have hu' := Nat.odd_iff.mp hu
  have he : u * p % 4 = 1 := by
    rw [Nat.mul_mod, hmod]
    rcases (show u % 4 = 1 ∨ u % 4 = 3 by omega) with h' | h' <;> rw [h']
  refine ⟨?_, ?_⟩
  · rw [show 2^2 = 4 by decide, he]
    unfold IsFibbinary
    decide
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    simp
    omega

lemma telescope_potential {w : ℕ → ℕ} {C d k : ℕ}
    (hstep : ∀ j : ℕ, j < k →
      w (8 * j + 2) ≤ 10 * w (8 * (j + 1) + 2) + 35 * C * 9^(d - j)) :
    ∀ m : ℕ, m ≤ k →
      w 2 ≤ 10^m * w (8 * m + 2) +
        35 * C * ∑ j ∈ Finset.range m, 10^j * 9^(d - j) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (10^m) (hstep m (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a266191_R2_H3_R1.H1 := by
  intro hsup h0 h1 u n hu hn K
  obtain ⟨C1, hC1⟩ := h0 u n hu hn
  obtain ⟨C2, hC2⟩ := h1 u n hu hn
  let C := max C1 C2
  obtain ⟨d, hd⟩ := hsup u n hu hn (K + 4 * C)
  refine ⟨d, ?_⟩
  dsimp only at hd ⊢
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  let k := d / 2
  let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
  let f0 := fun m : ℕ => (S.filter (fun i =>
    IsFibbinary (u * P i % 2^m) ∧ (u * P i).testBit (m - 1) = false)).card
  let f1 := fun m : ℕ => (S.filter (fun i =>
    IsFibbinary (u * P i % 2^m) ∧ (u * P i).testBit (m - 1) = true)).card
  let w := fun m : ℕ => 100 * f0 m + 61 * f1 m
  have hbyte : ∀ j : ℕ, j < k →
      w (8 * j + 2) ≤ 10 * w (8 * (j + 1) + 2) + 35 * C * 9^(d - j) := by
    intro j hj
    let k0 := 8 * j + 2
    let E := C * 9^(d - j)
    have hstep : ∀ s : ℕ, s < 8 → 4 * w (k0 + s) ≤ 5 * w (k0 + s + 1) + 7 * E := by
      intro s hs
      let r := k0 + s
      have hrlo : 2 ≤ r := by dsimp [r, k0]; omega
      have hrhi : r < 8 * (d / 2) + 2 := by dsimp [r, k0, k] at *; omega
      have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
      have hE1 : C1 * 9^(d - (r - 2) / 8) ≤ E := by
        rw [hdiv]
        exact Nat.mul_le_mul_right _ (le_max_left C1 C2)
      have hE2 : C2 * 9^(d - (r - 2) / 8) ≤ E := by
        rw [hdiv]
        exact Nat.mul_le_mul_right _ (le_max_right C1 C2)
      have hb0 : 49 * f0 r ≤ 100 * (S.filter (fun i =>
          IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false ∧
          (u * P i).testBit r = false)).card + E := by
        have hfilt :
            (S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false)).filter
              (fun i => (u * P i).testBit r = false) =
            S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = false ∧
              (u * P i).testBit r = false) := by
          ext i; simp only [Finset.mem_filter, and_assoc]
        rw [← hfilt]
        exact (hC1 d r hrlo hrhi).trans (Nat.add_le_add_left hE1 _)
      have hb1 : 49 * f1 r ≤ 100 * (S.filter (fun i =>
          IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = true ∧
          (u * P i).testBit r = false)).card + E := by
        have hfilt :
            (S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = true)).filter
              (fun i => (u * P i).testBit r = false) =
            S.filter (fun i => IsFibbinary (u * P i % 2^r) ∧ (u * P i).testBit (r - 1) = true ∧
              (u * P i).testBit r = false) := by
          ext i; simp only [Finset.mem_filter, and_assoc]
        rw [← hfilt]
        exact (hC2 d r hrlo hrhi).trans (Nat.add_le_add_left hE2 _)
      obtain ⟨hrec0, hrec1⟩ := bit_step S P u r (by omega)
      exact potential_step hrec0 hrec1 hb0 hb1
    have hiter := iterate_potential hstep
    rw [show k0 + 8 = 8 * (j + 1) + 2 by dsimp [k0]; omega] at hiter
    norm_num at hiter
    have hE_eq : 35 * C * 9^(d - j) = 35 * E := by dsimp [E]; ring
    dsimp only [k0] at hiter
    rw [hE_eq]
    omega
  have htele := telescope_potential hbyte k le_rfl
  have hsum : ∑ j ∈ Finset.range k, 10^j * 9^(d - j) ≤ 9 * 10^d := by
    have hfactor :
        ∑ j ∈ Finset.range k, 10^j * 9^(d - j) =
        9^(d - k) * ∑ j ∈ Finset.range k, 10^j * 9^(k - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show d - j = (d - k) + (k - j) by dsimp [k]; omega, pow_add]
      ring
    calc
      ∑ j ∈ Finset.range k, 10^j * 9^(d - j)
          = 9^(d - k) * ∑ j ∈ Finset.range k, 10^j * 9^(k - j) := hfactor
      _ ≤ 9^(d - k) * (9 * 10^k) := Nat.mul_le_mul_left _ (geom_sum_9_10 k)
      _ = 9 * (9^(d - k) * 10^k) := by ring
      _ ≤ 9 * (10^(d - k) * 10^k) :=
          Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
      _ = 9 * 10^d := by rw [← pow_add, show d - k + k = d by dsimp [k]; omega]
  have hw2 : w 2 = 100 * S.card := by
    have hf0_2 : f0 2 = S.card := by
      dsimp only [f0]
      rw [Finset.filter_true_of_mem fun i hi =>
        start_zero_one hu (Finset.mem_filter.mp hi).2.2]
    have hf1_2 : f1 2 = 0 := by
      dsimp only [f1]
      rw [Finset.filter_false_of_mem fun i hi => by
        have hz := (start_zero_one hu (Finset.mem_filter.mp hi).2.2).2
        simp [hz], Finset.card_empty]
    dsimp only [w]
    rw [hf0_2, hf1_2]
    ring
  have hpow_k : 4 * 256^k = 2^(8 * k + 2) := by
    rw [pow_add, pow_mul, mul_comm]
    rfl
  let F := (S.filter (fun i => IsFibbinary (u * P i % (4 * 256^k)))).card
  have hwk : w (8 * k + 2) ≤ 100 * F := by
    have hsplit : f0 (8 * k + 2) + f1 (8 * k + 2) = F := by
      dsimp only [f0, f1, F]
      rw [hpow_k]
      exact split_last_bit S P u (8 * k + 2)
    dsimp only [w]
    omega
  have hmain : 100 * S.card ≤ 100 * 10^k * F + 315 * C * 10^d := by
    rw [← hw2]
    have h1 := Nat.mul_le_mul_left (10^k) hwk
    have h2 := Nat.mul_le_mul_left (35 * C) hsum
    linarith
  have hlt : 100 * 10^k * (K * 10^(d - k)) < 100 * 10^k * F := by
    have hd' : 100 * ((K + 4 * C) * 10^d) < 100 * S.card :=
      Nat.mul_lt_mul_of_pos_left hd (by decide)
    have hpow_d : 10^d = 10^k * 10^(d - k) := by
      rw [← pow_add, show k + (d - k) = d by dsimp [k]; omega]
    have hstep1 : 100 * K * 10^d < 100 * 10^k * F := by
      have hd'' : 100 * K * 10^d + 400 * (C * 10^d) < 100 * S.card := by
        simpa only [show 100 * ((K + 4 * C) * 10^d) = 100 * K * 10^d + 400 * (C * 10^d) by ring]
          using hd'
      have hmain' : 100 * S.card ≤ 100 * 10^k * F + 315 * (C * 10^d) := by
        simpa only [mul_assoc 315] using hmain
      have h315 : 315 * (C * 10^d) ≤ 400 * (C * 10^d) :=
        Nat.mul_le_mul_right _ (by decide)
      omega
    have heq : 100 * 10^k * (K * 10^(d - k)) = 100 * K * 10^d := by
      rw [hpow_d]; ring
    linarith
  exact Nat.lt_of_mul_lt_mul_left hlt

end OMA.R_oeis_a266191_R2_H3_R1_H1_R1
