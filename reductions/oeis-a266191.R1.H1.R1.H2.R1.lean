import OMAReductions.R_oeis_a266191_R1_H1_R1

/-!
# A266191. One-byte multiplier sum bound from one-sided 1-bit zero-bias
Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: OMA.R_oeis_a266191_R1_H1_R1.H2, from @MonMothma1ABY (#392646).
Background credit: @JensFred (#138224).
License: Apache 2.0.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H2_R1

open OMA.S_oeis_a266191
open Classical

/-- One-sided 1-bit zero-bias after a zero bit: among indices in S whose
first k bits of u * P i are fibbinary with bit k - 1 equal to 0, at least
49% (up to an additive C * 8^(d - (k - 2) / 8) term) have bit k equal to 0. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d k : ℕ, 2 ≤ k → 2^k < 128 * u * 256^d →
    let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = false)
    let Z := T.filter (fun i => (u * P i).testBit k = false)
    49 * T.card ≤ 100 * Z.card + C * 8^(d - (k - 2) / 8)

/-- One-sided 1-bit zero-bias after a one bit: among indices in S whose
first k bits of u * P i are fibbinary with bit k - 1 equal to 1, at least
49% (up to an additive C * 8^(d - (k - 2) / 8) term) have bit k equal to 0. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d k : ℕ, 2 ≤ k → 2^k < 128 * u * 256^d →
    let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = true)
    let Z := T.filter (fun i => (u * P i).testBit k = false)
    49 * T.card ≤ 100 * Z.card + C * 8^(d - (k - 2) / 8)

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
  have fib_iff := OMA.R_oeis_a266191_R1_H1_R1.fib_bits
  constructor
  · intro h
    have hb := (fib_iff _).mp h
    refine ⟨(fib_iff _).mpr fun i => ?_, (fib_iff _).mpr fun i => ?_, ?_⟩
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
    apply (fib_iff _).mpr
    intro i
    rcases lt_trichotomy (i + 1) r with hi | hi | hi
    · rw [low i (by omega), low (i + 1) hi]
      exact (fib_iff _).mp hfx i
    · rw [show i = r - 1 by omega, low (r - 1) (by omega),
        show r - 1 + 1 = 0 + r by omega, high 0]
      exact hseam
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
      rw [hm, high m, show m + r + 1 = (m + 1) + r by omega, high (m + 1)]
      exact (fib_iff _).mp hfy m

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
    rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.mod_mod]
  rw [hsplit, fib_add_iff hr (Nat.mod_lt x (by positivity)), hlow, hhigh]
  simp only [hfb, true_and]

lemma odd_byte_count :
    ((Finset.range 64).filter (fun z : ℕ => (z &&& (z >>> 1)) = 0)).card = 21 := by
  decide +kernel

lemma fib_byte_even_count :
    ((Finset.range 256).filter (fun y : ℕ => IsFibbinary y ∧ y % 2 = 0)).card = 34 := by
  have h := OMA.R_oeis_a266191_R1_H1_R1.byte_count
  rw [← h]
  apply Finset.card_bij (fun y _ => y / 2)
  · intro y hy
    obtain ⟨hr, hf, he⟩ := Finset.mem_filter.mp hy
    have hy' := Finset.mem_range.mp hr
    have hye : y = 0 + 2^1 * (y / 2) := by omega
    have hz : IsFibbinary (y / 2) := by
      rw [hye, fib_add_iff (by decide) (by decide)] at hf
      exact hf.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz⟩
  · intro a ha b hb heq
    have hae := (Finset.mem_filter.mp ha).2.2
    have hbe := (Finset.mem_filter.mp hb).2.2
    omega
  · intro z hz
    obtain ⟨hr, hfz⟩ := Finset.mem_filter.mp hz
    have hz' := Finset.mem_range.mp hr
    refine ⟨2 * z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, by omega⟩, by omega⟩
    rw [show 2 * z = 0 + 2^1 * z by omega, fib_add_iff (by decide) (by decide)]
    exact ⟨by unfold IsFibbinary; decide, hfz, by simp⟩

lemma fib_byte_odd_count :
    ((Finset.range 256).filter (fun y : ℕ => IsFibbinary y ∧ y % 2 = 1)).card = 21 := by
  rw [← odd_byte_count]
  apply Finset.card_bij (fun y _ => y / 4)
  · intro y hy
    obtain ⟨hr, hf, ho⟩ := Finset.mem_filter.mp hy
    have hy' := Finset.mem_range.mp hr
    have hb1 : y.testBit 1 = false := by
      have h0 := (OMA.R_oeis_a266191_R1_H1_R1.fib_bits y).mp hf 0
      rw [Nat.testBit_zero, show y % 2 = 1 from ho] at h0
      simpa using h0
    have hmod : y % 4 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb1
      simp at hb1
      omega
    have hye : y = 1 + 2^2 * (y / 4) := by omega
    have hz : IsFibbinary (y / 4) := by
      rw [hye, fib_add_iff (by decide) (by decide)] at hf
      exact hf.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz⟩
  · intro a ha b hb heq
    have check_mod (y : ℕ) (hf : IsFibbinary y) (ho : y % 2 = 1) : y % 4 = 1 := by
      have h0 := (OMA.R_oeis_a266191_R1_H1_R1.fib_bits y).mp hf 0
      rw [Nat.testBit_zero, ho] at h0
      simp at h0
      rw [Nat.testBit_eq_decide_div_mod_eq] at h0
      simp at h0
      omega
    have ha4 := check_mod a (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
    have hb4 := check_mod b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
    omega
  · intro z hz
    obtain ⟨hr, hfz⟩ := Finset.mem_filter.mp hz
    have hz' := Finset.mem_range.mp hr
    refine ⟨1 + 4 * z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, by omega⟩, by omega⟩
    rw [show 1 + 4 * z = 1 + 2^2 * z by omega, fib_add_iff (by decide) (by decide)]
    exact ⟨by unfold IsFibbinary; decide, hfz, by simp [show (1 : ℕ).testBit 1 = false by decide]⟩

lemma fib_byte_count :
    ((Finset.range 256).filter (fun y : ℕ => IsFibbinary y)).card = 55 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range 256).filter (fun y : ℕ => IsFibbinary y))
    (p := fun y : ℕ => y % 2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hodd :
      (Finset.range 256).filter (fun y : ℕ => IsFibbinary y ∧ ¬ y % 2 = 0) =
      (Finset.range 256).filter (fun y : ℕ => IsFibbinary y ∧ y % 2 = 1) := by
    ext y
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hy, hf, hp⟩ <;> exact ⟨hy, hf, by omega⟩
  rw [hodd, fib_byte_even_count, fib_byte_odd_count] at hsplit
  omega

lemma permute_byte_card {p : ℕ} (ho : Odd p) (c : ℕ) (Q : ℕ → Prop) :
    ((Finset.range 256).filter (fun t : ℕ => Q ((c + t * p) % 256))).card =
      ((Finset.range 256).filter Q).card := by
  apply Finset.card_bij (fun t _ => (c + t * p) % 256)
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      (Finset.mem_filter.mp ht).2⟩
  · intro t1 ht1 t2 ht2 heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
    have hmod : c + t1 * p ≡ c + t2 * p [MOD 256] := heq
    have hc : Nat.Coprime 256 p :=
      show Nat.Coprime (2^8) p from (Nat.coprime_two_left.mpr ho).pow_left 8
    exact (Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' c hmod)).eq_of_lt_of_lt h1 h2
  · intro y hy
    obtain ⟨hyR, hyQ⟩ := Finset.mem_filter.mp hy
    obtain ⟨t, ht, hte⟩ := OMA.R_oeis_a266191_R1_H1_R1.permute_byte ho c y (Finset.mem_range.mp hyR)
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, by rwa [hte]⟩, hte⟩

lemma double_count (S : Finset ℕ) (P : ℕ → ℕ) (ho : ∀ i ∈ S, Odd (P i)) (u j : ℕ) :
    let q := 4 * 256^j
    let k0 := 8 * j + 2
    let f0 := (S.filter (fun i =>
      IsFibbinary (u * P i % 2^k0) ∧ (u * P i).testBit (k0 - 1) = false)).card
    let f1 := (S.filter (fun i =>
      IsFibbinary (u * P i % 2^k0) ∧ (u * P i).testBit (k0 - 1) = true)).card
    (∑ t ∈ Finset.range 256, (S.filter (fun i =>
      IsFibbinary ((u + q * t) * P i % (q * 256)))).card) = 55 * f0 + 34 * f1 := by
  dsimp only
  have hq : 4 * 256^j = 2^(8 * j + 2) := by
    rw [pow_add, pow_mul, mul_comm]
    rfl
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hbit : (u * P i % 2^(8 * j + 2)).testBit (8 * j + 2 - 1) =
      (u * P i).testBit (8 * j + 2 - 1) := by
    rw [Nat.testBit_mod_two_pow]
    simp
  have hrhs_eq (t : ℕ) :
      IsFibbinary ((u + 4 * 256^j * t) * P i % (4 * 256^j * 256)) ↔
      IsFibbinary (u * P i % 2^(8 * j + 2)) ∧
      IsFibbinary ((u * P i / 2^(8 * j + 2) + t * P i) % 256) ∧
      ((u * P i).testBit (8 * j + 2 - 1) &&
        ((u * P i / 2^(8 * j + 2) + t * P i) % 256).testBit 0) = false := by
    rw [OMA.R_oeis_a266191_R1_H1_R1.split_byte u (P i) (4 * 256^j) t (by positivity),
      hq, fib_add_iff (by omega) (Nat.mod_lt _ (by positivity)), hbit]
  simp_rw [hrhs_eq]
  by_cases hf : IsFibbinary (u * P i % 2^(8 * j + 2))
  · cases hb : (u * P i).testBit (8 * j + 2 - 1)
    · simp only [hf, Bool.false_and, true_and, and_true, ↓reduceIte, Bool.false_eq_true, mul_one,
        mul_zero, add_zero]
      rw [← Finset.card_filter]
      exact (permute_byte_card (ho i hi) (u * P i / 2^(8 * j + 2)) IsFibbinary).trans fib_byte_count
    · simp only [hf, Bool.true_and, true_and, ↓reduceIte, mul_zero, mul_one, zero_add,
        Bool.true_eq_false, and_false]
      rw [← Finset.card_filter]
      have hcard := permute_byte_card (ho i hi) (u * P i / 2^(8 * j + 2))
        (fun y => IsFibbinary y ∧ y.testBit 0 = false)
      rw [← fib_byte_even_count]
      refine (Eq.trans ?_ hcard).trans ?_
      · congr 1
        ext t
        simp only [Finset.mem_filter]
      · congr 1
        ext y
        simp only [Finset.mem_filter, Nat.testBit_zero]
        constructor
        · rintro ⟨hy, hfy, hp⟩; exact ⟨hy, hfy, by simp at hp; omega⟩
        · rintro ⟨hy, hfy, hp⟩; exact ⟨hy, hfy, by simp; omega⟩
  · simp only [hf, false_and, ↓reduceIte, mul_zero, add_zero, Finset.sum_const_zero]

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

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1.H2 := by
  intro h1 h2 u hu
  obtain ⟨C1, hC1⟩ := h1 u hu
  obtain ⟨C2, hC2⟩ := h2 u hu
  refine ⟨20 * max C1 C2, fun d j hj => ?_⟩
  dsimp only
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  let S := (Finset.range (16^d)).filter (fun i => P i < 256^d ∧ P i % 4 = u % 4)
  let q := 4 * 256^j
  let k0 := 8 * j + 2
  let f0 := fun k : ℕ => (S.filter (fun i =>
    IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = false)).card
  let f1 := fun k : ℕ => (S.filter (fun i =>
    IsFibbinary (u * P i % 2^k) ∧ (u * P i).testBit (k - 1) = true)).card
  let w := fun k : ℕ => 100 * f0 k + 61 * f1 k
  let C := max C1 C2
  let E := C * 8^(d - j)
  have ho : ∀ i ∈ S, Odd (P i) := by
    intro i hi
    have hmod := (Finset.mem_filter.mp hi).2.2
    have huo := Nat.odd_iff.mp hu
    exact Nat.odd_iff.mpr (by omega)
  have hdc :
      (∑ t ∈ Finset.range 256, (S.filter (fun i =>
        IsFibbinary ((u + q * t) * P i % (q * 256)))).card) = 55 * f0 k0 + 34 * f1 k0 :=
    double_count S P ho u j
  have hstep : ∀ s : ℕ, s < 8 → 4 * w (k0 + s) ≤ 5 * w (k0 + s + 1) + 7 * E := by
    intro s hs
    let r := k0 + s
    have hr2 : 2 ≤ r := by dsimp [r, k0]; omega
    have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
    have hpow_le : 2^r ≤ 128 * q := by
      have hs7 : 2^s ≤ 128 := by
        calc
          2^s ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 128 := by decide
      have hq_eq : q = 2^k0 := by
        dsimp [q, k0]
        rw [pow_add, pow_mul, mul_comm]
        rfl
      calc
        2^r = 2^k0 * 2^s := by dsimp [r]; rw [pow_add]
        _ = 2^s * q := by rw [hq_eq, mul_comm]
        _ ≤ 128 * q := Nat.mul_le_mul_right q hs7
    have hlt : 2^r < 128 * u * 256^d := by
      have hmul : 128 * q < 128 * (u * 256^d) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      rw [mul_assoc]
      exact hpow_le.trans_lt hmul
    have hb0_raw := hC1 d r hr2 hlt
    have hb1_raw := hC2 d r hr2 hlt
    have hE1 : C1 * 8^(d - (r - 2) / 8) ≤ E := by
      rw [hdiv]
      exact Nat.mul_le_mul_right _ (le_max_left C1 C2)
    have hE2 : C2 * 8^(d - (r - 2) / 8) ≤ E := by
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
      exact hb0_raw.trans (Nat.add_le_add_left hE1 _)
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
      exact hb1_raw.trans (Nat.add_le_add_left hE2 _)
    obtain ⟨hrec0, hrec1⟩ := bit_step S P u r (by omega)
    exact potential_step hrec0 hrec1 hb0 hb1
  have hiter : 4^8 * w k0 ≤ 5^8 * w (k0 + 8) + 7 * (5^8 - 4^8) * E :=
    iterate_potential hstep
  have hfu : f0 (k0 + 8) + f1 (k0 + 8) =
      (S.filter (fun i => IsFibbinary (u * P i % (q * 256)))).card := by
    have hq256 : q * 256 = 2^(k0 + 8) := by
      dsimp [q, k0]
      rw [show 8 * j + 2 + 8 = 2 + 8 * j + 8 by omega, pow_add, pow_add, pow_mul]
      rfl
    rw [hq256]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S.filter (fun i => IsFibbinary (u * P i % 2^(k0 + 8))))
      (p := fun i => (u * P i).testBit (k0 + 8 - 1) = false)
    have hfalse :
        (S.filter (fun i => IsFibbinary (u * P i % 2^(k0 + 8)))).filter
          (fun i => (u * P i).testBit (k0 + 8 - 1) = false) =
        S.filter (fun i => IsFibbinary (u * P i % 2^(k0 + 8)) ∧
          (u * P i).testBit (k0 + 8 - 1) = false) := by
      ext i; simp only [Finset.mem_filter, and_assoc]
    have htrue :
        (S.filter (fun i => IsFibbinary (u * P i % 2^(k0 + 8)))).filter
          (fun i => ¬ (u * P i).testBit (k0 + 8 - 1) = false) =
        S.filter (fun i => IsFibbinary (u * P i % 2^(k0 + 8)) ∧
          (u * P i).testBit (k0 + 8 - 1) = true) := by
      ext i
      simp only [Finset.mem_filter]
      cases (u * P i).testBit (k0 + 8 - 1) <;> simp
    rw [hfalse, htrue] at hsplit
    exact hsplit
  have hgoal_eq :
      55 * f0 k0 + 34 * f1 k0 ≤
      340 * (S.filter (fun i => IsFibbinary (u * P i % (q * 256)))).card + 20 * E := by
    have hwf : w (k0 + 8) ≤ 100 * (S.filter (fun i => IsFibbinary (u * P i % (q * 256)))).card := by
      dsimp [w]; omega
    norm_num at hiter
    dsimp [w] at hiter
    omega
  rw [hdc]
  have hE_eq : 20 * E = 20 * C * 8^(d - j) := by dsimp [E]; ring
  rwa [← hE_eq]

end OMA.R_oeis_a266191_R1_H1_R1_H2_R1
