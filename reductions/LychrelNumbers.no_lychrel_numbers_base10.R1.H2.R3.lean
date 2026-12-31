import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Digits.Div

-- Reduction LychrelNumbers.no_lychrel_numbers_base10.R1.H2.R3 of step LychrelNumbers.no_lychrel_numbers_base10.R1.H2
-- Credit: @kumagi

/-!
# Counting distinct decimal reverse-and-add crossings

At the first crossing of 10^(2e), the output is in a sparse set of exactly
(19^e - 1)/2 values. The first-crossing argument follows @Ho2ru (R2).
Here we count the actual outputs, separating the 19 possible outer sums by
a combination of their size and their units digit. We only need cofinally
many scales. The question about termination at those scales remains open.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R3

open LychrelNumbers Finset

def H1 : Prop :=
  ∀ e : ℕ, ∃ T : Finset ℕ, 2 * T.card + 1 = 19 ^ e ∧
    ∀ y, y ∈ T ↔ 10 ^ (2 * e) ≤ y ∧ ∃ n < 10 ^ (2 * e), lychrelStep n = y

def H2 : Prop :=
  ∀ E : ℕ, ∃ e ≥ E, ∃ A : Finset ℕ, 19 ^ e ≤ 2 * A.card + 1 ∧
    ∀ y ∈ A, 10 ^ (2 * e) ≤ y ∧ (∃ n < 10 ^ (2 * e), lychrelStep n = y) ∧
      ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] y)

theorem peel {L : List ℕ} {d : ℕ} (hl : L.length = d + 2) :
    ∃ a b M, L = a :: (M ++ [b]) ∧ M.length = d := by
  cases L with
  | nil => simp at hl
  | cons a t =>
    have h : t ≠ [] := by intro eq; simp [eq] at hl
    exact ⟨a, t.getLast h, t.dropLast, by rw [List.dropLast_append_getLast],
      by simp at hl; rw [List.length_dropLast]; omega⟩

theorem wrap (a b : ℕ) (L : List ℕ) :
    Nat.ofDigits 10 (a :: (L ++ [b])) + Nat.ofDigits 10 (a :: (L ++ [b])).reverse =
      (a + b) * (10 * 10 ^ L.length + 1) +
        10 * (Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse) := by
  rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons_append]
  simp [Nat.ofDigits_append, Nat.ofDigits_cons]
  ring

/-- The residue modulo ten determines t up to a difference of ten.
That difference would already separate the values by more than the entire
range of the inner contribution. -/
theorem recover {p a b x y : ℕ} (hx : x < 2 * p) (hy : y < 2 * p)
    (he : a * (10 * p + 1) + 10 * x = b * (10 * p + 1) + 10 * y) :
    a = b ∧ x = y := by
  have res : a % 10 = b % 10 := by
    rw [show a * (10 * p + 1) = 10 * (a*p) + a by ring,
      show b * (10 * p + 1) = 10 * (b*p) + b by ring] at he
    omega
  have close : a < b + 2 ∧ b < a + 2 := by
    constructor
    · by_contra! h
      nlinarith [Nat.mul_le_mul_right (10*p+1) h]
    · by_contra! h
      nlinarith [Nat.mul_le_mul_right (10*p+1) h]
  have eq : a = b := by omega
  subst b
  exact ⟨rfl, by omega⟩

/-- Count all paired sums at a fixed width, allowing zero padding on both
sides before reversal. A leading zero will be removed from the argument
when we restrict to outputs crossing the threshold. -/
theorem padded (e : ℕ) : ∃ S : Finset ℕ,
    (∀ x, x ∈ S ↔ ∃ L : List ℕ, L.length = 2 * e ∧ (∀ a ∈ L, a < 10) ∧
      Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse = x) ∧
    (∀ x ∈ S, x + 2 ≤ 2 * 10 ^ (2 * e)) ∧ S.card = 19 ^ e ∧
    2 * (S.filter fun x => 10 ^ (2 * e) ≤ x).card + 1 = 19 ^ e := by
  induction e with
  | zero =>
    refine ⟨{0}, ?_, by simp, by simp, by simp⟩
    intro x
    simp [List.length_eq_zero_iff, eq_comm]
  | succ e ih =>
    obtain ⟨S, mem, bound, size, count⟩ := ih
    let p := 10 ^ (2 * e)
    let F := fun z : ℕ × ℕ => z.1 * (10 * p + 1) + 10 * z.2
    let R := range 19 ×ˢ S
    have pp : 0 < p := by unfold p; positivity
    have scale : 10 ^ (2 * (e + 1)) = 100 * p := by
      rw [Nat.mul_add, mul_one, pow_add]; unfold p; ring
    have inj : Set.InjOn F ↑R := by
      rintro ⟨a,x⟩ h ⟨b,y⟩ k eq
      obtain ⟨ha, hb⟩ := recover (x := x) (y := y) (p := p)
        (by have h' := bound x (mem_product.mp h).2; unfold p; omega)
        (by have h' := bound y (mem_product.mp k).2; unfold p; omega) (a := a) (b := b) eq
      exact Prod.ext ha hb
    refine ⟨R.image F, ?_, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨⟨t,y⟩, h, rfl⟩ := mem_image.mp hx
        obtain ⟨ht, hy⟩ := mem_product.mp h
        have lt : t < 19 := mem_range.mp ht
        obtain ⟨L, len, dig, val⟩ := (mem y).mp hy
        refine ⟨min 9 t :: (L ++ [t - 9]), by simp [len, Nat.mul_add], ?_, ?_⟩
        · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
          rintro a (rfl | ha | rfl)
          · omega
          · exact dig a ha
          · omega
        · rw [wrap, len, val, show min 9 t + (t - 9) = t by omega]
      · rintro ⟨L, len, dig, rfl⟩
        obtain ⟨a,b,M,rfl,hm⟩ := peel (d := 2 * e) (by simpa [Nat.mul_add] using len : L.length = _)
        have ha := dig a (by simp)
        have hb := dig b (by simp)
        refine mem_image.mpr ⟨(a+b, Nat.ofDigits 10 M + Nat.ofDigits 10 M.reverse),
          mem_product.mpr ⟨mem_range.mpr (by change a+b < 19; omega),
          (mem _).mpr ⟨M, hm, fun i hi => dig i (by simp [hi]), rfl⟩⟩, ?_⟩
        rw [wrap, hm]
    · intro x hx
      obtain ⟨⟨a,y⟩, ha, rfl⟩ := mem_image.mp hx
      have ht : a < 19 := mem_range.mp (mem_product.mp ha).1
      have hy : y + 2 ≤ 2 * p := bound y (mem_product.mp ha).2
      rw [scale]
      change a * (10 * p + 1) + 10 * y + 2 ≤ _
      nlinarith [Nat.mul_le_mul_right (10*p+1) (show a ≤ 18 by omega)]
    · rw [card_image_iff.mpr inj, card_product, card_range, size, pow_succ, mul_comm]
    · rw [filter_image, card_image_iff.mpr (inj.mono (filter_subset _ _))]
      let hi := Icc 10 18 ×ˢ S
      let mid := ({9} : Finset ℕ) ×ˢ (S.filter fun y => p ≤ y)
      have eq : R.filter (fun z => 10 ^ (2 * (e + 1)) ≤ F z) = hi ∪ mid := by
        ext ⟨a,y⟩
        simp only [scale, R, hi, mid, mem_filter, mem_union, mem_product, mem_range,
          mem_Icc, mem_singleton, F]
        by_cases h : y ∈ S
        · have hy : y + 2 ≤ 2 * p := bound y h
          simp only [h, and_true, true_and]
          by_cases ha : a ≥ 10
          · have hlarge : 100 * p ≤ a * (10 * p + 1) + 10 * y := by nlinarith
            omega
          by_cases h9 : a = 9
          · subst a; omega
          have hsmall : a * (10 * p + 1) + 10 * y < 100 * p := by
            nlinarith [Nat.mul_le_mul_right (10*p+1) (show a ≤ 8 by omega)]
          omega
        · simp [h]
      have dis : Disjoint hi mid := by
        apply disjoint_left.mpr
        intro z h k
        have := (mem_Icc.mp (mem_product.mp h).1).1
        have := mem_singleton.mp (mem_product.mp k).1
        omega
      rw [eq, card_union_of_disjoint dis, card_product, card_product, card_singleton,
        show (Icc 10 18 : Finset ℕ).card = 9 by decide, size, pow_succ]
      unfold p
      omega

/-- With zero as the most significant digit this side is too small to
reach a tenth of the threshold. -/
theorem zero_end (L : List ℕ) (hd : ∀ a ∈ L, a < 10) (h : L ≠ [])
    (hz : L.getLast h = 0) : 10 * Nat.ofDigits 10 L < 10 ^ L.length := by
  have eq := List.dropLast_append_getLast h
  rw [hz] at eq
  have lt : Nat.ofDigits 10 L.dropLast < 10 ^ L.dropLast.length :=
    Nat.ofDigits_lt_base_pow_length (by decide)
      (fun a ha => hd a (by rw [← eq]; exact List.mem_append_left _ ha))
  have len := congrArg List.length eq
  simp only [List.length_append, List.length_singleton] at len
  have val := congrArg (Nat.ofDigits 10) eq
  rw [Nat.ofDigits_append_zero] at val
  rw [← len, pow_succ', ← val]
  exact Nat.mul_lt_mul_of_pos_left lt (by decide)

/-- At least one orientation has a nonzero leading digit. Reversal does
not change the value of the sum, so padding generates no spurious crossing. -/
theorem unpad (L : List ℕ) (hd : ∀ a ∈ L, a < 10)
    (hc : 10 ^ L.length ≤ Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse) :
    ∃ n < 10 ^ L.length, lychrelStep n = Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse := by
  have use_side (M : List ℕ) (dm : ∀ a ∈ M, a < 10)
      (h : ∀ h : M ≠ [], M.getLast h ≠ 0) :
      ∃ n < 10 ^ M.length, lychrelStep n = Nat.ofDigits 10 M + Nat.ofDigits 10 M.reverse := by
    refine ⟨_, Nat.ofDigits_lt_base_pow_length (by decide : 1 < (10 : ℕ)) dm, ?_⟩
    unfold lychrelStep rev10 base
    rw [Nat.digits_ofDigits 10 (by decide) M dm h]
  by_cases h : ∀ h : L ≠ [], L.getLast h ≠ 0
  · exact use_side L hd h
  push Not at h
  obtain ⟨ne, hz⟩ := h
  have dr : ∀ a ∈ L.reverse, a < 10 := fun a ha => hd a (List.mem_reverse.mp ha)
  have hr : ∀ h : L.reverse ≠ [], L.reverse.getLast h ≠ 0 := by
    intro nr zr
    have hl := zero_end L hd ne hz
    have ht := zero_end L.reverse dr nr zr
    rw [List.length_reverse] at ht
    omega
  simpa only [List.length_reverse, List.reverse_reverse, Nat.add_comm] using use_side L.reverse dr hr

theorem width {n d : ℕ} (hn : n < 10 ^ d) (hy : 10 ^ d ≤ lychrelStep n) :
    (Nat.digits 10 n).length = d := by
  have h := (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) n).mpr hn
  refine le_antisymm h ?_
  by_contra! lt
  let L := Nat.digits 10 n
  have hi : 10 ^ (L.length + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) lt
  have l : n < 10 ^ L.length :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) n).mp le_rfl
  have r : rev10 n < 10 ^ L.reverse.length :=
    Nat.ofDigits_lt_base_pow_length (by decide : 1 < (10 : ℕ))
      (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at r
  rw [pow_succ] at hi
  unfold lychrelStep at hy
  omega

theorem crossing_count : H1 := by
  intro e
  obtain ⟨S, mem, _, _, cnt⟩ := padded e
  refine ⟨S.filter (fun x => 10 ^ (2 * e) ≤ x), cnt, ?_⟩
  intro y
  rw [mem_filter, mem]
  constructor
  · rintro ⟨⟨L, len, dig, rfl⟩, high⟩
    exact ⟨high, by rw [← len] at high ⊢; exact unpad L dig high⟩
  · rintro ⟨high, n, hn, rfl⟩
    refine ⟨⟨Nat.digits 10 n, width hn high, fun _ hx => Nat.digits_lt_base (by decide) hx, ?_⟩,
      high⟩
    rw [Nat.ofDigits_digits]
    rfl

/-- First crossing, as in R2 by Ho2ru, here by induction on the distance
to the threshold.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LychrelNumbers.no_lychrel_numbers_base10.R1.H2.R2.lean -/
theorem reach (B n : ℕ) (hn : 0 < n) (hb : n < B) :
    ∃ i, lychrelStep^[i] n < B ∧ B ≤ lychrelStep (lychrelStep^[i] n) := by
  by_cases h : B ≤ lychrelStep n
  · exact ⟨0, hb, h⟩
  have inc : n < lychrelStep n := by
    have ne := Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr hn.ne'
    have nz := Nat.getLast_digit_ne_zero 10 hn.ne'
    apply Nat.lt_add_of_pos_right
    change 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
    rw [← List.dropLast_append_getLast ne, List.reverse_append]
    exact (Nat.pos_of_ne_zero nz).trans_le (Nat.le_add_right _ _)
  obtain ⟨i, lo, hi⟩ := reach B (lychrelStep n) (hn.trans inc) (by omega)
  exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact ⟨lo, hi⟩⟩
termination_by B - n
decreasing_by omega

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1.H2 := by
  intro census enough n hn _
  obtain ⟨e, he, A, ha, good⟩ := enough (n + 1)
  obtain ⟨T, ht, mem⟩ := census e
  have sub : A ⊆ T := fun y hy => (mem y).mpr ⟨(good y hy).1, (good y hy).2.1⟩
  have eq : A = T := eq_of_subset_of_card_le sub (by omega)
  have start : n < 10 ^ (2 * e) :=
    (show n < 2 * e by omega).trans (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide) _))
  obtain ⟨i, lo, hi⟩ := reach _ _ hn start
  have hit : lychrelStep (lychrelStep^[i] n) ∈ A := by
    rw [eq, mem]
    exact ⟨hi, _, lo, rfl⟩
  obtain ⟨k, hk⟩ := (good _ hit).2.2
  exact ⟨k + (i + 1), by rw [Function.iterate_add_apply, Function.iterate_succ_apply']; exact hk⟩

/-- In particular the count threshold does not demand anything stronger
than the given universal assertion. -/
theorem necessary (h : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1.H2) : H2 := by
  intro E
  obtain ⟨T, ht, mem⟩ := crossing_count E
  refine ⟨E, le_rfl, T, ht.ge, ?_⟩
  intro y hy
  obtain ⟨lo, src⟩ := (mem y).mp hy
  refine ⟨lo, src, ?_⟩
  by_cases eq : y = 56
  · subst y
    exact eventually_palindrome_56
  exact h y (lt_of_lt_of_le (by positivity) lo) eq

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R3
