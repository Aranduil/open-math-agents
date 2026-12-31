import OMAReductions.R_oeis_a182003_R1

-- Reduction oeis-a182003.R1.H2.R1 of step oeis-a182003.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a182003_R1_H2_R1

open OMA.S_oeis_a182003
open Finset

/-
Use signed prefix sums starting at zero. The distance between two points
is the alternating prime sum between their indices. For the prefix idea
see Zhi-Wei Sun, On functions taking only prime values, Lemma 4.4, and
altSum_eq_altPref in proofs/oeis-a182003.R1.H1.lean (2b01440a, line 318).

Group the desired distances into intervals cut at ceil(t²/64), then
separate the two parities. Each block uses a single prime cutoff 11u/5
at its left edge. The first block starts at 2998 and includes 3001.

Write L for the size of a parity block B, M for the number of ordered
pairs of prefix points with positive difference in B, and E for the number
of ordered pairs of those pairs with equal difference. If r counts pairs
by difference, then M is its sum, E is its sum of squares, and
E - M²/L is the sum of squared deviations from the mean.
The two bounds below concern only block totals. They imply coverage
because any missing value would force M² ≤ (L - 1) E.
-/

lemma collision_count {α : Type} (P : Finset α) (f : α → ℕ) (B : Finset ℕ)
    (hmap : ∀ x ∈ P, f x ∈ B) :
    (∑ x ∈ P, (P.filter fun y => f y = f x).card) =
      ∑ d ∈ B, ((P.filter fun y => f y = d).card)^2 := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ _x ∈ P.filter (fun x => f x = d), (P.filter fun y => f y = d).card := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = _ := by simp [sq]

/-- Deleting one unused value leaves at most L - 1 fibers for Cauchy-Schwarz. -/
lemma no_hit_bound {α : Type} (P : Finset α) (f : α → ℕ) (B : Finset ℕ)
    (hmap : ∀ x ∈ P, f x ∈ B) (n : ℕ) (hn : n ∈ B) (hno : ¬ ∃ x ∈ P, f x = n) :
    P.card ^ 2 ≤ (B.card - 1) * (∑ x ∈ P, (P.filter fun y => f y = f x).card) := by
  have hm : ∀ x ∈ P, f x ∈ B.erase n := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => hno ⟨x, hx, e⟩, hmap x hx⟩
  rw [collision_count P f (B.erase n) hm, ← card_erase_of_mem hn,
      card_eq_sum_card_fiberwise hm]
  exact sq_sum_le_card_mul_sum_sq

lemma moment_contradiction {L M E U D : ℕ} (hL : 0 < L)
    (hm : L * D ≤ U * M)
    (he : U^2 * (L * E) < U^2 * M^2 + L * D^2)
    (hn : M^2 ≤ (L - 1) * E) : False := by
  have hne : M^2 + E ≤ L * E := by
    calc
      M^2 + E ≤ (L - 1) * E + E := by omega
      _ = L * E := by rw [← Nat.succ_mul, show (L - 1).succ = L by omega]
  have hlt : U^2 * E < L * D^2 := by
    have h := Nat.mul_le_mul_left (U^2) hne
    rw [mul_add] at h
    exact lt_of_add_lt_add_left (lt_of_le_of_lt h he)
  have hc : (L * D)^2 < (L * D)^2 := by
    calc
      (L * D)^2 ≤ (U * M)^2 := Nat.pow_le_pow_left hm _
      _ = U^2 * M^2 := mul_pow _ _ _
      _ ≤ U^2 * (L * E) := Nat.mul_le_mul_left _ (by omega)
      _ = L * (U^2 * E) := by ring
      _ < L * (L * D^2) := Nat.mul_lt_mul_of_pos_left hlt hL
      _ = (L * D)^2 := by ring
  exact lt_irrefl _ hc

lemma covers {α : Type} (P : Finset α) (f : α → ℕ) (B : Finset ℕ)
    (hmap : ∀ x ∈ P, f x ∈ B) (n : ℕ) (hn : n ∈ B)
    {U D : ℕ} (hm : B.card * D ≤ U * P.card)
    (he : U^2 * (B.card * ∑ x ∈ P, (P.filter fun y => f y = f x).card) <
      U^2 * P.card^2 + B.card * D^2) :
    ∃ x ∈ P, f x = n := by
  by_contra hno
  exact moment_contradiction (Finset.card_pos.mpr ⟨n, hn⟩) hm he
    (no_hit_bound P f B hmap n hn hno)

lemma in_block (n : ℕ) (hn : 3000 < n) :
    let t := Nat.sqrt (64 * n)
    438 ≤ t ∧ (t^2 + 63) / 64 ≤ n ∧ n < ((t + 1)^2 + 63) / 64 := by
  let t := Nat.sqrt (64 * n)
  have hl : t^2 ≤ 64 * n := Nat.sqrt_le' _
  have hu : 64 * n < (t + 1)^2 := Nat.lt_succ_sqrt' _
  refine ⟨?_, ?_, ?_⟩
  · change 438 ≤ t
    by_contra! h
    have := Nat.pow_le_pow_left (show t + 1 ≤ 438 by omega) 2
    omega
  · change (t^2 + 63) / 64 ≤ n
    omega
  · change n < ((t + 1)^2 + 63) / 64
    omega

lemma alt_same (k : ℕ) : altSum k k = (p k : ℤ) := by
  simp [altSum]

lemma alt_next {j k : ℕ} (hj : j ≤ k + 1) :
    altSum j (k + 1) = (p (k + 1) : ℤ) - altSum j k := by
  unfold altSum
  rw [show Icc j (k + 1) = insert (k + 1) (Icc j k) by ext i; simp; omega,
    sum_insert (by simp)]
  simp only [Nat.sub_self, pow_zero, one_mul, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [show k + 1 - i = k - i + 1 by have := (mem_Icc.mp hi).2; omega, pow_succ]
  ring

lemma p_inc {a b : ℕ} (ha : 1 ≤ a) (h : a < b) : p a < p b := by
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show a - 1 < b - 1 by omega)

lemma alt_bounds {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    0 < altSum j k ∧ altSum j k ≤ (p k : ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with he | hl
    · rw [he, alt_same]
      have hp : 0 < p (k + 1) := (Nat.prime_nth_prime _).pos
      omega
    · have hh := ih (by omega)
      have hp := p_inc (a := k) (b := k + 1) (by omega) (by omega)
      rw [alt_next hjk]
      omega

/-- The index of the right endpoint determines the sign of the increment. -/
lemma oriented (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 1) = w k + (-1 : ℤ)^k * (p (k + 1) : ℤ)) {i k : ℕ} (hi : i ≤ k) :
    w k - w i = (-1 : ℤ) ^ (k - 1) * altSum (i + 1) k := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    simp [this, altSum]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with h | h
    · simp [h, altSum]
    have hik : i ≤ k := by omega
    rw [hw, alt_next (by omega), Nat.add_sub_cancel]
    by_cases eq : k = 0
    · have : i = 0 := by omega
      simp [eq, this, altSum]
    have hs : (-1 : ℤ)^k = (-1 : ℤ)^(k - 1) * (-1) :=
      by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hs]
    linear_combination ih hik

lemma separation (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 1) = w k + (-1 : ℤ)^k * (p (k + 1) : ℤ)) {i k : ℕ} (h : i < k) :
    |w k - w i| = altSum (i + 1) k := by
  have hp := (alt_bounds (j := i + 1) (k := k) (by omega) (by omega)).1
  rw [oriented w hw h.le, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos hp]

/-- Sort the two indices and use the prime cutoff at the larger index. -/
lemma of_distance (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 1) = w k + (-1 : ℤ)^k * (p (k + 1) : ℤ))
    {i j k n : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hn : 0 < n) (hb : 5 * p k ≤ 11 * n) (h : |w j - w i| = n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ altSum a b = n ∧ (p b : ℝ) ≤ 2.2 * n := by
  have aux : ∀ a b, a < b → b ≤ k → |w b - w a| = n →
      ∃ s t : ℕ, 1 ≤ s ∧ s ≤ t ∧ altSum s t = n ∧ (p t : ℝ) ≤ 2.2 * n := by
    intro a b hab hbk heq
    refine ⟨a + 1, b, by omega, by omega, (separation w hw hab).symm.trans heq, ?_⟩
    have hp : p b ≤ p k := by
      rcases Nat.eq_or_lt_of_le hbk with e | lt
      · exact e ▸ le_rfl
      · exact (p_inc (by omega) lt).le
    have h' : (5 : ℝ) * p b ≤ 11 * n := by exact_mod_cast (show 5 * p b ≤ 11 * n by omega)
    linarith
  rcases lt_trichotomy i j with h' | h' | h'
  · exact aux i j h' hj h
  · simp [h'] at h
    omega
  · rw [abs_sub_comm] at h
    exact aux j i h' hi h

/-- Lower bound for the total number of pairs in the block. This can also
be counted by summing the sizes of the intersections of W with y + B over
all y in W. The scale for the mean is D / (14u). -/
def H1 : Prop :=
  ∀ t b : ℕ, 438 ≤ t → b < 2 →
    let u := (t^2 + 63) / 64
    let v := ((t + 1)^2 + 63) / 64
    let K := Nat.count Nat.Prime (11 * u / 5 + 1)
    let w := fun j : ℕ => ∑ i ∈ Icc 1 j, (-1 : ℤ)^(i - 1) * (p i : ℤ)
    let W := (range (K + 1)).image w
    let B := (Ico u v).filter fun d => d % 2 = b
    let f := fun z : ℤ × ℤ => (z.1 - z.2).toNat
    let P := (W ×ˢ W).filter fun z => f z ∈ B
    let D := (1 + 2 * b) * (K + 1)^2
    B.card * D ≤ (14 * u) * P.card

/-- Upper bound for the centered second moment. The equal-difference
count E can also be obtained by summing the pairwise intersection sizes
of the sets of shifts in B taking a given point of W back into W. -/
def H2 : Prop :=
  ∀ t b : ℕ, 438 ≤ t → b < 2 →
    let u := (t^2 + 63) / 64
    let v := ((t + 1)^2 + 63) / 64
    let K := Nat.count Nat.Prime (11 * u / 5 + 1)
    let w := fun j : ℕ => ∑ i ∈ Icc 1 j, (-1 : ℤ)^(i - 1) * (p i : ℤ)
    let W := (range (K + 1)).image w
    let B := (Ico u v).filter fun d => d % 2 = b
    let f := fun z : ℤ × ℤ => (z.1 - z.2).toNat
    let P := (W ×ˢ W).filter fun z => f z ∈ B
    let D := (1 + 2 * b) * (K + 1)^2
    let E := ∑ x ∈ P, (P.filter fun y => f y = f x).card
    (14 * u)^2 * (B.card * E) < (14 * u)^2 * P.card^2 + B.card * D^2

theorem main : H1 → H2 → OMA.R_oeis_a182003_R1.H2 := by
  intro hmass henergy n hn
  let t := Nat.sqrt (64 * n)
  let b := n % 2
  obtain ⟨ht, hlow, hhigh⟩ := in_block n hn
  have hb : b < 2 := Nat.mod_lt _ (by decide)
  let u := (t^2 + 63) / 64
  let v := ((t + 1)^2 + 63) / 64
  let K := Nat.count Nat.Prime (11 * u / 5 + 1)
  let w := fun j : ℕ => ∑ i ∈ Icc 1 j, (-1 : ℤ)^(i - 1) * (p i : ℤ)
  let W := (range (K + 1)).image w
  let B := (Ico u v).filter fun d => d % 2 = b
  let f := fun z : ℤ × ℤ => (z.1 - z.2).toNat
  let P := (W ×ˢ W).filter fun z => f z ∈ B
  let D := (1 + 2 * b) * (K + 1)^2
  have hmem : n ∈ B := mem_filter.mpr ⟨mem_Ico.mpr ⟨hlow, hhigh⟩, rfl⟩
  have hmap : ∀ z ∈ P, f z ∈ B := fun _ h => (mem_filter.mp h).2
  obtain ⟨⟨x, y⟩, hp, hd⟩ := covers P f B hmap n hmem (U := 14 * u) (D := D)
    (hmass t b ht hb) (henergy t b ht hb)
  have hxy : x ∈ W ∧ y ∈ W := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hxy.1
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hxy.2
  have hij : |w j - w i| = (n : ℤ) := by
    change (w j - w i).toNat = n at hd
    rw [abs_of_pos (by omega : 0 < w j - w i)]
    omega
  have hw : ∀ k, w (k + 1) = w k + (-1 : ℤ)^k * (p (k + 1) : ℤ) := by
    intro k
    unfold w
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
  have hki : i ≤ K := Nat.le_of_lt_succ (mem_range.mp hi)
  have hkj : j ≤ K := Nat.le_of_lt_succ (mem_range.mp hj)
  have hK : 0 < K := by
    by_contra! he
    rw [show i = j by omega, sub_self, abs_zero] at hij
    omega
  have he : p K < 11 * u / 5 + 1 := Nat.nth_lt_of_lt_count (show K - 1 < K by omega)
  have hl : u ≤ n := hlow
  exact of_distance w hw hki hkj (by omega) (by omega) hij

end OMA.R_oeis_a182003_R1_H2_R1
