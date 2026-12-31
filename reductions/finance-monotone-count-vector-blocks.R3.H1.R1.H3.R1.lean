import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H1_R1
import Mathlib

/-!
# Bounding width, rows and the uniform boundary in the high-mean short-support case

Reduction of `finance-monotone-count-vector-blocks.R3.H1.R1.H3`.
Credit: @CainMinami

In the short-support high-mean regime (`K + 1 < m`, `2 * n < c`, `K ≤ c`), projecting any
equal-sum block partition onto elements `≥ 3` satisfies all five conditions of `H3`. Working
directly with block partitions of `countMultiset K y`, we discharge four infinite regimes
unconditionally:

1. Trimming trailing zeros (`L ≤ K`, `y L > 0`) and monotonicity force `2 * c ≤ L * n` and `5 ≤ L`.
   Sparse high-element profiles (`∑ v ∈ range (L - 2), y (3 + v) ≤ m`) are closed directly by
   `OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.sparse`.
2. The entire uniform boundary `2 * c = L * n` (which includes all `n = 2`) forces `y` to be
   constant on `0..L`. Even `n` is closed by opposite pairing; odd `n ≥ 3` (forcing even `L`)
   is closed by reducing to primitive blocks of size `n = g * s` across `r = (L + 1) / g` rows
   using quotient-remainder coordinates and three cyclic permutations plus complementary pairs.
3. Large odd-index pair stock (`∑ i < (L + 1) / 2, y (2 * i + 1) / m ≥ L - 1`, adapted from
   @Alex-Bouchet in `reductions/finance-monotone-count-vector-blocks.R2.lean`) and constant-column
   peeling unconditionally reduce the row width to `3 ≤ n ≤ 4 * L - 5`.
4. Large row counts (`4 * m > L ^ 2 * (L + 1) ^ 2 * (L + 2)`) yield a doubled two-staircase
   decomposition `y = 2 * x + z` with `2 * r + L + 1 < m`. The doubled component `2 * x` has
   top multiplicity at least 2, so if `2 * r ≤ L_x + 1` it is solved unconditionally by peeling
   two intervals via `R3` and @dataventurex's two-permutation equalization (`R3.H3`), while if
   `L_x + 1 < 2 * r` both `2 * x` and `z` remain in the short-support regime and close by strong
   induction on `m`.

What remains is finite for each support bound `L ≥ 5`, split into the saturated boundary
`H1` (`c = L`, where `2 * n < L`) and the strict-slack core `H2` (`L < c`, `2 * c < L * n`).
-/

open Finset
open OMA.S_finance_monotone_count_vector_blocks
namespace OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1_H3_R1

/-- Saturated high-mean short-support core (`c = L`): every copy of `L` fills a row. -/
def H1 : Prop :=
  ∀ n L m : ℕ, 3 ≤ n → 5 ≤ L → 2 * n < L → L + 1 < m →
    4 * m ≤ L ^ 2 * (L + 1) ^ 2 * (L + 2) →
    ∀ y : ℕ → ℕ, 0 < y L → (∀ v < L, y (v + 1) ≤ y v) →
      ∑ v ∈ range (L + 1), y v = n * m →
      ∑ v ∈ range (L + 1), v * y v = L * m →
      m < (∑ v ∈ range (L - 2), y (3 + v)) →
      y 0 < y 1 + m →
      (∑ i ∈ range ((L + 1) / 2), y (2 * i + 1) / m) < L - 1 →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ 2 * r + L + 1 < m ∧
        (∀ v ≤ L, y v = 2 * x v + z v) ∧
        (∀ v < L, x (v + 1) ≤ x v) ∧ (∀ v < L, z (v + 1) ≤ z v) ∧
        ∑ v ∈ range (L + 1), x v = n * r ∧ ∑ v ∈ range (L + 1), v * x v = L * r) →
      ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n L L (B i)) ∧
        ∑ i, B i = countMultiset L y

/-- Slack high-mean short-support core (`L < c`), strictly below the uniform boundary. -/
def H2 : Prop :=
  ∀ n L m c : ℕ, 3 ≤ n → n + 5 ≤ 4 * L → 5 ≤ L → L + 1 < m →
    4 * m ≤ L ^ 2 * (L + 1) ^ 2 * (L + 2) → L < c → 2 * n < c → 2 * c < L * n →
    ∀ y : ℕ → ℕ, 0 < y L → (∀ v < L, y (v + 1) ≤ y v) →
      ∑ v ∈ range (L + 1), y v = n * m →
      ∑ v ∈ range (L + 1), v * y v = c * m →
      m < (∑ v ∈ range (L - 2), y (3 + v)) →
      (∀ v ≤ L, L + v ≤ c → 2 * (n - 1) < c - v → m ≤ y v → v < L ∧ y v < y (v + 1) + m) →
      (∑ i ∈ range ((L + 1) / 2), y (2 * i + 1) / m) < L - 1 →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ 2 * r + L + 1 < m ∧
        (∀ v ≤ L, y v = 2 * x v + z v) ∧
        (∀ v < L, x (v + 1) ≤ x v) ∧ (∀ v < L, z (v + 1) ≤ z v) ∧
        ∑ v ∈ range (L + 1), x v = n * r ∧ ∑ v ∈ range (L + 1), v * x v = c * r) →
      ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n L c (B i)) ∧
        ∑ i, B i = countMultiset L y

/-! ### Section 1: Projection from full blocks to high-element tags -/

lemma filter_sum_finset {α ι : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.filter_add, ih]

private lemma filter_replicate_eq {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (n : ℕ) (a : α) :
    (Multiset.replicate n a).filter p = if p a then Multiset.replicate n a else 0 := by
  apply Multiset.ext.mpr
  intro w
  rw [Multiset.count_filter]
  by_cases hpa : p a
  · rw [if_pos hpa, Multiset.count_replicate]
    by_cases hwa : a = w
    · subst hwa; simp [hpa]
    · simp [hwa]
  · rw [if_neg hpa, Multiset.count_zero, Multiset.count_replicate]
    by_cases hwa : a = w
    · subst hwa; simp [hpa]
    · simp [hwa]

private lemma count_countMultiset (K w : ℕ) (y : ℕ → ℕ) :
    Multiset.count w (countMultiset K y) = if w ≤ K then y w else 0 := by
  unfold countMultiset
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases hw : w ≤ K
  · rw [if_pos hw, sum_eq_single w]
    · simp
    · intro b _ hb; simp [hb]
    · intro hw'; exact (hw' (mem_range.mpr (by omega))).elim
  · rw [if_neg hw]
    exact sum_eq_zero fun b hb => if_neg (by have := mem_range.mp hb; omega)

private lemma project_to_H3 {n k m c : ℕ} {y : ℕ → ℕ}
    (B : Fin m → Multiset ℕ)
    (hB : ∀ i, IsBlock n (k + 2) c (B i))
    (hsum : ∑ i, B i = countMultiset (k + 2) y) :
    ∃ t : Fin m → Multiset ℕ,
      (∑ i, t i) = ∑ v ∈ range k, Multiset.replicate (y (3 + v)) (3 + v) ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c - (t i).sum) % 2) ≤ y 1 ∧
      (∑ i, ((n - (t i).card) - (c - (t i).sum))) ≤ y 0 ∧
      (∀ i, c + 2 * (t i).card ≤ 2 * n + (t i).sum) := by
  let t : Fin m → Multiset ℕ := fun i => (B i).filter (3 ≤ ·)
  let a : Fin m → ℕ := fun i => Multiset.count 0 (B i)
  let b : Fin m → ℕ := fun i => Multiset.count 1 (B i)
  let d : Fin m → ℕ := fun i => Multiset.count 2 (B i)
  have hdecomp : ∀ i : Fin m,
      t i + (Multiset.replicate (a i) 0 + Multiset.replicate (b i) 1 +
        Multiset.replicate (d i) 2) = B i := by
    intro i
    apply Multiset.ext.mpr
    intro w
    simp only [t, a, b, d, Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    rcases w with _ | _ | _ | w
    · simp
    · simp
    · simp
    · simp [show 3 ≤ w + 3 by omega]
  have hrow : ∀ i : Fin m,
      (t i).card + a i + b i + d i = n ∧ (t i).sum + b i + 2 * d i = c := by
    intro i
    have hcard := congrArg Multiset.card (hdecomp i)
    have hwt := congrArg Multiset.sum (hdecomp i)
    rw [(hB i).1] at hcard
    rw [(hB i).2.2] at hwt
    simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
      Multiset.sum_replicate, smul_eq_mul, mul_zero, mul_one] at hcard hwt
    constructor <;> omega
  have ha_tot : ∑ i, a i = y 0 := by
    have h0 := congrArg (Multiset.count 0) hsum
    rw [Multiset.count_sum', count_countMultiset] at h0
    simpa [a] using h0
  have hb_tot : ∑ i, b i = y 1 := by
    have h1 := congrArg (Multiset.count 1) hsum
    rw [Multiset.count_sum', count_countMultiset] at h1
    simpa [b] using h1
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · have hf : ∑ i, t i = (countMultiset (k + 2) y).filter (3 ≤ ·) := by
      rw [← hsum, filter_sum_finset]
    rw [hf, ← OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.expand k y]
    rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, filter_sum_finset]
    have h0 : (Multiset.replicate (y 0) 0).filter (3 ≤ ·) = 0 := by
      rw [filter_replicate_eq]; simp
    have h1 : (Multiset.replicate (y 1) 1).filter (3 ≤ ·) = 0 := by
      rw [filter_replicate_eq]; simp
    have h2 : (Multiset.replicate (y 2) 2).filter (3 ≤ ·) = 0 := by
      rw [filter_replicate_eq]; simp
    rw [h0, h1, h2, zero_add, zero_add, zero_add]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_replicate_eq, if_pos (by omega)]
  · intro i
    have := (hrow i).2
    omega
  · calc
      ∑ i, (c - (t i).sum) % 2 ≤ ∑ i, b i := by
        refine sum_le_sum fun i _ => ?_
        have := (hrow i).2
        omega
      _ = y 1 := hb_tot
  · calc
      ∑ i, ((n - (t i).card) - (c - (t i).sum)) ≤ ∑ i, a i := by
        refine sum_le_sum fun i _ => ?_
        have := hrow i
        omega
      _ = y 0 := ha_tot
  · intro i
    have := hrow i
    omega

/-! ### Section 2: Monotone mean bound, trimming, and the uniform boundary -/

private lemma abel_linear (L : ℕ) (y : ℕ → ℕ) (hy : ∀ v < L, y (v + 1) ≤ y v) :
    (∑ j ∈ range L, (j + 1) * (y j - y (j + 1))) + L * y L = ∑ v ∈ range L, y v := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprev := ih (fun v hv => hy v (by omega))
    have hle := hy L (by omega)
    rw [sum_range_succ (fun j => (j + 1) * (y j - y (j + 1))), sum_range_succ y]
    zify [hle] at hprev ⊢
    linarith

private lemma mono_avg_identity (L : ℕ) (y : ℕ → ℕ) (hy : ∀ v < L, y (v + 1) ≤ y v) :
    2 * (∑ v ∈ range (L + 1), v * y v) +
      ∑ j ∈ range L, (j + 1) * (L - j) * (y j - y (j + 1)) =
    L * (∑ v ∈ range (L + 1), y v) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprev := ih (fun v hv => hy v (by omega))
    have hab := abel_linear (L + 1) y hy
    rw [sum_range_succ (fun v => v * y v) (L + 1)]
    rw [sum_range_succ (fun j => (j + 1) * (L + 1 - j) * (y j - y (j + 1))) L]
    have hsplit : ∑ j ∈ range L, (j + 1) * (L + 1 - j) * (y j - y (j + 1)) =
        (∑ j ∈ range L, (j + 1) * (L - j) * (y j - y (j + 1))) +
        ∑ j ∈ range L, (j + 1) * (y j - y (j + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjL : j < L := mem_range.mp hj
      have hsub : L + 1 - j = (L - j) + 1 := by omega
      rw [hsub]
      ring
    rw [hsplit]
    rw [sum_range_succ (fun j => (j + 1) * (y j - y (j + 1))) L] at hab
    rw [sum_range_succ y (L + 1)]
    simp only [show L + 1 - L = 1 by omega, mul_one]
    have hL1 : y (L + 1) ≤ y L := hy L (by omega)
    zify [hL1] at hprev hab ⊢
    linarith

private lemma mono_avg_le {n L m c : ℕ} (hm : 1 ≤ m) (y : ℕ → ℕ)
    (hy : ∀ v < L, y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (L + 1), y v = n * m)
    (wt : ∑ v ∈ range (L + 1), v * y v = c * m) :
    2 * c ≤ L * n := by
  have hid := mono_avg_identity L y hy
  rw [mass, wt] at hid
  apply Nat.le_of_mul_le_mul_right _ hm
  have h1 : 2 * (c * m) = 2 * c * m := by ring
  have h2 : L * (n * m) = L * n * m := by ring
  omega

private lemma mono_uniform_of_eq {n L m c : ℕ} (y : ℕ → ℕ)
    (hy : ∀ v < L, y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (L + 1), y v = n * m)
    (wt : ∑ v ∈ range (L + 1), v * y v = c * m)
    (heq : 2 * c = L * n) :
    ∀ v ≤ L, y v = y 0 := by
  have hid := mono_avg_identity L y hy
  rw [mass, wt] at hid
  have hz : ∑ j ∈ range L, (j + 1) * (L - j) * (y j - y (j + 1)) = 0 := by
    have hmul : 2 * (c * m) = L * (n * m) := by
      calc
        2 * (c * m) = (2 * c) * m := by ring
        _ = (L * n) * m := by rw [heq]
        _ = L * (n * m) := by ring
    omega
  have hstep : ∀ j < L, y (j + 1) = y j := by
    intro j hj
    have hterm := (sum_eq_zero_iff.mp hz) j (mem_range.mpr hj)
    have hpos : 0 < (j + 1) * (L - j) := Nat.mul_pos (by omega) (by omega)
    have hdiff : y j - y (j + 1) = 0 := by
      rcases Nat.mul_eq_zero.mp hterm with h | h
      · omega
      · exact h
    have hle := hy j hj
    omega
  intro v hv
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [hstep v (by omega), ih (by omega)]

private lemma pairCover_uniform (L M a : ℕ) (ha : (L + 1) * a = 2 * M) :
    ∑ i ∈ range M, (({i % (L + 1)} : Multiset ℕ) + {L - i % (L + 1)}) =
    countMultiset L (fun _ => a) := by
  let u : ℕ → Multiset ℕ := fun i => {i % (L + 1)}
  have hcyc : ∀ k : ℕ, ∑ i ∈ range ((L + 1) * k), u i = countMultiset L (fun _ => k) := by
    intro k
    induction k with
    | zero => simp [countMultiset]
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      have h1 : ∑ i ∈ range (L + 1), u ((L + 1) * k + i) = countMultiset L (fun _ => 1) := by
        unfold countMultiset u
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hi), Multiset.replicate_one]
      rw [h1]
      unfold countMultiset
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← Multiset.replicate_add]
  have hrev : ∀ k : ℕ, ∑ i ∈ range k, ({L - i % (L + 1)} : Multiset ℕ) =
      ∑ i ∈ range k, ({L - i % (L + 1)} : Multiset ℕ) := fun _ => rfl
  apply Multiset.ext.mpr
  intro w
  rw [sum_add_distrib]
  simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_singleton, count_countMultiset]
  by_cases hw : w ≤ L
  · rw [if_pos hw]
    have hcount_mod : ∀ (k r : ℕ), r ≤ L →
        (∑ i ∈ range ((L + 1) * k), if r = i % (L + 1) then 1 else 0) = k := by
      intro k r hr
      have hc := congrArg (Multiset.count r) (hcyc k)
      rw [Multiset.count_sum', count_countMultiset, if_pos hr] at hc
      simpa [u, Multiset.count_singleton] using hc
    rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hM : M = (L + 1) * t := by
        rw [ht] at ha
        have : 2 * M = 2 * ((L + 1) * t) := by linarith
        omega
      rw [hM, hcount_mod t w hw]
      have hrev_eq : (∑ i ∈ range ((L + 1) * t), if w = L - i % (L + 1) then 1 else 0) =
          ∑ i ∈ range ((L + 1) * t), if L - w = i % (L + 1) then 1 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        have hlt : i % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
        have hiff : w = L - i % (L + 1) ↔ L - w = i % (L + 1) := by omega
        simp [hiff]
      rw [hrev_eq, hcount_mod t (L - w) (by omega)]
      omega
    · have hLodd : (L + 1) % 2 = 0 := by
        rw [ht] at ha
        have : (L + 1) * (2 * t) + (L + 1) = 2 * M := by linarith
        have h2 : 2 * ((L + 1) * t) + (L + 1) = 2 * M := by linarith
        omega
      let h := (L + 1) / 2
      have hL2 : L + 1 = 2 * h := by omega
      have hM : M = (L + 1) * t + h := by
        rw [ht] at ha
        have : 2 * M = 2 * ((L + 1) * t + h) := by nlinarith only [ha, hL2]
        omega
      rw [hM, sum_range_add, sum_range_add, hcount_mod t w hw]
      have hrev1 : (∑ i ∈ range ((L + 1) * t), if w = L - i % (L + 1) then 1 else 0) = t := by
        have hre : (∑ i ∈ range ((L + 1) * t), if w = L - i % (L + 1) then 1 else 0) =
            ∑ i ∈ range ((L + 1) * t), if L - w = i % (L + 1) then 1 else 0 := by
          refine sum_congr rfl fun i _ => ?_
          have hlt : i % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
          have hiff : w = L - i % (L + 1) ↔ L - w = i % (L + 1) := by omega
          simp [hiff]
        rw [hre, hcount_mod t (L - w) (by omega)]
      rw [hrev1]
      have hrem1 : (∑ i ∈ range h, if w = ((L + 1) * t + i) % (L + 1) then 1 else 0) =
          if w < h then 1 else 0 := by
        have hsimp : (∑ i ∈ range h, if w = ((L + 1) * t + i) % (L + 1) then 1 else 0) =
            ∑ i ∈ range h, if w = i then 1 else 0 := by
          refine sum_congr rfl fun i hi => ?_
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)]
        rw [hsimp]
        by_cases hwh : w < h
        · rw [if_pos hwh, sum_eq_single w]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro hw'; exact (hw' (mem_range.mpr hwh)).elim
        · rw [if_neg hwh]
          exact sum_eq_zero fun b hb => if_neg (by have := mem_range.mp hb; omega)
      have hrem2 : (∑ i ∈ range h, if w = L - ((L + 1) * t + i) % (L + 1) then 1 else 0) =
          if h ≤ w then 1 else 0 := by
        have hsimp : (∑ i ∈ range h, if w = L - ((L + 1) * t + i) % (L + 1) then 1 else 0) =
            ∑ i ∈ range h, if L - w = i then 1 else 0 := by
          refine sum_congr rfl fun i hi => ?_
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)]
          have hi' : i < h := mem_range.mp hi
          have hiff : w = L - i ↔ L - w = i := by omega
          simp [hiff]
        rw [hsimp]
        by_cases hwh : h ≤ w
        · rw [if_pos hwh, sum_eq_single (L - w)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro hw'; exact (hw' (mem_range.mpr (by omega))).elim
        · rw [if_neg hwh]
          exact sum_eq_zero fun b hb => if_neg (by have := mem_range.mp hb; omega)
      rw [hrem1, hrem2]
      split_ifs <;> omega
  · rw [if_neg hw]
    have hz1 : (∑ i ∈ range M, if w = i % (L + 1) then 1 else 0) = 0 :=
      sum_eq_zero fun i _ => if_neg (by have := Nat.mod_lt i (show 0 < L + 1 by omega); omega)
    have hz2 : (∑ i ∈ range M, if w = L - i % (L + 1) then 1 else 0) = 0 :=
      sum_eq_zero fun i _ => if_neg (by omega)
    omega

private lemma uniform_even_blocks (t L m a : ℕ) (_ht : 1 ≤ t) (_hm : 1 ≤ m)
    (hmass : (L + 1) * a = 2 * (t * m)) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock (2 * t) L (L * t) (B i)) ∧
      ∑ i, B i = countMultiset L (fun _ => a) := by
  let P : ℕ → Multiset ℕ := fun i => {i % (L + 1)} + {L - i % (L + 1)}
  let B : Fin m → Multiset ℕ := fun i => ∑ j ∈ range t, P (i.val * t + j)
  refine ⟨B, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · simp only [B, Multiset.card_sum, P, Multiset.card_add, Multiset.card_singleton,
        sum_const, card_range, smul_eq_mul]
      ring
    · intro x hx
      obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hx
      simp only [P, Multiset.mem_add, Multiset.mem_singleton] at hj
      have hlt := Nat.mod_lt (i.val * t + j) (show 0 < L + 1 by omega)
      omega
    · simp only [B, Multiset.sum_sum]
      have hP : ∀ u, (P u).sum = L := by
        intro u
        simp only [P, Multiset.sum_add, Multiset.sum_singleton]
        have hlt := Nat.mod_lt u (show 0 < L + 1 by omega)
        omega
      simp only [hP, sum_const, card_range, smul_eq_mul, mul_comm]
  · have hflat : ∀ M : ℕ, (∑ i ∈ range M, ∑ j ∈ range t, P (i * t + j)) = ∑ k ∈ range (M * t), P k := by
      intro M
      induction M with
      | zero => simp
      | succ M ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
    calc
      ∑ i : Fin m, B i = ∑ i ∈ range m, ∑ j ∈ range t, P (i * t + j) :=
        Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range t, P (i * t + j)) m
      _ = ∑ k ∈ range (m * t), P k := hflat m
      _ = ∑ k ∈ range (t * m), P k := by rw [mul_comm]
      _ = countMultiset L (fun _ => a) := pairCover_uniform L (t * m) a hmass

private lemma odd_triple_bij (u : ℕ) :
    Function.Bijective (fun i : Fin (2 * u + 1) =>
      (⟨3 * u - i.val - (i.val + u) % (2 * u + 1), by
        have hi := i.isLt
        by_cases h : i.val ≤ u
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hmod : (i.val + u) % (2 * u + 1) = i.val - u - 1 := by
            have := Nat.mod_eq_sub_mod (show 2 * u + 1 ≤ i.val + u by omega)
            rw [this, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hmod]; omega⟩ : Fin (2 * u + 1))) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro i j hij
  have hv := congrArg Fin.val hij
  dsimp only at hv
  have hi := i.isLt
  have hj := j.isLt
  have hmod : ∀ x : ℕ, x < 2 * u + 1 →
      (x + u) % (2 * u + 1) = if x ≤ u then x + u else x - u - 1 := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hmod i.val hi, hmod j.val hj] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private lemma uniform_odd_primitive (g r s : ℕ) (hg : 1 ≤ g) (hr : r % 2 = 1)
    (_hs : 1 ≤ s) (hn3 : 3 ≤ g * s) (hgs_odd : (g * s) % 2 = 1) :
    ∃ P : Fin r → Multiset ℕ,
      (∀ i, IsBlock (g * s) (g * r - 1) ((g * r - 1) * (g * s) / 2) (P i)) ∧
      ∑ i, P i = countMultiset (g * r - 1) (fun _ => s) := by
  let u := (r - 1) / 2
  have hr_eq : r = 2 * u + 1 := by omega
  have hr_pos : 0 < r := by omega
  let n := g * s
  let rem : Fin n → Fin r → Fin r := fun idx i =>
    if idx.val = 0 then i
    else if idx.val = 1 then ⟨(i.val + u) % r, Nat.mod_lt _ hr_pos⟩
    else if idx.val = 2 then
      ⟨3 * u - i.val - (i.val + u) % r, by
        have hi := i.isLt
        by_cases h : i.val ≤ u
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hm : (i.val + u) % r = i.val - u - 1 := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hm]; omega⟩
    else if (idx.val - 3) % 2 = 0 then i
    else ⟨2 * u - i.val, by have := i.isLt; omega⟩
  have hrem_bij : ∀ idx : Fin n, Function.Bijective (rem idx) := by
    intro idx
    unfold rem
    split_ifs with h0 h1 h2 h3
    · exact Function.bijective_id
    · refine (Finite.injective_iff_bijective).mp ?_
      intro a b hab
      have hv := congrArg Fin.val hab
      dsimp only at hv
      have hmod : ∀ x : ℕ, x < r → (x + u) % r = if x ≤ u then x + u else x - u - 1 := by
        intro x hx
        split_ifs with h
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod a.val a.isLt, hmod b.val b.isLt] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · refine (Finite.injective_iff_bijective).mp ?_
      intro a b hab
      have hbij := odd_triple_bij u
      have hv := congrArg Fin.val hab
      dsimp only at hv
      have eq1 : (⟨a.val, by omega⟩ : Fin (2 * u + 1)) = ⟨b.val, by omega⟩ := by
        apply hbij.1
        apply Fin.ext
        dsimp only
        simpa [hr_eq] using hv
      have hval : a.val = b.val := congrArg (fun x : Fin (2 * u + 1) => x.val) eq1
      exact Fin.ext hval
    · exact Function.bijective_id
    · refine (Finite.injective_iff_bijective).mp ?_
      intro a b hab
      have hv := congrArg Fin.val hab
      dsimp only at hv
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext (by omega)
  let P : Fin r → Multiset ℕ := fun i =>
    ∑ idx : Fin n, {idx.val % g * r + (rem idx i).val}
  refine ⟨P, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · simp [P, Multiset.card_sum, n]
    · intro x hx
      obtain ⟨idx, _, hidx⟩ := Multiset.mem_sum.mp hx
      rw [Multiset.mem_singleton] at hidx
      have hq : idx.val % g < g := Nat.mod_lt _ (by omega)
      have hrm : (rem idx i).val < r := (rem idx i).isLt
      have hmul : (idx.val % g) * r + (rem idx i).val + 1 ≤ g * r := by nlinarith
      omega
    · simp only [P, Multiset.sum_sum, Multiset.sum_singleton, sum_add_distrib]
      have hq_sum : ∑ idx : Fin n, idx.val % g * r = s * r * (g * (g - 1) / 2) := by
        rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun x => x % g)]
        have hmod_sum : ∑ x ∈ range (g * s), x % g = s * (g * (g - 1) / 2) := by
          have h1 : ∀ k : ℕ, ∑ x ∈ range (g * k), x % g = k * ∑ j ∈ range g, j := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Nat.mul_succ, sum_range_add, ih]
              have hstep : ∑ j ∈ range g, (g * k + j) % g = ∑ j ∈ range g, j :=
                sum_congr rfl fun j hj => by
                  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
              rw [hstep]; ring
          rw [h1 s, sum_range_id]
        rw [hmod_sum]; ring
      have hrem_sum : ∑ idx : Fin n, (rem idx i).val = n * u := by
        have hd : ∃ d : ℕ, n = 3 + 2 * d := ⟨(n - 3) / 2, by omega⟩
        obtain ⟨d, hd⟩ := hd
        have hcast : ∑ idx : Fin n, (rem idx i).val =
            ∑ idx : Fin n, if hk : idx.val < n then (rem ⟨idx.val, hk⟩ i).val else 0 :=
          sum_congr rfl fun idx _ => by simp [idx.isLt]
        rw [hcast, Fin.sum_univ_eq_sum_range (fun k =>
          if hk : k < n then (rem ⟨k, hk⟩ i).val else 0)]
        have hrew : ∀ k ∈ range n,
            (if hk : k < n then (rem ⟨k, hk⟩ i).val else 0) =
            if k = 0 then i.val
            else if k = 1 then (i.val + u) % r
            else if k = 2 then 3 * u - i.val - (i.val + u) % r
            else if (k - 3) % 2 = 0 then i.val
            else 2 * u - i.val := by
          intro k hk
          rw [dif_pos (mem_range.mp hk)]
          simp only [rem]
          split_ifs <;> rfl
        rw [sum_congr rfl hrew, hd, sum_range_add]
        have hfirst3 : (∑ k ∈ range 3,
            if k = 0 then i.val
            else if k = 1 then (i.val + u) % r
            else if k = 2 then 3 * u - i.val - (i.val + u) % r
            else if (k - 3) % 2 = 0 then i.val
            else 2 * u - i.val) = 3 * u := by
          simp only [sum_range_succ, sum_range_zero, zero_add, if_true, if_false,
            show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
          have hi := i.isLt
          by_cases h : i.val ≤ u
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hm : (i.val + u) % r = i.val - u - 1 := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hm]; omega
        have hrest : ∀ t : ℕ, (∑ k ∈ range (2 * t),
            if 3 + k = 0 then i.val
            else if 3 + k = 1 then (i.val + u) % r
            else if 3 + k = 2 then 3 * u - i.val - (i.val + u) % r
            else if (3 + k - 3) % 2 = 0 then i.val
            else 2 * u - i.val) = t * (2 * u) := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [show 2 * (t + 1) = 2 * t + 2 by omega, sum_range_succ, sum_range_succ, iht]
            have hi := i.isLt
            simp only [show 3 + (2 * t) ≠ 0 by omega, show 3 + (2 * t) ≠ 1 by omega,
              show 3 + (2 * t) ≠ 2 by omega, show 3 + (2 * t + 1) ≠ 0 by omega,
              show 3 + (2 * t + 1) ≠ 1 by omega, show 3 + (2 * t + 1) ≠ 2 by omega,
              if_false, show (3 + (2 * t) - 3) % 2 = 0 by omega, if_true,
              show (3 + (2 * t + 1) - 3) % 2 ≠ 0 by omega]
            rw [Nat.add_mul, one_mul]
            omega
        rw [hfirst3, hrest d]
        ring
      rw [hq_sum, hrem_sum]
      have h2g : 2 ∣ g * (g - 1) := Nat.even_mul_pred_self g |>.two_dvd
      have h2gr : 2 ∣ (g * r - 1) := by
        have hg_odd : g % 2 = 1 := by
          by_contra h
          have h2g' : 2 ∣ g := by omega
          have h2gs : (g * s) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h2g' s)
          omega
        have : (g * r) % 2 = 1 := by rw [Nat.mul_mod, hg_odd, hr]
        omega
      have hgr_ge : 1 ≤ g * r := Nat.mul_pos (by omega) hr_pos
      have hmul2 : 2 * (s * r * (g * (g - 1) / 2) + n * u) = (g * r - 1) * n := by
        have hg1 : g * (g - 1) / 2 * 2 = g * (g - 1) := Nat.div_mul_cancel h2g
        have h1 : 2 * (s * r * (g * (g - 1) / 2)) = s * r * (g * (g - 1)) := by
          calc
            2 * (s * r * (g * (g - 1) / 2)) = s * r * (g * (g - 1) / 2 * 2) := by ring
            _ = s * r * (g * (g - 1)) := by rw [hg1]
        rw [mul_add, h1]
        zify [hg, hgr_ge]
        have hr_z : (r : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hr_eq
        have hn_z : (n : ℤ) = (g : ℤ) * (s : ℤ) := by exact_mod_cast rfl
        rw [hn_z, hr_z]
        ring
      have hdiv2 : ((g * r - 1) * n) / 2 * 2 = (g * r - 1) * n :=
        Nat.div_mul_cancel (dvd_mul_of_dvd_left h2gr n)
      dsimp [n] at hmul2 hdiv2 ⊢
      omega
  · unfold P
    rw [sum_comm]
    have hinner : ∀ idx : Fin n,
        (∑ i : Fin r, ({idx.val % g * r + (rem idx i).val} : Multiset ℕ)) =
        ∑ j ∈ range r, {idx.val % g * r + j} := by
      intro idx
      let e := Equiv.ofBijective (rem idx) (hrem_bij idx)
      calc
        ∑ i : Fin r, ({idx.val % g * r + (rem idx i).val} : Multiset ℕ)
          = ∑ i : Fin r, ({idx.val % g * r + (e i).val} : Multiset ℕ) := rfl
        _ = ∑ j : Fin r, ({idx.val % g * r + j.val} : Multiset ℕ) :=
          Equiv.sum_comp e (fun j : Fin r => ({idx.val % g * r + j.val} : Multiset ℕ))
        _ = ∑ j ∈ range r, {idx.val % g * r + j} :=
          Fin.sum_univ_eq_sum_range (fun j => ({idx.val % g * r + j} : Multiset ℕ)) r
    simp_rw [hinner]
    apply Multiset.ext.mpr
    intro w
    simp only [Multiset.count_sum', Multiset.count_singleton, count_countMultiset]
    by_cases hw : w ≤ g * r - 1
    · rw [if_pos hw]
      have hw_lt : w < g * r := by
        have := Nat.mul_pos (show 0 < g by omega) hr_pos
        omega
      have hq_lt : w / r < g := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hinner_cnt : ∀ idx : Fin n,
          (∑ j ∈ range r, if w = idx.val % g * r + j then 1 else 0) =
          if idx.val % g = w / r then 1 else 0 := by
        intro idx
        by_cases hq : idx.val % g = w / r
        · rw [if_pos hq, sum_eq_single (w % r)]
          · have hdm := Nat.div_add_mod w r
            rw [if_pos (by rw [hq, mul_comm]; exact hdm.symm)]
          · intro j hj hne
            have hjr := mem_range.mp hj
            have hdm := Nat.div_add_mod w r
            rw [if_neg (by intro hEq; rw [hq, mul_comm] at hEq; omega)]
          · intro hmem; exact (hmem (mem_range.mpr (Nat.mod_lt _ hr_pos))).elim
        · rw [if_neg hq]
          refine sum_eq_zero fun j hj => if_neg ?_
          intro heq
          have hjr := mem_range.mp hj
          have hdiv : w / r = idx.val % g := by
            rw [heq, mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hjr, add_zero]
          exact hq hdiv.symm
      simp_rw [hinner_cnt]
      rw [Fin.sum_univ_eq_sum_range (fun x => if x % g = w / r then 1 else 0)]
      have hcnt : ∀ k : ℕ, (∑ x ∈ range (g * k), if x % g = w / r then 1 else 0) = k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.mul_succ, sum_range_add, ih]
          have h1 : (∑ j ∈ range g, if (g * k + j) % g = w / r then 1 else 0) = 1 := by
            rw [sum_eq_single (w / r)]
            · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq_lt, if_pos rfl]
            · intro j hj hne
              rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj), if_neg hne]
            · intro hm; exact (hm (mem_range.mpr hq_lt)).elim
          rw [h1]
      exact hcnt s
    · rw [if_neg hw]
      refine sum_eq_zero fun idx _ => sum_eq_zero fun j hj => if_neg ?_
      have hq : idx.val % g < g := Nat.mod_lt _ (by omega)
      have hjr : j < r := mem_range.mp hj
      have hmul : idx.val % g * r + j + 1 ≤ g * r := by nlinarith
      omega

private lemma uniform_blocks (n L m c a : ℕ) (hn : 2 ≤ n) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (heq : 2 * c = L * n) (hmass : (L + 1) * a = n * m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n L c (B i)) ∧
      ∑ i, B i = countMultiset L (fun _ => a) := by
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht1 : 1 ≤ t := by omega
    have hn2 : n = 2 * t := by omega
    have hc : c = L * t := by rw [hn2] at heq; nlinarith only [heq]
    subst hn2 hc
    exact uniform_even_blocks t L m a ht1 hm (by linarith)
  · have hn3 : 3 ≤ n := by omega
    have hn_odd : n % 2 = 1 := by omega
    have hL_even : L % 2 = 0 := by
      have hmod : (2 * c) % 2 = (L * n) % 2 := congrArg (· % 2) heq
      rw [Nat.mul_mod_right, Nat.mul_mod, hn_odd] at hmod
      rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
      · exact h0
      · simp [h1] at hmod
    let g := Nat.gcd (L + 1) n
    have hg_lt : 0 < Nat.gcd (L + 1) n := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg_pos : 1 ≤ g := hg_lt
    have hg_dvd_L : g ∣ L + 1 := Nat.gcd_dvd_left (L + 1) n
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right (L + 1) n
    let r := (L + 1) / g
    let s := n / g
    have hgr : g * r = L + 1 := Nat.mul_div_cancel' hg_dvd_L
    have hgs : g * s = n := Nat.mul_div_cancel' hg_dvd_n
    have hr_odd : r % 2 = 1 := by
      have hmod : (g * r) % 2 = 1 := by rw [hgr]; omega
      rw [Nat.mul_mod] at hmod
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · simp [h0] at hmod
      · exact h1
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun hr0 => by rw [hr0] at hr_odd; simp at hr_odd)
    have hs_pos : 1 ≤ s := by
      by_contra h
      have hs0 : s = 0 := Nat.eq_zero_of_not_pos (fun hpos => h hpos)
      rw [hs0, mul_zero] at hgs
      omega
    have hcop : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hg_lt
    have hra : r * a = s * m := by
      apply Nat.eq_of_mul_eq_mul_left hg_lt
      calc
        g * (r * a) = (g * r) * a := by ring
        _ = (L + 1) * a := by rw [hgr]
        _ = n * m := hmass
        _ = (g * s) * m := by rw [hgs]
        _ = g * (s * m) := by ring
    have hr_dvd_m : r ∣ m := hcop.dvd_of_dvd_mul_left ⟨a, hra.symm⟩
    let q := m / r
    have hmq : m = r * q := (Nat.mul_div_cancel' hr_dvd_m).symm
    have haq : a = s * q := by
      apply Nat.eq_of_mul_eq_mul_left hr_pos
      calc
        r * a = s * m := hra
        _ = s * (r * q) := by rw [hmq]
        _ = r * (s * q) := by ring
    obtain ⟨P, hP, hPsum⟩ := uniform_odd_primitive g r s hg_pos hr_odd hs_pos
      (by rw [hgs]; exact hn3) (by rw [hgs]; exact hn_odd)
    have hL_eq : g * r - 1 = L := by rw [hgr]; omega
    have hc_eq : (g * r - 1) * (g * s) / 2 = c := by
      rw [hL_eq, hgs, ← heq]
      omega
    rw [hc_eq, hgs, hL_eq] at hP
    rw [hL_eq] at hPsum
    let B : Fin m → Multiset ℕ := fun i => P ⟨i.val % r, Nat.mod_lt _ hr_pos⟩
    refine ⟨B, fun i => hP _, ?_⟩
    have hBsum : ∑ i : Fin m, B i = q • ∑ j : Fin r, P j := by
      rw [Fin.sum_univ_eq_sum_range (fun x => P ⟨x % r, Nat.mod_lt _ hr_pos⟩), hmq]
      have htile : ∀ k : ℕ, (∑ x ∈ range (r * k), P ⟨x % r, Nat.mod_lt _ hr_pos⟩) =
          k • ∑ j : Fin r, P j := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
          congr 1
          have hsumP : ∑ j : Fin r, P j = ∑ j ∈ range r, if hj : j < r then P ⟨j, hj⟩ else 0 := by
            calc
              ∑ j : Fin r, P j = ∑ j : Fin r, if hj : j.val < r then P ⟨j.val, hj⟩ else 0 :=
                sum_congr rfl fun j _ => by simp [j.isLt]
              _ = ∑ j ∈ range r, if hj : j < r then P ⟨j, hj⟩ else 0 :=
                Fin.sum_univ_eq_sum_range (fun j => if hj : j < r then P ⟨j, hj⟩ else 0) r
          rw [hsumP]
          refine sum_congr rfl fun j hj => ?_
          rw [dif_pos (mem_range.mp hj)]
          congr 1
          apply Fin.ext
          dsimp only
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      exact htile q
    rw [hBsum, hPsum, haq]
    unfold countMultiset
    rw [smul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Multiset.nsmul_replicate, mul_comm]

/-! ### Section 3: Pair-stock balancing and linear width bound -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/finance-monotone-count-vector-blocks.R2.lean (via LTS Wiki)
-- Credit: @Alex-Bouchet

private lemma twoChanges {M : Type} [AddCommMonoid M] (m : ℕ)
    (F G : Fin m → M) (i j : Fin m) (ne : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → F k = G k) :
    (∑ k, F k) + (G i + G j) = (∑ k, G k) + (F i + F j) := by
  let S : Finset (Fin m) := {i, j}
  have sub : S ⊆ univ := subset_univ _
  have outside : ∑ k ∈ univ \ S, F k = ∑ k ∈ univ \ S, G k := by
    refine sum_congr rfl fun k hk => same k ?_ ?_ <;> simp [S] at hk <;> tauto
  have act (f : Fin m → M) : ∑ k, f k = (∑ k ∈ univ \ S, f k) + (f i + f j) := by
    rw [← sum_pair ne, ← sum_sdiff sub, add_comm]
  rw [act F, act G, outside]
  ac_rfl

private lemma smallerPair (A B : Multiset ℕ) (K : ℕ) (card : A.card = B.card)
    (cap : ∀ x ∈ A, x ≤ K) (lt : B.sum + K < A.sum) :
    ∃ U V : Multiset ℕ, U.card = A.card ∧ V.card = B.card ∧
      U + V = A + B ∧ U.sum ^ 2 + V.sum ^ 2 < A.sum ^ 2 + B.sum ^ 2 := by
  have nz : A ≠ 0 := by intro e; simp [e] at lt
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero nz
  let a := A.toFinset.max' ⟨x, Multiset.mem_toFinset.mpr hx⟩
  have ha : a ∈ A := Multiset.mem_toFinset.mp (max'_mem _ _)
  have pick : ∃ b ∈ B, b < a := by
    by_contra! no
    have ub : A.sum ≤ A.card • a :=
      A.sum_le_card_nsmul a (fun i hi => le_max' _ i (Multiset.mem_toFinset.mpr hi))
    have lb := Multiset.card_nsmul_le_sum no
    rw [card] at ub
    exact lt.not_ge ((ub.trans lb).trans (Nat.le_add_right _ _))
  obtain ⟨b, hb, ba⟩ := pick
  have aK := cap a ha
  obtain ⟨L, hL⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨b ::ₘ L, a ::ₘ R, by rw [hL]; simp, by rw [hR]; simp, ?_, ?_⟩
  · rw [hL, hR, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add,
        Multiset.add_cons, Multiset.cons_swap]
  · rw [hL, hR, Multiset.sum_cons, Multiset.sum_cons] at lt
    have lr : R.sum < L.sum := by omega
    simp only [hL, hR, Multiset.sum_cons]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ba)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lr)
    rw [hd, he]
    nlinarith [Nat.zero_le (d * e)]

private lemma spread (n K m c : ℕ) (hK : 1 ≤ K) (y : ℕ → ℕ)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (moment : ∑ v ∈ range (K + 1), v * y v = c * m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧
        (B i).sum ≤ c + (K - 1) ∧ c ≤ (B i).sum + (K - 1)) ∧ ∑ i, B i = countMultiset K y := by
  classical
  let X := countMultiset K y
  have card : X.card = n * m := by
    simpa only [X, countMultiset, Multiset.card_sum, Multiset.card_replicate] using mass
  let Q := fun d => ∃ B : Fin m → Multiset ℕ,
    (∀ i, (B i).card = n) ∧ (∑ i, B i) = X ∧ (∑ i, (B i).sum ^ 2) = d
  have ex : ∃ d, Q d := by
    obtain ⟨B, hB, total⟩ := OMA.R_finance_monotone_count_vector_blocks_R3.deal m n X card
    exact ⟨_, B, hB, total, rfl⟩
  obtain ⟨B, hB, total, score⟩ := Nat.find_spec ex
  have cap (i : Fin m) (x : ℕ) (hx : x ∈ B i) : x ≤ K := by
    have mem : x ∈ ∑ j, B j := Multiset.mem_sum.mpr ⟨i, mem_univ _, hx⟩
    rw [total] at mem
    obtain ⟨v, hv, hm⟩ := Multiset.mem_sum.mp mem
    have e : x = v := (Multiset.mem_replicate.mp hm).2
    exact e.symm ▸ Nat.le_of_lt_succ (mem_range.mp hv)
  have diam (i j : Fin m) : (B i).sum ≤ (B j).sum + K := by
    by_contra! h
    have ne : i ≠ j := by intro e; subst j; omega
    obtain ⟨U, V, cu, cv, s, hlt⟩ := smallerPair (B i) (B j) K
      ((hB i).trans (hB j).symm) (cap i) h
    let C := fun k : Fin m => if k = i then U else if k = j then V else B k
    have ci : C i = U := if_pos rfl
    have cj : C j = V := by simp [C, Ne.symm ne]
    have cc : ∀ k, (C k).card = n := by
      intro k
      unfold C
      split_ifs
      · exact cu.trans (hB i)
      · exact cv.trans (hB j)
      · exact hB _
    have same : ∀ k, k ≠ i → k ≠ j → C k = B k := by
      intro k a b
      simp [C, a, b]
    have t := twoChanges m C B i j ne same
    rw [ci, cj, s] at t
    have ct := (add_right_cancel t).trans total
    have mn := Nat.find_min' ex (m := ∑ k, (C k).sum ^ 2) ⟨C, cc, ct, rfl⟩
    have t' := twoChanges m (fun k => (C k).sum ^ 2) (fun k => (B k).sum ^ 2) i j ne
      (fun k a b => by rw [same k a b])
    rw [ci, cj] at t'
    omega
  have mean : ∑ i, (B i).sum = ∑ _i : Fin m, c := by
    rw [← Multiset.sum_sum, total]
    unfold X countMultiset
    rw [Multiset.sum_sum, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    simpa only [Multiset.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_comm] using moment
  refine ⟨B, fun i => ⟨hB i, ?_, ?_⟩, total⟩
  · by_contra! e
    have hi (j : Fin m) (_ : j ∈ univ) : c ≤ (B j).sum := by have := diam i j; omega
    exact (ne_of_lt (sum_lt_sum hi ⟨i, mem_univ _, by omega⟩)) mean.symm
  · by_contra! e
    have lo (j : Fin m) (_ : j ∈ univ) : (B j).sum ≤ c := by have := diam j i; omega
    exact (ne_of_lt (sum_lt_sum lo ⟨i, mem_univ _, by omega⟩)) mean

private lemma pairDistribute (m c e : ℕ) (X : Fin m → ℕ)
    (mean : ∑ i, X i = c * m)
    (dev : ∀ i, X i ≤ c + (e + 1) ∧ c ≤ X i + (e + 1)) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ 2 ∧ X i + k i ≤ c + 1 + e ∧ c + 1 ≤ X i + k i + e)
      ∧ ∑ i, k i = m := by
  let a := fun i => if X i + (e + 1) = c then 2 else if X i ≤ c then 1 else 0
  let b := fun i => if X i = c + (e + 1) then 0 else if c ≤ X i then 1 else 2
  have bounds (i : Fin m) :
      a i ≤ b i ∧ b i ≤ 2 ∧ X i + b i ≤ c + 1 + e ∧ c + 1 ≤ X i + a i + e ∧
        X i + a i * (e + 1) ≤ c + (e + 1) ∧ c + (e + 1) ≤ X i + b i * (e + 1) := by
    have := dev i
    unfold a b
    split_ifs <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.two_mul] <;> omega
  have l : ∑ i, a i ≤ m := by
    have le := sum_le_sum (s := univ) (fun i _ => (bounds i).2.2.2.2.1)
    rw [sum_add_distrib, mean, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul, Nat.mul_add m c, Nat.mul_comm m c] at le
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left le) (by omega)
  have u : m ≤ ∑ i, b i := by
    have le := sum_le_sum (s := univ) (fun i _ => (bounds i).2.2.2.2.2)
    conv_rhs at le => rw [sum_add_distrib]
    rw [mean, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul, Nat.mul_add m c, Nat.mul_comm m c] at le
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left le) (by omega)
  obtain ⟨k, hk, s⟩ := OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.interpolate
    univ a b m (fun i _ => (bounds i).1) l u
  refine ⟨k, fun i => ?_, s⟩
  have hb := bounds i
  have ha := hk i (mem_univ _)
  omega

private lemma liftPair (n m c e v : ℕ) (X : Multiset ℕ) (tot : X.sum = c * m)
    (B : Fin m → Multiset ℕ)
    (good : ∀ i, (B i).card = n ∧ (B i).sum ≤ c + (e + 1) ∧ c ≤ (B i).sum + (e + 1))
    (all : ∑ i, B i = X) :
    ∃ C : Fin m → Multiset ℕ, (∀ i, (C i).card = n + 2 ∧
        (C i).sum ≤ c + (v + (v + 1)) + e ∧ c + (v + (v + 1)) ≤ (C i).sum + e) ∧
      ∑ i, C i = X + (Multiset.replicate m v + Multiset.replicate m (v + 1)) := by
  have sm : ∑ i, (B i).sum = c * m := by rw [← Multiset.sum_sum, all, tot]
  obtain ⟨k, hk, km⟩ := pairDistribute m c e (fun i => (B i).sum) sm (fun i => (good i).2)
  let C := fun i => B i + (Multiset.replicate (2 - k i) v + Multiset.replicate (k i) (v + 1))
  have rest : ∑ i, (2 - k i) = m := by
    have d : (∑ i, (2 - k i)) + ∑ i, k i = ∑ _ : Fin m, 2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hk i).1
    rw [km, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at d
    omega
  have rep (t : Fin m → ℕ) (ht : ∑ i, t i = m) (x : ℕ) :
      ∑ i, Multiset.replicate (t i) x = Multiset.replicate m x := by
    apply Multiset.ext.mpr
    intro w
    simp only [Multiset.count_sum', Multiset.count_replicate]
    by_cases h : x = w
    · simpa only [if_pos h] using ht
    · simp [h]
  refine ⟨C, fun i => ?_, ?_⟩
  · have hi := hk i
    have eq : (2 - k i) * v + k i * (v + 1) = v + v + k i := by
      rw [Nat.mul_add, Nat.mul_one, ← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hi.1, Nat.two_mul]
    simp only [C, Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
      Multiset.sum_replicate, Nat.nsmul_eq_mul, eq, (good i).1]
    omega
  · unfold C
    rw [sum_add_distrib, sum_add_distrib, all, rep _ rest, rep _ km]

private lemma removePair (K m : ℕ) (y : ℕ → ℕ) (hm : 1 ≤ m)
    (pairOrd : ∀ i < (K + 1) / 2, y (2 * i + 1) ≤ y (2 * i))
    (stock : 0 < ∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) :
    ∃ (v : ℕ) (z : ℕ → ℕ), v + 1 ≤ K ∧
      (∀ i < (K + 1) / 2, z (2 * i + 1) ≤ z (2 * i)) ∧
      (∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) =
        (∑ i ∈ range ((K + 1) / 2), z (2 * i + 1) / m) + 1 ∧
      countMultiset K y = countMultiset K z +
        (Multiset.replicate m v + Multiset.replicate m (v + 1)) := by
  obtain ⟨j, hj, hpos⟩ := exists_lt_of_sum_lt (s := range ((K + 1) / 2))
    (f := fun _ => 0) (g := fun i => y (2 * i + 1) / m) (by simpa using stock)
  have jK := mem_range.mp hj
  have b : m ≤ y (2 * j + 1) := by
    by_contra! h
    rw [Nat.div_eq_of_lt h] at hpos
    omega
  have a := b.trans (pairOrd j jK)
  let z := fun t => if t = 2 * j ∨ t = 2 * j + 1 then y t - m else y t
  refine ⟨2 * j, z, by omega, ?_, ?_, ?_⟩
  · intro i hi
    have := pairOrd i hi
    dsimp [z]
    split_ifs <;> omega
  · have decomp (i : ℕ) : y (2 * i + 1) / m = z (2 * i + 1) / m + if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst i
        have hdiv := Nat.add_div_right (y (2 * j + 1) - m) (show 0 < m by omega)
        rw [Nat.sub_add_cancel b] at hdiv
        simpa [z] using hdiv
      · have diff : ¬ (2 * i + 1 = 2 * j ∨ 2 * i + 1 = 2 * j + 1) := by omega
        simp only [z, if_neg diff, if_neg h, Nat.add_zero]
    simp_rw [decomp]
    rw [sum_add_distrib, sum_ite_eq', if_pos hj]
  · apply Multiset.ext.mpr
    intro w
    rw [Multiset.count_add, Multiset.count_add, count_countMultiset, count_countMultiset,
      Multiset.count_replicate, Multiset.count_replicate]
    by_cases hw : w = 2 * j
    · subst w
      simp [z, show 2 * j ≤ K by omega, Nat.sub_add_cancel a]
    by_cases hw' : w = 2 * j + 1
    · subst w
      simp [z, show 2 * j + 1 ≤ K by omega, Nat.sub_add_cancel b]
    simp [z, hw, hw', Ne.symm hw, Ne.symm hw']

private lemma balancePairs (K m : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m) (p : ℕ) :
    ∀ n c e : ℕ, ∀ y : ℕ → ℕ,
    (∀ i < (K + 1) / 2, y (2 * i + 1) ≤ y (2 * i)) →
    (∑ v ∈ range (K + 1), y v = n * m) →
    (∑ v ∈ range (K + 1), v * y v = c * m) →
    p ≤ (∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) → K - 1 ≤ e + p →
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧
        (B i).sum ≤ c + e ∧ c ≤ (B i).sum + e) ∧ ∑ i, B i = countMultiset K y := by
  induction p with
  | zero =>
    intro n c e y _ mass moment _ size
    obtain ⟨B, hB, total⟩ := spread n K m c hK y mass moment
    exact ⟨B, fun i => by have := hB i; omega, total⟩
  | succ p ih =>
    intro n c e y pairOrd mass moment stock size
    obtain ⟨v, z, _, pairs, splt, cnt⟩ := removePair K m y hm pairOrd (by omega)
    have ca := (OMA.R_finance_monotone_count_vector_blocks_R3.mass K y).trans mass
    have wt := (OMA.R_finance_monotone_count_vector_blocks_R3.weight K y).trans moment
    rw [cnt, Multiset.card_add, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate, ← Nat.two_mul] at ca
    rw [cnt, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, ← Nat.mul_add, Nat.mul_comm m _] at wt
    have nn : 2 ≤ n := Nat.le_of_mul_le_mul_right (by rw [← ca]; omega) hm
    have cc : v + (v + 1) ≤ c := Nat.le_of_mul_le_mul_right (by rw [← wt]; omega) hm
    have cm : ∑ i ∈ range (K + 1), z i = (n - 2) * m := by
      rw [← OMA.R_finance_monotone_count_vector_blocks_R3.mass K z, Nat.sub_mul, ← ca]; omega
    have next : (countMultiset K z).sum = (c - (v + (v + 1))) * m := by
      rw [Nat.sub_mul, ← wt]; omega
    obtain ⟨B, hB, total⟩ := ih (n - 2) (c - (v + (v + 1))) (e + 1) z pairs cm
      ((OMA.R_finance_monotone_count_vector_blocks_R3.weight K z).symm.trans next)
      (by omega) (by omega)
    have step := liftPair (n - 2) m (c - (v + (v + 1))) e v (countMultiset K z) next B hB total
    rw [Nat.sub_add_cancel nn, Nat.sub_add_cancel cc, ← cnt] at step
    exact step

private lemma manyPairs (n K m c : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m) (y : ℕ → ℕ)
    (mono : ∀ i < K, y (i + 1) ≤ y i)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (moment : ∑ v ∈ range (K + 1), v * y v = c * m)
    (stock : K - 1 ≤ ∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  obtain ⟨B, hB, total⟩ := balancePairs K m hK hm (K - 1) n c 0 y
    (fun i hi => mono (2 * i) (by omega)) mass moment stock (by omega)
  exact OMA.R_finance_monotone_count_vector_blocks_R3.finish B
    (fun i => (hB i).1) (fun i => by have := hB i; omega) total

private lemma oddDom (f : ℕ → ℕ) (K : ℕ) (mono : ∀ i < K, f (i + 1) ≤ f i) :
    (∑ i ∈ range (K + 1), f i) + (if K % 2 = 1 then f K else 0) ≤
      f 0 + 2 * ∑ i ∈ range ((K + 1) / 2), f (2 * i + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have prev := ih (fun i hi => mono i (by omega))
    rw [sum_range_succ f (K + 1)]
    by_cases h : K % 2 = 1
    · have h' : (K + 1) % 2 ≠ 1 := by omega
      rw [if_pos h] at prev
      rw [if_neg h', show (K + 1 + 1) / 2 = (K + 1) / 2 by omega]
      have := mono K (by omega)
      omega
    · have h' : (K + 1) % 2 = 1 := by omega
      rw [if_neg h] at prev
      rw [if_pos h', show (K + 1 + 1) / 2 = (K + 1) / 2 + 1 by omega,
        sum_range_succ (fun i => f (2 * i + 1)) ((K + 1) / 2),
        show 2 * ((K + 1) / 2) + 1 = K + 1 by omega]
      omega

private lemma linearWidth (n K m : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m) (y : ℕ → ℕ)
    (mono : ∀ i < K, y (i + 1) ≤ y i)
    (mass : ∑ i ∈ range (K + 1), y i = n * m) (top : y 0 < y 1 + m)
    (thin : (∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) < K - 1) :
    n + 5 ≤ 4 * K := by
  let f := fun i => y i / m
  have pm : 0 < m := hm
  have z : f 0 ≤ f 1 + 1 := by
    have d : y 0 / m ≤ (y 1 + m) / m := Nat.div_le_div_right top.le
    rw [Nat.add_div_right _ pm] at d
    exact d
  have ub := oddDom f K (fun i hi => Nat.div_le_div_right (mono i hi))
  have gap : f 1 ≤ ∑ i ∈ range ((K + 1) / 2), f (2 * i + 1) :=
    single_le_sum (f := fun i => f (2 * i + 1)) (fun _ _ => Nat.zero_le _)
      (show 0 ∈ range ((K + 1) / 2) by rw [mem_range]; omega)
  change (∑ i ∈ range ((K + 1) / 2), f (2 * i + 1)) < K - 1 at thin
  have lim : (∑ i ∈ range (K + 1), y i) <
      ∑ i ∈ range (K + 1), (f i + 1) * m := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i _
    have dvd := Nat.mod_add_div (y i) m
    have md := Nat.mod_lt (y i) pm
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (f i)]
    unfold f
    omega
  rw [mass, ← sum_mul, sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul, Nat.mul_one] at lim
  have size := Nat.lt_of_mul_lt_mul_right lim
  omega

/-! ### Section 4: Two-interval unconditional solver via two-permutation equalization -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8d91a627ced3d63c79e01cad8e2fc10e37236fdb/proofs/finance-monotone-count-vector-blocks.R3.H3.lean (via LTS Wiki)
-- Credit: @dataventurex

/-- Recover a permutation from the equality of all counting sums. -/
private theorem reindex_column {m : ℕ} (a u : Fin m → ℕ) (hu : Function.Injective u)
    (h : ∀ F : ℕ → ℕ, ∑ k, F (a k) = ∑ k, F (u k)) :
    ∃ p : Equiv.Perm (Fin m), ∀ k, u (p k) = a k := by
  classical
  have hex : ∀ i, ∃ k, a k = u i := by
    intro i
    by_contra! hno
    have hc := h (fun x => if x = u i then 1 else 0)
    have hpos : 0 < ∑ k, if u k = u i then 1 else 0 := by
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _, by simp⟩
    have hz : (∑ k, if a k = u i then 1 else 0) = 0 :=
      sum_eq_zero fun k _ => if_neg (hno k)
    exact (ne_of_gt hpos) (hc.symm.trans hz)
  choose r hr using hex
  have inj : Function.Injective r := by
    intro i j hij
    exact hu ((hr i).symm.trans ((congrArg a hij).trans (hr j)))
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm, fun k => ?_⟩
  have hk : r (e.symm k) = k := e.apply_symm_apply k
  exact (hr (e.symm k)).symm.trans (congrArg a hk)

/-- Orient a collection of unordered pairs with endpoint multiset
[0,m) + [t,m+t), for t equal to 0 or 1. Only one endpoint in total
can lie outside [0,m), so Hall's condition holds for the first column. -/
private theorem orient_pairs {m t : ℕ} (ht : t ≤ 1) (a b : Fin m → ℕ)
    (h : ∀ F : ℕ → ℕ, (∑ k, (F (a k) + F (b k))) =
        ∑ k : Fin m, (F k.val + F (k.val + t))) :
    ∃ p q : Equiv.Perm (Fin m), ∀ k, (p k).val + (q k).val + t = a k + b k := by
  classical
  let L (k : Fin m) := ({a k, b k} : Finset ℕ).filter (· < m)
  have hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion L).card := by
    intro s
    let V := s.biUnion L
    let F (z : ℕ) : ℕ := if z ∈ V ∨ m ≤ z then 1 else 0
    have hit (k : Fin m) (hk : k ∈ s) (x : ℕ) (hx : x = a k ∨ x = b k) :
        F x = 1 := by
      apply if_pos
      by_cases hl : x < m
      · exact Or.inl (mem_biUnion.mpr ⟨k, hk, by simpa [L, hl] using hx⟩)
      · exact Or.inr (le_of_not_gt hl)
    have hs : s.card * 2 ≤ ∑ k, (F (a k) + F (b k)) := by
      calc
        s.card * 2 = ∑ _k ∈ s, (2:ℕ) := by simp
        _ = ∑ k ∈ s, (F (a k) + F (b k)) := by
          refine sum_congr rfl fun k hk => ?_
          rw [hit k hk _ (Or.inl rfl), hit k hk _ (Or.inr rfl)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have h0 : ∑ k : Fin m, F k.val ≤ V.card := by
      rw [Fin.sum_univ_eq_sum_range]
      calc
        _ = ∑ z ∈ range m, if z ∈ V then (1:ℕ) else 0 := by
          refine sum_congr rfl fun z hz => ?_
          simp [F, not_le.mpr (mem_range.mp hz)]
        _ = ((range m).filter (· ∈ V)).card := by rw [← sum_filter]; simp
        _ ≤ V.card := card_le_card (fun _ hz => (mem_filter.mp hz).2)
    have h1 : ∑ k : Fin m, F (k.val + t) ≤ V.card + 1 := by
      rcases Nat.eq_zero_or_pos t with htz | htp
      · simpa [htz] using h0.trans (Nat.le_succ _)
      have ht1 : t = 1 := by omega
      rw [ht1, Fin.sum_univ_eq_sum_range (fun x => F (x+1))]
      rw [Fin.sum_univ_eq_sum_range] at h0
      have hh := (sum_range_succ' F m).symm.trans (sum_range_succ F m)
      have hm : F m = 1 := if_pos (Or.inr le_rfl)
      omega
    rw [h F, sum_add_distrib] at hs
    change s.card ≤ V.card
    omega
  obtain ⟨u, hu, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have hlt (k : Fin m) := (mem_filter.mp (hmem k)).2
  let f (k : Fin m) : Fin m := ⟨u k, hlt k⟩
  have hfi : Function.Injective f := fun _ _ he => hu (congrArg Fin.val he)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  let v (k : Fin m) := if u k = a k then b k else a k
  have he (k : Fin m) (F : ℕ → ℕ) :
      F (p k).val + F (v k) = F (a k) + F (b k) := by
    change F (u k) + F (v k) = _
    have hok : u k = a k ∨ u k = b k := by
      simpa using (mem_filter.mp (hmem k)).1
    by_cases hka : u k = a k
    · simp [v, hka]
    · rw [show v k = a k from if_neg hka, hok.resolve_left hka, add_comm]
  have hv : ∀ F : ℕ → ℕ, ∑ k, F (v k) = ∑ k : Fin m, F (k.val + t) := by
    intro F
    have hh := (sum_congr (s₁ := univ) rfl (fun k _ => he k F)).trans (h F)
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (fun k => F k.val)] at hh
    exact Nat.add_left_cancel hh
  obtain ⟨q, hq⟩ := reindex_column v (fun k : Fin m => k.val + t)
    (fun _ _ e => Fin.ext (Nat.add_right_cancel e)) hv
  refine ⟨p, q, fun k => ?_⟩
  have hk : (q k).val + t = v k := hq k
  rw [add_assoc, hk]
  exact he k id

/-- Two sets with equal size and the same membership away from i,j
either both separate i,j or neither does. -/
private theorem cut_pair {m : ℕ} (S T : Finset (Fin m)) (i j : Fin m)
    (hs : i ∈ S ↔ j ∉ S) (hc : T.card = S.card)
    (he : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T)) :
    i ∈ T ↔ j ∉ T := by
  constructor
  · intro it jt
    have sub : S ⊆ T := by
      intro k hk
      by_cases ki : k = i
      · exact ki.symm ▸ it
      by_cases kj : k = j
      · exact kj.symm ▸ jt
      exact (he k ki kj).mp hk
    have eq := eq_of_subset_of_card_le sub hc.le
    rw [eq] at hs
    exact (hs.mp it) jt
  · intro jt
    by_contra it
    have sub : T ⊆ S := by
      intro k hk
      have ki : k ≠ i := fun e => it (e ▸ hk)
      have kj : k ≠ j := fun e => jt (e ▸ hk)
      exact (he k ki kj).mpr hk
    have eq := eq_of_subset_of_card_le sub hc.ge
    rw [← eq] at hs
    exact it (hs.mpr jt)

/-- Follow the permutation matching shifted second entries to first
entries. The cut ends immediately before a return to i or an arrival
at j. Use its complement when the cyclic wrap occurs inside it. -/
private theorem split_cut {m t : ℕ} (ht : t ≤ 1) (p q : Equiv.Perm (Fin m))
    (i j : Fin m) (hne : i ≠ j) :
    ∃ S T : Finset (Fin m), (i ∈ S ↔ j ∉ S) ∧ (i ∈ T ↔ j ∉ T) ∧
      (∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T)) ∧
      (∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val) := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  let step (x : Fin m) : Fin m :=
    if h : x.val + t < m then ⟨x.val + t, h⟩ else ⟨0, hm⟩
  have hinj : Function.Injective step := by
    intro x y he
    apply Fin.ext
    have h := congrArg Fin.val he
    unfold step at h
    split_ifs at h <;> simp only at h <;> omega
  let rot := Equiv.ofBijective step (Finite.injective_iff_bijective.mp hinj)
  let σ : Equiv.Perm (Fin m) := (q.trans rot).trans p.symm
  have hσ (k : Fin m) (bound : (q k).val + t < m) :
      (p (σ k)).val = (q k).val + t := by
    change (p (p.symm (step (q k)))).val = _
    rw [p.apply_symm_apply]
    simp [step, bound]
  let r (a b : Fin m) : Prop := σ a = b ∧ b ≠ i ∧ b ≠ j
  let R := univ.filter (Relation.ReflTransGen r i)
  have memR (k : Fin m) : k ∈ R ↔ Relation.ReflTransGen r i k := by simp [R]
  have ri : i ∈ R := (memR i).mpr .refl
  have rj : j ∉ R := by
    intro hj
    rcases ((memR j).mp hj).cases_tail with e | ⟨_, _, h⟩
    · exact hne e.symm
    · exact h.2.2 rfl
  have reach (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) :
      k ∈ R ↔ σ.symm k ∈ R := by
    rw [memR, memR]
    constructor
    · intro hk
      rcases hk.cases_tail with e | ⟨a, ha, h⟩
      · exact (ki e).elim
      · rw [← (σ.eq_symm_apply.mpr h.1)]
        exact ha
    · intro hk
      exact hk.tail ⟨σ.apply_symm_apply k, ki, kj⟩
  obtain ⟨S, hs, inv, ok⟩ : ∃ S : Finset (Fin m), (i ∈ S ↔ j ∉ S) ∧
      (∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ σ.symm k ∈ S)) ∧
      ∀ k ∈ S, (q k).val + t < m := by
    by_cases wrap : ∃ k ∈ R, m ≤ (q k).val + t
    · refine ⟨Rᶜ, by simp [ri, rj], ?_, ?_⟩
      · intro k ki kj
        rw [mem_compl, mem_compl]
        exact not_congr (reach k ki kj)
      · obtain ⟨a, ha, hbig⟩ := wrap
        intro k hk
        by_contra h
        have eq : k = a := q.injective (Fin.ext (by omega))
        exact (mem_compl.mp hk) (eq.symm ▸ ha)
    · refine ⟨R, by simp [ri, rj], reach, ?_⟩
      intro k hk
      exact lt_of_not_ge (fun h => wrap ⟨k, hk, h⟩)
  let T := S.map σ.toEmbedding
  have he (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : k ∈ S ↔ k ∈ T := by
    unfold T
    rw [mem_map_equiv]
    exact inv k ki kj
  refine ⟨S, T, hs, cut_pair S T i j hs (card_map _) he, he, ?_⟩
  intro F
  unfold T
  rw [sum_map]
  apply sum_congr rfl
  intro k hk
  exact congrArg F (hσ k (ok k hk)).symm



private theorem fire_symm {m : ℕ} {G : Fin m → ℕ} {i j : Fin m} (he : G i = G j)
    (h : ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = i then 1 else 0) = G k + (if k = j then 1 else 0)) : ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = j then 1 else 0) = G k + (if k = i then 1 else 0) := by
  obtain ⟨p, q, hpq⟩ := h
  refine ⟨(Equiv.swap i j).trans p, (Equiv.swap i j).trans q, fun k => ?_⟩
  have he' : G (Equiv.swap i j k) = G k := by
    by_cases ki : k = i
    · simp [ki, he]
    by_cases kj : k = j
    · simp [kj, he]
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  have hi : Equiv.swap i j k = i ↔ k = j := by
    rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := j)]
    simp
  have hj : Equiv.swap i j k = j ↔ k = i := by
    rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := i)]
    simp
  simpa only [Equiv.trans_apply, he', hi, hj] using hpq (Equiv.swap i j k)

private theorem sum_switch {m : ℕ} (S : Finset (Fin m)) (x y : Fin m → ℕ) :
    (∑ k, (if k ∈ S then x k else y k)) + ∑ k ∈ S, y k =
      (∑ k, y k) + ∑ k ∈ S, x k := by
  have h (z : Fin m → ℕ) :
      ∑ k ∈ S, z k = ∑ k, if k ∈ S then z k else 0 := by
    rw [← sum_filter]
    simp
  rw [h x, h y, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by by_cases hk : k ∈ S <;> simp [hk, add_comm]

private theorem column_bound {m t : ℕ} {S T : Finset (Fin m)}
    {p q : Equiv.Perm (Fin m)}
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val)
    (k : Fin m) (hk : k ∈ T) : t ≤ (p k).val := by
  by_contra! hlt
  have hz : (∑ z ∈ S, if (q z).val + t < t then (1:ℕ) else 0) = 0 :=
    sum_eq_zero fun z _ => if_neg (by omega)
  have hp : 0 < ∑ z ∈ T, if (p z).val < t then (1:ℕ) else 0 :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, hk, by simp [hlt]⟩
  exact (ne_of_gt hp) ((h (fun u => if u < t then 1 else 0)).symm.trans hz)

private theorem exchange_total {m t : ℕ} {S T : Finset (Fin m)}
    {p q : Equiv.Perm (Fin m)}
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val)
    (F : ℕ → ℕ) :
    (∑ k ∈ T, F ((p k).val - t)) = ∑ k ∈ S, F (q k).val := by
  simpa only [Nat.add_sub_cancel] using (h (fun u => F (u - t))).symm

/-- Along a segment of the t-shifted matching, exchange consecutive
entries in the other matching. The two interior changes cancel. -/
private theorem cross_cut {m t : ℕ} (ht : t ≤ 1) {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : ∀ k, (p k).val + (q k).val = G k)
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j)
    {S T : Finset (Fin m)} (hsi : i ∈ S) (hsj : j ∉ S) (hti : i ∉ T) (htj : j ∈ T)
    (hout : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T))
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = j then 1 else 0) = G k + (if k = i then 1 else 0) := by
  let r := 1 - t
  have hr : r + t = 1 := Nat.sub_add_cancel ht
  let a (k : Fin m) := if k ∈ T then (p k).val - t + r else (p k).val
  let b (k : Fin m) := if k ∈ S then (q k).val + t else (q k).val + r
  have pool (F : ℕ → ℕ) :
      ∑ k, (F (a k) + F (b k)) = ∑ k : Fin m, (F k.val + F (k.val + r)) := by
    have hA : (∑ k, F (a k)) + ∑ k ∈ T, F (p k).val =
        (∑ k, F (p k).val) + ∑ k ∈ T, F ((p k).val - t + r) := by
      simpa only [a, apply_ite F] using
        sum_switch T (fun k => F ((p k).val - t + r)) (fun k => F (p k).val)
    have hB : (∑ k, F (b k)) + ∑ k ∈ S, F ((q k).val + r) =
        (∑ k, F ((q k).val + r)) + ∑ k ∈ S, F ((q k).val + t) := by
      simpa only [b, apply_ite F] using
        sum_switch S (fun k => F ((q k).val + t)) (fun k => F ((q k).val + r))
    rw [exchange_total h (fun u => F (u+r)), Equiv.sum_comp p (fun k => F k.val)] at hA
    rw [h F, Equiv.sum_comp q (fun k => F (k.val+r))] at hB
    rw [sum_add_distrib, sum_add_distrib]
    omega
  obtain ⟨u, v, huv⟩ := orient_pairs (by omega : r ≤ 1) a b pool
  have ai : (u i).val + (v i).val + r = G i + t := by
    have hi := huv i
    simp only [a, b, if_neg hti, if_pos hsi] at hi
    have := hpq i
    omega
  have aj : (u j).val + (v j).val + t = G j + r := by
    have hj := huv j
    simp only [a, b, if_pos htj, if_neg hsj] at hj
    have := hpq j
    have := column_bound h j htj
    omega
  have ao (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) :
      (u k).val + (v k).val = G k := by
    have hk := huv k
    have := hpq k
    simp only [a, b, hout k ki kj] at hk
    by_cases kt : k ∈ T
    · simp only [if_pos kt] at hk
      have := column_bound h k kt
      omega
    · simp only [if_neg kt] at hk
      omega
  by_cases ht0 : t = 0
  · apply fire_symm he
    refine ⟨u, v, fun k => ?_⟩
    by_cases ki : k = i
    · rw [ki, if_pos rfl, if_neg hne]; omega
    by_cases kj : k = j
    · rw [kj, if_neg (Ne.symm hne), if_pos rfl]; omega
    rw [if_neg ki, if_neg kj, ao k ki kj]
  · refine ⟨u, v, fun k => ?_⟩
    by_cases ki : k = i
    · rw [ki, if_neg hne, if_pos rfl]; omega
    by_cases kj : k = j
    · rw [kj, if_pos rfl, if_neg (Ne.symm hne)]; omega
    rw [if_neg ki, if_neg kj, ao k ki kj]

/-- If the desired spreading is impossible, the cut must close. Reverse
the chosen side. It contains exactly one of the two distinguished rows. -/
private theorem mirror {m t : ℕ} (ht : t ≤ 1) {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : ∀ k, (p k).val + (q k).val = G k)
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j) (hn : ¬ ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = j then 1 else 0) = G k + (if k = i then 1 else 0)) :
    (p i).val ≠ (q j).val + t ∧
    ∃ a b : Equiv.Perm (Fin m), (∀ k, (a k).val + (b k).val = G k) ∧
      (((a i).val = (q i).val + t ∧ (b i).val + t = (p i).val ∧
          a j = p j ∧ b j = q j) ∨
       ((a j).val = (q j).val + t ∧ (b j).val + t = (p j).val ∧
          a i = p i ∧ b i = q i)) := by
  obtain ⟨S, T, hs, ht', ho, h⟩ := split_cut ht p q i j hne
  have hit : i ∈ S ↔ i ∈ T := by
    constructor
    · intro si
      by_contra ti
      exact hn (cross_cut ht hpq hne he si (hs.mp si) ti (by tauto) ho h)
    · intro ti
      by_contra si
      apply hn
      apply fire_symm he
      exact cross_cut ht hpq (Ne.symm hne) he.symm (by tauto) si (ht'.mp ti) ti
        (fun k kj ki => ho k ki kj) h
  have hst : T = S := by
    ext k
    by_cases ki : k = i
    · subst k; exact hit.symm
    by_cases kj : k = j
    · subst k; tauto
    exact (ho k ki kj).symm
  subst T
  let x (k : Fin m) := if k ∈ S then (q k).val + t else (p k).val
  let y (k : Fin m) := if k ∈ S then (p k).val - t else (q k).val
  have hx (F : ℕ → ℕ) : ∑ k, F (x k) = ∑ k : Fin m, F k.val := by
    have hh := sum_switch S (fun k => F ((q k).val + t)) (fun k => F (p k).val)
    rw [h F] at hh
    simpa only [x, apply_ite F] using
      (Nat.add_right_cancel hh).trans (Equiv.sum_comp p (fun k => F k.val))
  have hy (F : ℕ → ℕ) : ∑ k, F (y k) = ∑ k : Fin m, F k.val := by
    have hh := sum_switch S (fun k => F ((p k).val - t)) (fun k => F (q k).val)
    rw [exchange_total h F] at hh
    simpa only [y, apply_ite F] using
      (Nat.add_right_cancel hh).trans (Equiv.sum_comp q (fun k => F k.val))
  obtain ⟨a, ha⟩ := reindex_column x Fin.val Fin.val_injective hx
  obtain ⟨b, hb⟩ := reindex_column y Fin.val Fin.val_injective hy
  have hin (k : Fin m) (hk : k ∈ S) :
      (a k).val = (q k).val + t ∧ (b k).val + t = (p k).val := by
    rw [ha k, hb k]
    simp only [x, y, if_pos hk, Nat.sub_add_cancel (column_bound h k hk), and_self]
  have hout (k : Fin m) (hk : k ∉ S) : a k = p k ∧ b k = q k :=
    ⟨Fin.ext ((ha k).trans (if_neg hk)), Fin.ext ((hb k).trans (if_neg hk))⟩
  have hab : (∀ k, (a k).val + (b k).val = G k) := by
    intro k
    by_cases hk : k ∈ S
    · have h1 := hin k hk
      have h2 := hpq k
      omega
    rw [(hout k hk).1, (hout k hk).2, hpq k]
  by_cases si : i ∈ S
  · obtain ⟨ai, bi⟩ := hin i si
    obtain ⟨aj, bj⟩ := hout j (hs.mp si)
    refine ⟨?_, a, b, hab, Or.inl ⟨ai, bi, aj, bj⟩⟩
    intro hbad
    apply hne
    apply b.injective
    rw [bj]
    exact Fin.ext (by omega)
  · obtain ⟨aj, bj⟩ := hin j (by tauto)
    obtain ⟨ai, bi⟩ := hout i si
    refine ⟨?_, a, b, hab, Or.inr ⟨aj, bj, ai, bi⟩⟩
    intro hbad
    apply hne
    apply a.injective
    rw [ai]
    exact Fin.ext (by omega)

/-- In an unshifted pairing we can also reverse the entire orientation.
Hence we may prescribe which of the two pairs to turn over. -/
private theorem turn_first {m : ℕ} {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : ∀ k, (p k).val + (q k).val = G k)
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j) (hn : ¬ ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = j then 1 else 0) = G k + (if k = i then 1 else 0)) :
    (p i).val ≠ (q j).val ∧
    ∃ a b : Equiv.Perm (Fin m), (∀ k, (a k).val + (b k).val = G k) ∧
      a i = q i ∧ b i = p i ∧ a j = p j ∧ b j = q j := by
  obtain ⟨h0, a, b, ha, h⟩ := mirror (t:=0) (by decide) hpq hne he hn
  refine ⟨h0, ?_⟩
  rcases h with ⟨ai, bi, aj, bj⟩ | ⟨aj, bj, ai, bi⟩
  · exact ⟨a, b, ha, Fin.ext ai, Fin.ext bi, aj, bj⟩
  · exact ⟨b, a, fun k => (Nat.add_comm _ _).trans (ha k), bi, ai, Fin.ext bj, Fin.ext aj⟩

/-- A positive gap between the first entry at i and the second at j
decreases after reversing the same side once in each matching. -/
private theorem impossible_gap {m : ℕ} {G : Fin m → ℕ}
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j) (hn : ¬ ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = j then 1 else 0) = G k + (if k = i then 1 else 0))
    (n : ℕ) (p q : Equiv.Perm (Fin m)) (hpq : ∀ k, (p k).val + (q k).val = G k)
    (hlt : (q j).val < (p i).val) (hgap : (p i).val ≤ (q j).val + n) : False := by
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    obtain ⟨hd, a, b, hab, hs⟩ := mirror (t:=1) le_rfl hpq hne he hn
    obtain ⟨_, x, y, hxy, xi, yi, xj, yj⟩ := turn_first hab hne he hn
    rcases hs with ⟨ai, bi, aj, bj⟩ | ⟨aj, bj, ai, bi⟩
    · apply ih x y hxy
      · rw [xi, yj, bj]; omega
      · rw [xi, yj, bj]; omega
    · apply ih y x (fun k => (Nat.add_comm _ _).trans (hxy k))
      · rw [yi, ai, xj]; omega
      · rw [yi, ai, xj]; omega

/-- Two occurrences of a sum s in a sum of permutations can be
replaced by s+1 and s-1, leaving all other designated sums fixed. -/
private theorem chip {m : ℕ} (p q : Equiv.Perm (Fin m)) (i j : Fin m)
    (hne : i ≠ j) (heq : (p i).val + (q i).val = (p j).val + (q j).val) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k,
      (a k).val + (b k).val + (if k = j then 1 else 0) =
      (p k).val + (q k).val + (if k = i then 1 else 0) := by
  let G (k : Fin m) := (p k).val + (q k).val
  have hpq : ∀ k, (p k).val + (q k).val = G k := fun _ => rfl
  by_contra hn
  have he : G i = G j := heq
  have hne' := (turn_first hpq hne he hn).1
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hqp : ∀ k, (q k).val + (p k).val = G k := fun _ => Nat.add_comm _ _
    exact impossible_gap hne he hn m q p hqp (by omega) (by omega)
  · exact impossible_gap hne he hn m p q hpq hgt (by omega)

/-- The gap condition fills every value between two entries. -/
private theorem fireBetween {m : ℕ} (f : Fin m → ℕ)
    (gap : ∀ i j, f i < f j → ∃ k, f k = f i + 1)
    (i j : Fin m) (t : ℕ) (lo : f i ≤ t) (hi : t ≤ f j) :
    ∃ k, f k = t := by
  induction t, lo using Nat.le_induction with
  | base => exact ⟨i, rfl⟩
  | succ t _ ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    obtain ⟨l, hl⟩ := gap k j (by omega)
    exact ⟨l, by omega⟩

/-- Compare two lists agreeing away from two positions. -/
private theorem fireEdit {m : ℕ} (f g : Fin m → ℕ) (i j : Fin m) (ij : i ≠ j)
    (he : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    (∑ k, g k) + f i + f j = (∑ k, f k) + g i + g j := by
  have H (k : Fin m) :
      g k + (if k = i then f i else 0) + (if k = j then f j else 0) =
      f k + (if k = i then g i else 0) + (if k = j then g j else 0) := by
    by_cases ki : k = i
    · subst k
      simp [ij, Nat.add_comm]
    by_cases kj : k = j
    · subst k
      simp [Ne.symm ij, Nat.add_comm]
    simp [ki, kj, he k ki kj]
  simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun k _ => H k)

/-- Each of two opposite permutations contributes half of this constant total. -/
private theorem fireMean {m c : ℕ} (f : Fin m → ℕ)
    (hs : ∑ i, (f i + i.val + i.val) = c * m) :
    (∑ i, (f i + (m - 1))) = c * m := by
  calc
    _ = ∑ i : Fin m, (f i + i.val + (Fin.revPerm i).val) := by
      apply sum_congr rfl
      intro i _
      change f i + (m - 1) = f i + i.val + i.rev.val
      rw [Fin.val_rev]
      omega
    _ = c * m := by
      have hh := Equiv.sum_comp Fin.revPerm (fun i : Fin m => i.val)
      simp only [sum_add_distrib] at hs ⊢
      rw [hh]
      exact hs

/-- Move a unit shortage up the list to a row two below the excess row.
At each step the two permutation sums coincide, so spreading repairs the
old row and moves the shortage. -/
private theorem fireTransfer {m c : ℕ} (f : Fin m → ℕ)
    (gap : ∀ i j, f i < f j → ∃ k, f k = f i + 1)
    (i j : Fin m) (dist : f i + 2 ≤ f j) (p q : Equiv.Perm (Fin m))
    (h : ∀ k, f k + (p k).val + (q k).val + (if k = i then 1 else 0) =
      c + (if k = j then 1 else 0)) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k, f k + (a k).val + (b k).val = c := by
  generalize hd : f j - f i = d
  induction d using Nat.strong_induction_on generalizing i p q with
  | h d ih =>
    have ij : i ≠ j := by intro e; subst j; omega
    have hi := h i
    simp [ij] at hi
    by_cases close : f i + 2 = f j
    · have hj := h j
      simp [Ne.symm ij] at hj
      obtain ⟨a, b, hab⟩ := chip p q i j ij (by omega)
      exact ⟨a, b, fun k => by have h1 := hab k; have h2 := h k; omega⟩
    obtain ⟨r, hr⟩ := gap i j (by omega)
    have ir : i ≠ r := by intro e; subst r; omega
    have rj : r ≠ j := by intro e; subst r; omega
    have ht := h r
    simp only [if_neg (Ne.symm ir), if_neg rj] at ht
    obtain ⟨a, b, hab⟩ := chip p q i r ir (by omega)
    exact ih (f j - f r) (by omega) r (by omega) a b
      (fun k => by have h1 := hab k; have h2 := h k; omega) rfl

/-- Equalize a gapless list by smoothing its extrema, inducting on
the sum of squares, then spreading equal permutation sums. -/
private theorem balanced (m c : ℕ) (hm : 2 ≤ m) (f : Fin m → ℕ)
    (gap : ∀ i j, f i < f j → ∃ k, f k = f i + 1)
    (hs : ∑ i, (f i + i.val + i.val) = c * m) :
    ∃ p q : Equiv.Perm (Fin m), ∀ i, f i + (p i).val + (q i).val = c := by
  generalize hd : (∑ k, (f k)^2) = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨i, _, hi⟩ := exists_min_image univ f ne
    obtain ⟨j, _, hj⟩ := exists_max_image univ f ne
    have low (k : Fin m) := hi k (mem_univ _)
    have high (k : Fin m) := hj k (mem_univ _)
    have H := fireMean f hs
    by_cases same : f i = f j
    · have he (k : Fin m) : f k = f i := by
        have := low k
        have := high k
        omega
      have hc : f i + (m - 1) = c := by
        have e : (f i + (m - 1)) * m = c * m := by
          calc
            _ = ∑ _k : Fin m, (f i + (m - 1)) := by simp [Nat.mul_comm]
            _ = _ := by simpa [he] using H
        exact Nat.eq_of_mul_eq_mul_right (by omega) e
      refine ⟨Equiv.refl _, Fin.revPerm, ?_⟩
      intro k
      change f k + k.val + k.rev.val = c
      rw [Fin.val_rev, he]
      omega
    have lt : f i < f j := lt_of_le_of_ne (low j) same
    have dist : f i + 2 ≤ f j := by
      have lc : f i + (m - 1) < c := by
        apply Nat.lt_of_mul_lt_mul_right (a := m)
        calc
          _ = ∑ _k : Fin m, (f i + (m - 1)) := by simp [Nat.mul_comm]
          _ < ∑ k, (f k + (m - 1)) := sum_lt_sum
            (fun k _ => Nat.add_le_add_right (low k) _) ⟨j, mem_univ _, by omega⟩
          _ = _ := H
      have hc : c < f j + (m - 1) := by
        apply Nat.lt_of_mul_lt_mul_right (a := m)
        calc
          _ = ∑ k, (f k + (m - 1)) := H.symm
          _ < ∑ _k : Fin m, (f j + (m - 1)) := sum_lt_sum
            (fun k _ => Nat.add_le_add_right (high k) _) ⟨i, mem_univ _, by omega⟩
          _ = _ := by simp [Nat.mul_comm]
      omega
    have ij : i ≠ j := by intro e; subst j; omega
    let g (k : Fin m) := if k = i then f i + 1 else if k = j then f j - 1 else f k
    have gi : g i = f i + 1 := by simp [g]
    have gj : g j + 1 = f j := by simp [g, Ne.symm ij]; omega
    have ge (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : g k = f k := by simp [g, ki, kj]
    have rng (k : Fin m) : f i ≤ g k ∧ g k ≤ f j := by
      have := low k
      have := high k
      unfold g
      split_ifs <;> omega
    have gapg : ∀ a b, g a < g b → ∃ k, g k = g a + 1 := by
      intro a b ab
      by_cases succ : g b = g a + 1
      · exact ⟨b, succ⟩
      have ha := rng a
      have hb := rng b
      obtain ⟨k, hk⟩ := fireBetween f gap i j (g a + 1) (by omega) (by omega)
      have ki : k ≠ i := by intro h; subst k; omega
      have kj : k ≠ j := by intro h; subst k; omega
      exact ⟨k, (ge k ki kj).trans hk⟩
    have sg : (∑ k, (g k + k.val + k.val)) = c * m := by
      have h := fireEdit (fun k => f k + k.val + k.val) (fun k => g k + k.val + k.val)
        i j ij (fun k ki kj => by rw [ge k ki kj])
      omega
    have dg : (∑ k, (g k)^2) < d := by
      have h := fireEdit (fun k => (f k)^2) (fun k => (g k)^2)
        i j ij (fun k ki kj => by rw [ge k ki kj])
      have hlt : (g i)^2 + (g j)^2 < (f i)^2 + (f j)^2 := by
        rw [gi, ← gj]
        nlinarith
      omega
    obtain ⟨p, q, he⟩ := ih _ dg g gapg sg rfl
    apply fireTransfer f gap i j dist p q
    intro k
    have hk := he k
    by_cases ki : k = i
    · subst k; simp [ij]; omega
    by_cases kj : k = j
    · subst k; simp [Ne.symm ij]; omega
    simp [ki, kj, ← ge k ki kj, hk]


/-- Any monotone profile with `2 ≤ r ≤ L + 1` rows and top multiplicity `2 ≤ x L`
admits two full interval peels via `R3`, closing unconditionally via `balanced`. -/
private lemma two_intervals {n L r c : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (hwide : r ≤ L + 1)
    (_hc : L ≤ c) (x : ℕ → ℕ) (hx : ∀ v < L, x (v + 1) ≤ x v) (h2 : 2 ≤ x L)
    (mass : ∑ v ∈ range (L + 1), x v = n * r)
    (wt : ∑ v ∈ range (L + 1), v * x v = c * r) :
    ∃ B : Fin r → Multiset ℕ, (∀ i, IsBlock n L c (B i)) ∧
      ∑ i, B i = countMultiset L x := by
  have sz : (countMultiset L x).card = n * r :=
    (OMA.R_finance_monotone_count_vector_blocks_R3.mass L x).trans mass
  have wtot : (countMultiset L x).sum = c * r :=
    (OMA.R_finance_monotone_count_vector_blocks_R3.weight L x).trans wt
  obtain ⟨a, z, am, hz, cut⟩ :=
    OMA.R_finance_monotone_count_vector_blocks_R3.peel hr hwide hx (Or.inr (by omega))
  have na : n = (n - 1) + 1 := by omega
  have sz' : (countMultiset L x).card = ((n - 1) + 1) * r := by rw [← na, sz]
  obtain ⟨size, bal⟩ :=
    OMA.R_finance_monotone_count_vector_blocks_R3.strip _ _ cut sz' wtot
  have hzL : 0 < z L := by
    have hcnt := congrArg (Multiset.count L) cut
    rw [Multiset.count_add, count_countMultiset, count_countMultiset,
      if_pos le_rfl, if_pos le_rfl, Multiset.count_sum'] at hcnt
    have hsum1 : (∑ i : Fin r, Multiset.count L ({a + i.val} : Multiset ℕ)) ≤ 1 := by
      have hle : ∀ i : Fin r, Multiset.count L ({a + i.val} : Multiset ℕ) =
          if i.val = L - a then 1 else 0 := by
        intro i
        rw [Multiset.count_singleton]
        have hiff : L = a + i.val ↔ i.val = L - a := by omega
        simp [hiff]
      simp_rw [hle]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = L - a then 1 else 0)]
      by_cases hlt : L - a < r
      · rw [sum_eq_single (L - a)]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact (hmem (mem_range.mpr hlt)).elim
      · have hz : (∑ k ∈ range r, if k = L - a then 1 else 0) = 0 :=
          sum_eq_zero fun b hb => if_neg (by have := mem_range.mp hb; omega)
        omega
    omega
  obtain ⟨b, w, bm, hw, second⟩ :=
    OMA.R_finance_monotone_count_vector_blocks_R3.peel hr hwide hz (Or.inr hzL)
  rw [second, Multiset.card_add] at size
  have nc : (∑ i : Fin r, ({b + i.val} : Multiset ℕ)).card = r := by
    change Multiset.cardHom _ = _
    rw [map_sum]
    simp
  rw [nc, show n - 1 = (n - 2) + 1 by omega, Nat.succ_mul] at size
  obtain ⟨B, hB, eB, good⟩ :=
    OMA.R_finance_monotone_count_vector_blocks_R3.stable (n := n - 2) (m := r)
      (countMultiset L w) (by omega)
  have gap := OMA.R_finance_monotone_count_vector_blocks_R3.no_gaps hw B hB eB good
  rw [second, Multiset.sum_add, OMA.R_finance_monotone_count_vector_blocks_R3.total] at bal
  simp only [Multiset.sum_singleton, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at bal
  have ab : a + b ≤ c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
    rw [Nat.add_mul, mul_comm b]
    omega
  have sums : ∑ i, ((B i).sum + i.val + i.val) = (c - (a + b)) * r := by
    rw [sum_add_distrib, sum_add_distrib, ← OMA.R_finance_monotone_count_vector_blocks_R3.total,
      eB, Nat.sub_mul, Nat.add_mul, mul_comm b]
    omega
  obtain ⟨p, q, pq⟩ := balanced r (c - (a + b)) hr (fun i => (B i).sum) gap sums
  refine OMA.R_finance_monotone_count_vector_blocks_R3.finish
    (fun i => B i + ({b + (p i).val} : Multiset ℕ) + ({a + (q i).val} : Multiset ℕ)) ?_ ?_ ?_
  · intro i
    simp only [Multiset.card_add, hB, Multiset.card_singleton]
    omega
  · intro i
    have := pq i
    simp only [Multiset.sum_add, Multiset.sum_singleton]
    omega
  · rw [sum_add_distrib, sum_add_distrib, eB, cut, second,
      Equiv.sum_comp p (fun i => ({b + i.val} : Multiset ℕ)),
      Equiv.sum_comp q (fun i => ({a + i.val} : Multiset ℕ))]

/-! ### Section 5: Doubled two-staircase splitting and block concatenation -/

private lemma sum_tri_six (L : ℕ) :
    6 * (∑ j ∈ range (L + 1), j * (j + 1) / 2) = L * (L + 1) * (L + 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih]
    have h2 : 2 ∣ (L + 1) * (L + 2) := by
      have := Nat.even_mul_succ_self (L + 1)
      exact this.two_dvd
    have hdiv : (L + 1) * (L + 2) / 2 * 2 = (L + 1) * (L + 2) := Nat.div_mul_cancel h2
    have h6 : 6 * ((L + 1) * (L + 2) / 2) = 3 * ((L + 1) * (L + 2)) := by omega
    rw [h6]
    ring

private lemma layer_eval (L : ℕ) (f : ℕ → ℕ) :
    (∑ v ∈ range (L + 1), ∑ k ∈ range (L + 1), if v ≤ k then f k else 0) =
      ∑ k ∈ range (L + 1), f k * (k + 1) ∧
    (∑ v ∈ range (L + 1), v * ∑ k ∈ range (L + 1), if v ≤ k then f k else 0) =
      ∑ k ∈ range (L + 1), f k * (k * (k + 1) / 2) := by
  constructor
  · rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have hkL : k ≤ L := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [← sum_filter]
    have hfilt : (range (L + 1)).filter (· ≤ k) = range (k + 1) := by
      ext v; simp only [mem_filter, mem_range]; omega
    rw [hfilt, sum_const, card_range, smul_eq_mul, mul_comm]
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have hkL : k ≤ L := Nat.le_of_lt_succ (mem_range.mp hk)
    have hmul : ∑ v ∈ range (L + 1), v * (if v ≤ k then f k else 0) =
        ∑ v ∈ range (L + 1), if v ≤ k then v * f k else 0 :=
      sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hmul, ← sum_filter]
    have hfilt : (range (L + 1)).filter (· ≤ k) = range (k + 1) := by
      ext v; simp only [mem_filter, mem_range]; omega
    rw [hfilt, ← sum_mul, sum_range_id, Nat.add_sub_cancel, mul_comm (k + 1) k, mul_comm]

private lemma doubleSplit {n L m c : ℕ} (hL : 5 ≤ L) (hn : 2 ≤ n)
    (h2c : 2 * c ≤ L * n) (hm : L ^ 2 * (L + 1) ^ 2 * (L + 2) < 4 * m)
    (y : ℕ → ℕ) (hy : ∀ v < L, y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (L + 1), y v = n * m)
    (wt : ∑ v ∈ range (L + 1), v * y v = c * m) :
    ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ 2 * r + L + 1 < m ∧
      (∀ v ≤ L, y v = 2 * x v + z v) ∧
      (∀ v < L, x (v + 1) ≤ x v) ∧ (∀ v < L, z (v + 1) ≤ z v) ∧
      ∑ v ∈ range (L + 1), x v = n * r ∧ ∑ v ∈ range (L + 1), v * x v = c * r := by
  let d : ℕ → ℕ := fun j => if j < L then y j - y (j + 1) else y L
  let P : ℕ → ℕ := fun j => j + 1
  let Q : ℕ → ℕ := fun j => j * (j + 1) / 2
  have hQ2 : ∀ j, 2 * Q j = j * (j + 1) := by
    intro j
    have h2 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
    have := Nat.div_mul_cancel h2
    dsimp [Q]; omega
  have hd_rep : ∀ v ≤ L, y v = ∑ k ∈ range (L + 1), if v ≤ k then d k else 0 := by
    intro v hv
    have hdown : ∀ t ≤ L, y (L - t) = ∑ k ∈ range (L + 1), if L - t ≤ k then d k else 0 := by
      intro t ht
      induction t with
      | zero =>
        simp only [Nat.sub_zero]
        rw [sum_eq_single L]
        · simp [d]
        · intro k hk hne
          have hkL := mem_range.mp hk
          rw [if_neg (by omega)]
        · intro hmem; exact (hmem (mem_range.mpr (by omega))).elim
      | succ t iht =>
        have hlt : L - (t + 1) < L := by omega
        have hstep : L - (t + 1) + 1 = L - t := by omega
        have hle := hy (L - (t + 1)) hlt
        rw [hstep] at hle
        have hsum_step : (∑ k ∈ range (L + 1), if L - (t + 1) ≤ k then d k else 0) =
            d (L - (t + 1)) + ∑ k ∈ range (L + 1), if L - t ≤ k then d k else 0 := by
          have hite : ∀ k ∈ range (L + 1),
              (if L - (t + 1) ≤ k then d k else 0) =
              (if k = L - (t + 1) then d k else 0) + (if L - t ≤ k then d k else 0) := by
            intro k _
            split_ifs <;> omega
          rw [sum_congr rfl hite, sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
        rw [hsum_step, ← iht (by omega)]
        simp only [d, if_pos hlt, hstep]
        omega
    simpa [Nat.sub_sub_self hv] using hdown (L - v) (Nat.sub_le L v)
  have hd_mass : ∑ j ∈ range (L + 1), d j * P j = n * m := by
    rw [← mass]
    have hcongr : ∑ v ∈ range (L + 1), y v =
        ∑ v ∈ range (L + 1), ∑ k ∈ range (L + 1), if v ≤ k then d k else 0 :=
      sum_congr rfl fun v hv => hd_rep v (Nat.le_of_lt_succ (mem_range.mp hv))
    rw [hcongr]
    exact (layer_eval L d).1.symm
  have hd_wt : ∑ j ∈ range (L + 1), d j * Q j = c * m := by
    rw [← wt]
    have hcongr : ∑ v ∈ range (L + 1), v * y v =
        ∑ v ∈ range (L + 1), v * ∑ k ∈ range (L + 1), if v ≤ k then d k else 0 :=
      sum_congr rfl fun v hv => by rw [hd_rep v (Nat.le_of_lt_succ (mem_range.mp hv))]
    rw [hcongr]
    exact (layer_eval L d).2.symm
  let a : ℕ → ℕ := fun j => n * Q j - c * P j
  let b : ℕ → ℕ := fun j => c * P j - n * Q j
  have hab_bal : ∑ j ∈ range (L + 1), d j * a j = ∑ j ∈ range (L + 1), d j * b j := by
    have h1 : (∑ j ∈ range (L + 1), d j * a j) + ∑ j ∈ range (L + 1), d j * (c * P j) =
        (∑ j ∈ range (L + 1), d j * b j) + ∑ j ∈ range (L + 1), d j * (n * Q j) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp [a, b]
      by_cases h : c * P j ≤ n * Q j
      · rw [Nat.sub_eq_zero_of_le h, mul_zero, zero_add, ← mul_add, Nat.sub_add_cancel h]
      · have h' : n * Q j ≤ c * P j := by omega
        rw [Nat.sub_eq_zero_of_le h', mul_zero, zero_add, ← mul_add, Nat.sub_add_cancel h']
    have h2 : ∑ j ∈ range (L + 1), d j * (c * P j) = c * (n * m) := by
      rw [← hd_mass, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h3 : ∑ j ∈ range (L + 1), d j * (n * Q j) = n * (c * m) := by
      rw [← hd_wt, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h2, h3] at h1
    have hcomm : c * (n * m) = n * (c * m) := by ring
    omega
  have hbig : ∃ i ∈ range (L + 1), n * L ^ 2 * (L + 1) < 2 * d i := by
    by_contra! hall
    have hsum_P : 2 * ∑ j ∈ range (L + 1), P j = (L + 1) * (L + 2) := by
      have h1 : ∑ j ∈ range (L + 1), P j = ∑ j ∈ range (L + 1), (j + 1) := rfl
      rw [h1, sum_add_distrib, sum_range_id, Nat.add_sub_cancel, sum_const, card_range,
        smul_eq_mul, mul_one]
      have h2 : 2 ∣ (L + 1) * L := by rw [mul_comm]; exact (Nat.even_mul_succ_self L).two_dvd
      have hdiv := Nat.div_mul_cancel h2
      have hmul_eq : (L + 1) * L + 2 * (L + 1) = (L + 1) * (L + 2) := by ring
      omega
    have hle : 4 * (n * m) ≤ n * L ^ 2 * (L + 1) ^ 2 * (L + 2) := by
      calc
        4 * (n * m) = ∑ j ∈ range (L + 1), (2 * d j) * (2 * P j) := by
          rw [← hd_mass, mul_sum]
          exact sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j ∈ range (L + 1), (n * L ^ 2 * (L + 1)) * (2 * P j) :=
          sum_le_sum fun j hj => Nat.mul_le_mul_right _ (hall j hj)
        _ = (n * L ^ 2 * (L + 1)) * (2 * ∑ j ∈ range (L + 1), P j) := by
          rw [← mul_sum, ← mul_sum]
        _ = (n * L ^ 2 * (L + 1)) * ((L + 1) * (L + 2)) := by rw [hsum_P]
        _ = n * L ^ 2 * (L + 1) ^ 2 * (L + 2) := by ring
    have hlt : n * (L ^ 2 * (L + 1) ^ 2 * (L + 2)) < n * (4 * m) :=
      Nat.mul_lt_mul_of_pos_left hm (by omega)
    nlinarith
  obtain ⟨i, hi_mem, hdi⟩ := hbig
  have hiL : i ≤ L := Nat.le_of_lt_succ (mem_range.mp hi_mem)
  have hsum_b : 4 * ∑ j ∈ range (L + 1), b j ≤ n * L ^ 2 * (L + 1) := by
    have hbL : b L = 0 := by
      dsimp [b, P]
      have hqL := hQ2 L
      have : c * (L + 1) ≤ n * Q L := by nlinarith
      omega
    rw [sum_range_succ, hbL, add_zero]
    have hle1 : ∑ j ∈ range L, b j ≤ ∑ j ∈ range L, c * (j + 1) :=
      sum_le_sum fun j _ => Nat.sub_le _ _
    have hP_sum : 2 * ∑ j ∈ range L, (j + 1) = L * (L + 1) := by
      rw [sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, mul_one]
      have h2 : 2 ∣ L * (L - 1) := Nat.even_mul_pred_self L |>.two_dvd
      have hdiv := Nat.div_mul_cancel h2
      have hpred : L * (L - 1) + 2 * L = L * (L + 1) := by
        zify [show 1 ≤ L by omega]; ring
      omega
    calc
      4 * ∑ j ∈ range L, b j ≤ 4 * ∑ j ∈ range L, c * (j + 1) := Nat.mul_le_mul_left 4 hle1
      _ = 2 * c * (2 * ∑ j ∈ range L, (j + 1)) := by rw [← mul_sum]; ring
      _ = 2 * c * (L * (L + 1)) := by rw [hP_sum]
      _ ≤ (L * n) * (L * (L + 1)) := Nat.mul_le_mul_right _ h2c
      _ = n * L ^ 2 * (L + 1) := by ring
  have hsum_a : 4 * ∑ j ∈ range (L + 1), a j ≤ n * L ^ 2 * (L + 1) := by
    have hle1 : ∑ j ∈ range (L + 1), a j ≤ ∑ j ∈ range (L + 1), n * Q j :=
      sum_le_sum fun j _ => Nat.sub_le _ _
    have h6 : 6 * ∑ j ∈ range (L + 1), a j ≤ n * L * (L + 1) * (L + 2) := by
      calc
        6 * ∑ j ∈ range (L + 1), a j ≤ 6 * ∑ j ∈ range (L + 1), n * Q j :=
          Nat.mul_le_mul_left 6 hle1
        _ = n * (6 * ∑ j ∈ range (L + 1), Q j) := by rw [← mul_sum]; ring
        _ = n * (L * (L + 1) * (L + 2)) := by rw [sum_tri_six L]
        _ = n * L * (L + 1) * (L + 2) := by ring
    have hLcmp : 4 * (n * L * (L + 1) * (L + 2)) ≤ 6 * (n * L ^ 2 * (L + 1)) := by
      have h4L : 4 * (L + 2) ≤ 6 * L := by omega
      calc
        4 * (n * L * (L + 1) * (L + 2)) = (n * L * (L + 1)) * (4 * (L + 2)) := by ring
        _ ≤ (n * L * (L + 1)) * (6 * L) := Nat.mul_le_mul_left _ h4L
        _ = 6 * (n * L ^ 2 * (L + 1)) := by ring
    omega
  have mk_split : ∀ (r : ℕ) (dx : ℕ → ℕ), 0 < r → 2 * r + L + 1 < m →
      (∀ k ≤ L, 2 * dx k ≤ d k) →
      (∑ k ∈ range (L + 1), dx k * P k = n * r) →
      (∑ k ∈ range (L + 1), dx k * Q k = c * r) →
      ∃ (r' : ℕ) (x z : ℕ → ℕ), 0 < r' ∧ 2 * r' + L + 1 < m ∧
        (∀ v ≤ L, y v = 2 * x v + z v) ∧
        (∀ v < L, x (v + 1) ≤ x v) ∧ (∀ v < L, z (v + 1) ≤ z v) ∧
        ∑ v ∈ range (L + 1), x v = n * r' ∧ ∑ v ∈ range (L + 1), v * x v = c * r' := by
    intro r dx hr hrm hdx hmx hwx
    let dz : ℕ → ℕ := fun k => d k - 2 * dx k
    let x : ℕ → ℕ := fun v => ∑ k ∈ range (L + 1), if v ≤ k then dx k else 0
    let z : ℕ → ℕ := fun v => ∑ k ∈ range (L + 1), if v ≤ k then dz k else 0
    refine ⟨r, x, z, hr, hrm, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [hd_rep v hv]
      simp only [x, z, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hkL := Nat.le_of_lt_succ (mem_range.mp hk)
      have hle := hdx k hkL
      by_cases hvk : v ≤ k
      · simp only [if_pos hvk, dz]; omega
      · simp [hvk]
    · intro v _
      exact sum_le_sum fun k _ => by split_ifs <;> omega
    · intro v _
      exact sum_le_sum fun k _ => by split_ifs <;> omega
    · exact (layer_eval L dx).1.trans hmx
    · exact (layer_eval L dx).2.trans hwx
  by_cases hai : 0 < a i
  · have hdi_gt : 2 * ∑ j ∈ range (L + 1), b j < d i := by omega
    have hex : ∃ j ∈ range (L + 1), 0 < b j ∧ 2 * a i ≤ d j := by
      by_contra! hno
      have hlt : ∑ j ∈ range (L + 1), (2 * a i) * b j < d i * a i := by
        rw [← mul_sum]
        calc
          2 * a i * ∑ j ∈ range (L + 1), b j = (2 * ∑ j ∈ range (L + 1), b j) * a i := by ring
          _ < d i * a i := Nat.mul_lt_mul_of_pos_right hdi_gt hai
      have hle1 : d i * a i ≤ ∑ j ∈ range (L + 1), d j * a j :=
        single_le_sum (f := fun j => d j * a j) (fun _ _ => Nat.zero_le _) hi_mem
      have hle2 : ∑ j ∈ range (L + 1), d j * b j ≤ ∑ j ∈ range (L + 1), (2 * a i) * b j := by
        refine sum_le_sum fun j hj => ?_
        by_cases hbj : 0 < b j
        · exact Nat.mul_le_mul_right _ (hno j hj hbj).le
        · simp [show b j = 0 by omega]
      omega
    obtain ⟨j, hj_mem, hbj, hdj⟩ := hex
    have hjL : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj_mem)
    have hbi0 : b j ≤ ∑ k ∈ range (L + 1), b k :=
      single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hj_mem
    have hdi_bj : 2 * b j ≤ d i := by omega
    have hne : j ≠ i := by
      intro heq; subst heq; dsimp [a, b] at hai hbj; omega
    have hji : j < i := by
      have hqi : c * (i + 1) < n * Q i := by dsimp [a, P] at hai; omega
      have hqj : n * Q j < c * (j + 1) := by dsimp [b, P] at hbj; omega
      have h2i := hQ2 i
      have h2j := hQ2 j
      have h1 : 2 * c * (i + 1) < (n * i) * (i + 1) := by
        calc
          2 * c * (i + 1) = 2 * (c * (i + 1)) := by ring
          _ < 2 * (n * Q i) := by omega
          _ = n * (2 * Q i) := by ring
          _ = n * (i * (i + 1)) := by rw [h2i]
          _ = (n * i) * (i + 1) := by ring
      have h2 : (n * j) * (j + 1) < 2 * c * (j + 1) := by
        calc
          (n * j) * (j + 1) = n * (j * (j + 1)) := by ring
          _ = n * (2 * Q j) := by rw [h2j]
          _ = 2 * (n * Q j) := by ring
          _ < 2 * (c * (j + 1)) := by omega
          _ = 2 * c * (j + 1) := by ring
      have h1' : 2 * c < n * i := Nat.lt_of_mul_lt_mul_right h1
      have h2' : n * j < 2 * c := Nat.lt_of_mul_lt_mul_right h2
      exact Nat.lt_of_mul_lt_mul_left (h2'.trans h1')
    have hle_cross : Q j * P i ≤ Q i * P j := by
      have h2le : 2 * (Q j * P i) ≤ 2 * (Q i * P j) := by
        dsimp [P]
        calc
          2 * (Q j * (i + 1)) = (2 * Q j) * (i + 1) := by ring
          _ = j * ((j + 1) * (i + 1)) := by rw [hQ2 j]; ring
          _ ≤ i * ((j + 1) * (i + 1)) := Nat.mul_le_mul_right _ (by omega)
          _ = (i * (i + 1)) * (j + 1) := by ring
          _ = (2 * Q i) * (j + 1) := by rw [← hQ2 i]
          _ = 2 * (Q i * (j + 1)) := by ring
      omega
    let r := Q i * P j - Q j * P i
    have h2r : 2 * r = (i + 1) * (j + 1) * (i - j) := by
      have h2i := hQ2 i
      have h2j := hQ2 j
      dsimp [r, P]
      have hadd : 2 * (Q i * (j + 1) - Q j * (i + 1)) + 2 * (Q j * (i + 1)) =
          2 * (Q i * (j + 1)) := by
        have : Q j * (i + 1) ≤ Q i * (j + 1) := hle_cross
        omega
      have hL1 : 2 * (Q i * (j + 1)) = i * (i + 1) * (j + 1) := by
        calc
          2 * (Q i * (j + 1)) = (2 * Q i) * (j + 1) := by ring
          _ = i * (i + 1) * (j + 1) := by rw [h2i]
      have hL2 : 2 * (Q j * (i + 1)) = j * (j + 1) * (i + 1) := by
        calc
          2 * (Q j * (i + 1)) = (2 * Q j) * (i + 1) := by ring
          _ = j * (j + 1) * (i + 1) := by rw [h2j]
      have hL3 : (i + 1) * (j + 1) * (i - j) + j * (j + 1) * (i + 1) =
          i * (i + 1) * (j + 1) := by
        zify [show j ≤ i by omega]; ring
      omega
    have hr_pos : 0 < r := by
      have : 0 < (i + 1) * (j + 1) * (i - j) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
    have hrm : 2 * r + L + 1 < m := by
      have h2r_le : 2 * r ≤ L ^ 2 * (L + 1) := by
        rw [h2r]
        have h1 : i + 1 ≤ L + 1 := by omega
        have h2 : j + 1 ≤ L := by omega
        have h3 : i - j ≤ L := by omega
        calc
          (i + 1) * (j + 1) * (i - j) ≤ (L + 1) * L * L :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          _ = L ^ 2 * (L + 1) := by ring
      have hcmp : 4 * (L ^ 2 * (L + 1) + L + 1) ≤ L ^ 2 * (L + 1) ^ 2 * (L + 2) := by
        have h1 : 4 * (L ^ 2 + 1) ≤ 5 * L ^ 2 := by nlinarith only [hL]
        have h2 : 5 ≤ (L + 1) * (L + 2) := by nlinarith only [hL]
        have h3 : 5 * L ^ 2 ≤ L ^ 2 * ((L + 1) * (L + 2)) := by nlinarith only [h2]
        have h4 : 4 * (L ^ 2 * (L + 1) + L + 1) = (4 * (L ^ 2 + 1)) * (L + 1) := by ring
        have h5 : L ^ 2 * (L + 1) ^ 2 * (L + 2) = (L ^ 2 * ((L + 1) * (L + 2))) * (L + 1) := by ring
        rw [h4, h5]
        exact Nat.mul_le_mul_right (L + 1) (h1.trans h3)
      omega
    let dx : ℕ → ℕ := fun k => if k = i then b j else if k = j then a i else 0
    apply mk_split r dx hr_pos hrm
    · intro k _
      dsimp [dx]
      split_ifs with hki hkj
      · subst hki; exact hdi_bj
      · subst hkj; exact hdj
      · omega
    · have hsum_dx : ∑ k ∈ range (L + 1), dx k * P k = b j * P i + a i * P j := by
        have hsplit : ∀ k ∈ range (L + 1), dx k * P k =
            (if k = i then b j * P i else 0) + (if k = j then a i * P j else 0) := by
          intro k _
          dsimp [dx]
          by_cases hki : k = i
          · subst hki; simp [hne.symm]
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq', sum_ite_eq',
          if_pos hi_mem, if_pos hj_mem]
      rw [hsum_dx]
      have hqi : c * P i ≤ n * Q i := by dsimp [a] at hai; omega
      have hqj : n * Q j ≤ c * P j := by dsimp [b] at hbj; omega
      dsimp [a, b, r]
      zify [hqi, hqj, hle_cross]
      ring
    · have hsum_dx : ∑ k ∈ range (L + 1), dx k * Q k = b j * Q i + a i * Q j := by
        have hsplit : ∀ k ∈ range (L + 1), dx k * Q k =
            (if k = i then b j * Q i else 0) + (if k = j then a i * Q j else 0) := by
          intro k _
          dsimp [dx]
          by_cases hki : k = i
          · subst hki; simp [hne.symm]
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq', sum_ite_eq',
          if_pos hi_mem, if_pos hj_mem]
      rw [hsum_dx]
      have hqi : c * P i ≤ n * Q i := by dsimp [a] at hai; omega
      have hqj : n * Q j ≤ c * P j := by dsimp [b] at hbj; omega
      dsimp [a, b, r]
      zify [hqi, hqj, hle_cross]
      ring
  · by_cases hbi : 0 < b i
    · have hdi_gt : 2 * ∑ j ∈ range (L + 1), a j < d i := by omega
      have hex : ∃ j ∈ range (L + 1), 0 < a j ∧ 2 * b i ≤ d j := by
        by_contra! hno
        have hlt : ∑ j ∈ range (L + 1), (2 * b i) * a j < d i * b i := by
          rw [← mul_sum]
          calc
            2 * b i * ∑ j ∈ range (L + 1), a j = (2 * ∑ j ∈ range (L + 1), a j) * b i := by ring
            _ < d i * b i := Nat.mul_lt_mul_of_pos_right hdi_gt hbi
        have hle1 : d i * b i ≤ ∑ j ∈ range (L + 1), d j * b j :=
          single_le_sum (f := fun j => d j * b j) (fun _ _ => Nat.zero_le _) hi_mem
        have hle2 : ∑ j ∈ range (L + 1), d j * a j ≤ ∑ j ∈ range (L + 1), (2 * b i) * a j := by
          refine sum_le_sum fun j hj => ?_
          by_cases haj : 0 < a j
          · exact Nat.mul_le_mul_right _ (hno j hj haj).le
          · simp [show a j = 0 by omega]
        omega
      obtain ⟨j, hj_mem, haj, hdj⟩ := hex
      have hjL : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj_mem)
      have hai0 : a j ≤ ∑ k ∈ range (L + 1), a k :=
        single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hj_mem
      have hdi_aj : 2 * a j ≤ d i := by omega
      have hne : j ≠ i := by
        intro heq; subst heq; dsimp [a, b] at haj hbi; omega
      have hij : i < j := by
        have hqj : c * (j + 1) < n * Q j := by dsimp [a, P] at haj; omega
        have hqi : n * Q i < c * (i + 1) := by dsimp [b, P] at hbi; omega
        have h2i := hQ2 i
        have h2j := hQ2 j
        have h1 : 2 * c * (j + 1) < (n * j) * (j + 1) := by
          calc
            2 * c * (j + 1) = 2 * (c * (j + 1)) := by ring
            _ < 2 * (n * Q j) := by omega
            _ = n * (2 * Q j) := by ring
            _ = n * (j * (j + 1)) := by rw [h2j]
            _ = (n * j) * (j + 1) := by ring
        have h2 : (n * i) * (i + 1) < 2 * c * (i + 1) := by
          calc
            (n * i) * (i + 1) = n * (i * (i + 1)) := by ring
            _ = n * (2 * Q i) := by rw [h2i]
            _ = 2 * (n * Q i) := by ring
            _ < 2 * (c * (i + 1)) := by omega
            _ = 2 * c * (i + 1) := by ring
        have h1' : 2 * c < n * j := Nat.lt_of_mul_lt_mul_right h1
        have h2' : n * i < 2 * c := Nat.lt_of_mul_lt_mul_right h2
        exact Nat.lt_of_mul_lt_mul_left (h2'.trans h1')
      have hle_cross : Q i * P j ≤ Q j * P i := by
        have h2le : 2 * (Q i * P j) ≤ 2 * (Q j * P i) := by
          dsimp [P]
          calc
            2 * (Q i * (j + 1)) = (2 * Q i) * (j + 1) := by ring
            _ = i * ((i + 1) * (j + 1)) := by rw [hQ2 i]; ring
            _ ≤ j * ((i + 1) * (j + 1)) := Nat.mul_le_mul_right _ (by omega)
            _ = (j * (j + 1)) * (i + 1) := by ring
            _ = (2 * Q j) * (i + 1) := by rw [← hQ2 j]
            _ = 2 * (Q j * (i + 1)) := by ring
        omega
      let r := Q j * P i - Q i * P j
      have h2r : 2 * r = (j + 1) * (i + 1) * (j - i) := by
        have h2i := hQ2 i
        have h2j := hQ2 j
        dsimp [r, P]
        have hadd : 2 * (Q j * (i + 1) - Q i * (j + 1)) + 2 * (Q i * (j + 1)) =
            2 * (Q j * (i + 1)) := by
          have : Q i * (j + 1) ≤ Q j * (i + 1) := hle_cross
          omega
        have hL1 : 2 * (Q j * (i + 1)) = j * (j + 1) * (i + 1) := by
          calc
            2 * (Q j * (i + 1)) = (2 * Q j) * (i + 1) := by ring
            _ = j * (j + 1) * (i + 1) := by rw [h2j]
        have hL2 : 2 * (Q i * (j + 1)) = i * (i + 1) * (j + 1) := by
          calc
            2 * (Q i * (j + 1)) = (2 * Q i) * (j + 1) := by ring
            _ = i * (i + 1) * (j + 1) := by rw [h2i]
        have hL3 : (j + 1) * (i + 1) * (j - i) + i * (i + 1) * (j + 1) =
            j * (j + 1) * (i + 1) := by
          zify [show i ≤ j by omega]; ring
        omega
      have hr_pos : 0 < r := by
        have : 0 < (j + 1) * (i + 1) * (j - i) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega
      have hrm : 2 * r + L + 1 < m := by
        have h2r_le : 2 * r ≤ L ^ 2 * (L + 1) := by
          rw [h2r]
          have h1 : j + 1 ≤ L + 1 := by omega
          have h2 : i + 1 ≤ L := by omega
          have h3 : j - i ≤ L := by omega
          calc
            (j + 1) * (i + 1) * (j - i) ≤ (L + 1) * L * L :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            _ = L ^ 2 * (L + 1) := by ring
        have hcmp : 4 * (L ^ 2 * (L + 1) + L + 1) ≤ L ^ 2 * (L + 1) ^ 2 * (L + 2) := by
          have h1 : 4 * (L ^ 2 + 1) ≤ 5 * L ^ 2 := by nlinarith only [hL]
          have h2 : 5 ≤ (L + 1) * (L + 2) := by nlinarith only [hL]
          have h3 : 5 * L ^ 2 ≤ L ^ 2 * ((L + 1) * (L + 2)) := by nlinarith only [h2]
          have h4 : 4 * (L ^ 2 * (L + 1) + L + 1) = (4 * (L ^ 2 + 1)) * (L + 1) := by ring
          have h5 : L ^ 2 * (L + 1) ^ 2 * (L + 2) = (L ^ 2 * ((L + 1) * (L + 2))) * (L + 1) := by ring
          rw [h4, h5]
          exact Nat.mul_le_mul_right (L + 1) (h1.trans h3)
        omega
      let dx : ℕ → ℕ := fun k => if k = j then b i else if k = i then a j else 0
      apply mk_split r dx hr_pos hrm
      · intro k _
        dsimp [dx]
        split_ifs with hkj hki
        · subst hkj; exact hdj
        · subst hki; exact hdi_aj
        · omega
      · have hsum_dx : ∑ k ∈ range (L + 1), dx k * P k = b i * P j + a j * P i := by
          have hsplit : ∀ k ∈ range (L + 1), dx k * P k =
              (if k = j then b i * P j else 0) + (if k = i then a j * P i else 0) := by
            intro k _
            dsimp [dx]
            by_cases hkj : k = j
            · subst hkj; simp [hne]
            · by_cases hki : k = i
              · subst hki; simp [hkj]
              · simp [hkj, hki]
          rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq', sum_ite_eq',
            if_pos hj_mem, if_pos hi_mem]
        rw [hsum_dx]
        have hqj : c * P j ≤ n * Q j := by dsimp [a] at haj; omega
        have hqi : n * Q i ≤ c * P i := by dsimp [b] at hbi; omega
        dsimp [a, b, r]
        zify [hqi, hqj, hle_cross]
        ring
      · have hsum_dx : ∑ k ∈ range (L + 1), dx k * Q k = b i * Q j + a j * Q i := by
          have hsplit : ∀ k ∈ range (L + 1), dx k * Q k =
              (if k = j then b i * Q j else 0) + (if k = i then a j * Q i else 0) := by
            intro k _
            dsimp [dx]
            by_cases hkj : k = j
            · subst hkj; simp [hne]
            · by_cases hki : k = i
              · subst hki; simp [hkj]
              · simp [hkj, hki]
          rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq', sum_ite_eq',
            if_pos hj_mem, if_pos hi_mem]
        rw [hsum_dx]
        have hqj : c * P j ≤ n * Q j := by dsimp [a] at haj; omega
        have hqi : n * Q i ≤ c * P i := by dsimp [b] at hbi; omega
        dsimp [a, b, r]
        zify [hqi, hqj, hle_cross]
        ring
    · have heq : n * Q i = c * P i := by dsimp [a, b] at hai hbi; omega
      have h2n : 2 * n ≤ d i := by
        have h1 : 4 ≤ L ^ 2 * (L + 1) := by nlinarith only [hL]
        have : 4 * n ≤ n * L ^ 2 * (L + 1) := by nlinarith only [h1, hn]
        omega
      let r := P i
      have hr_pos : 0 < r := by dsimp [r, P]; omega
      have hrm : 2 * r + L + 1 < m := by
        have h1 : 12 ≤ L ^ 2 := by nlinarith only [hL]
        have h2 : 1 ≤ (L + 1) * (L + 2) := by nlinarith only [hL]
        have h3 : 12 ≤ L ^ 2 * ((L + 1) * (L + 2)) := by nlinarith only [h1, h2]
        have h4 : 4 * (3 * (L + 1)) = 12 * (L + 1) := by ring
        have h5 : L ^ 2 * (L + 1) ^ 2 * (L + 2) = (L ^ 2 * ((L + 1) * (L + 2))) * (L + 1) := by ring
        have h6 : 4 * (3 * (L + 1)) ≤ L ^ 2 * (L + 1) ^ 2 * (L + 2) := by
          rw [h4, h5]; exact Nat.mul_le_mul_right (L + 1) h3
        dsimp [r, P]; omega
      let dx : ℕ → ℕ := fun k => if k = i then n else 0
      apply mk_split r dx hr_pos hrm
      · intro k _
        dsimp [dx]
        split_ifs with hki
        · subst hki; exact h2n
        · omega
      · have hsplit : ∀ k ∈ range (L + 1), dx k * P k = if k = i then n * P i else 0 := by
          intro k _; by_cases hki : k = i <;> simp [dx, hki]
        rw [sum_congr rfl hsplit, sum_ite_eq', if_pos hi_mem]
      · have hsplit : ∀ k ∈ range (L + 1), dx k * Q k = if k = i then n * Q i else 0 := by
          intro k _; by_cases hki : k = i <;> simp [dx, hki]
        rw [sum_congr rfl hsplit, sum_ite_eq', if_pos hi_mem, heq]

private lemma concat_blocks {n L c m m1 m2 : ℕ} {x z y : ℕ → ℕ} (hm : m1 + m2 = m)
    (hadd : ∀ v ≤ L, y v = x v + z v)
    (B1 : Fin m1 → Multiset ℕ) (hB1 : ∀ i, IsBlock n L c (B1 i))
    (hs1 : ∑ i, B1 i = countMultiset L x)
    (B2 : Fin m2 → Multiset ℕ) (hB2 : ∀ i, IsBlock n L c (B2 i))
    (hs2 : ∑ i, B2 i = countMultiset L z) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n L c (B i)) ∧
      ∑ i, B i = countMultiset L y := by
  let B : Fin m → Multiset ℕ := fun i =>
    if h : i.val < m1 then B1 ⟨i.val, h⟩ else B2 ⟨i.val - m1, by omega⟩
  refine ⟨B, ?_, ?_⟩
  · intro i
    dsimp [B]
    split_ifs
    · exact hB1 _
    · exact hB2 _
  · have hsumB : ∑ i : Fin m, B i = (∑ i : Fin m1, B1 i) + ∑ i : Fin m2, B2 i := by
      have hcast : ∀ (N : ℕ) (F : Fin N → Multiset ℕ),
          ∑ i : Fin N, F i = ∑ k ∈ range N, if hk : k < N then F ⟨k, hk⟩ else 0 := by
        intro N F
        calc
          ∑ i : Fin N, F i = ∑ i : Fin N, if hk : i.val < N then F ⟨i.val, hk⟩ else 0 :=
            sum_congr rfl fun i _ => by simp [i.isLt]
          _ = ∑ k ∈ range N, if hk : k < N then F ⟨k, hk⟩ else 0 :=
            Fin.sum_univ_eq_sum_range (fun k => if hk : k < N then F ⟨k, hk⟩ else 0) N
      have hrange : range m = range (m1 + m2) := by rw [hm]
      rw [hcast m B, hrange, sum_range_add, hcast m1 B1, hcast m2 B2]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have hk1 : k < m1 := mem_range.mp hk
        simp only [B, dif_pos (show k < m by omega), dif_pos hk1]
      · refine sum_congr rfl fun k hk => ?_
        have hk2 : k < m2 := mem_range.mp hk
        simp only [B, dif_pos (show m1 + k < m by omega),
          dif_neg (show ¬ m1 + k < m1 by omega), dif_pos hk2]
        congr 1
        exact Fin.ext (by dsimp only; omega)
    rw [hsumB, hs1, hs2]
    unfold countMultiset
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [← Multiset.replicate_add, ← hadd v (Nat.le_of_lt_succ (mem_range.mp hv))]

/-! ### Section 6: Main reduction theorem -/

private lemma block_lift_K {n L K c : ℕ} (hLK : L ≤ K) {b : Multiset ℕ}
    (hb : IsBlock n L c b) : IsBlock n K c b :=
  ⟨hb.1, fun x hx => (hb.2.1 x hx).trans hLK, hb.2.2⟩

private lemma trim_pos {n K m c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c) (y : ℕ → ℕ)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (wt : ∑ v ∈ range (K + 1), v * y v = c * m) :
    ∃ L, 1 ≤ L ∧ L ≤ K ∧ 0 < y L ∧
      ∑ v ∈ range (L + 1), y v = n * m ∧
      ∑ v ∈ range (L + 1), v * y v = c * m ∧
      countMultiset L y = countMultiset K y := by
  obtain ⟨L, hLK, hpos, heq⟩ := OMA.R_finance_monotone_count_vector_blocks_R3.trim K y
  have hmass : ∑ v ∈ range (L + 1), y v = n * m := by
    rw [← OMA.R_finance_monotone_count_vector_blocks_R3.mass L y, ← heq,
      OMA.R_finance_monotone_count_vector_blocks_R3.mass K y, mass]
  have hwt : ∑ v ∈ range (L + 1), v * y v = c * m := by
    rw [← OMA.R_finance_monotone_count_vector_blocks_R3.weight L y, ← heq,
      OMA.R_finance_monotone_count_vector_blocks_R3.weight K y, wt]
  rcases hpos with rfl | hpos
  · simp at hwt
    have : 0 < c * m := Nat.mul_pos hc hm
    omega
  · by_cases hL0 : L = 0
    · subst hL0
      simp at hwt
      have : 0 < c * m := Nat.mul_pos hc hm
      omega
    · exact ⟨L, by omega, hLK, hpos, hmass, hwt, heq.symm⟩

private lemma reduce_blocks (sat : H1) (slk : H2) :
    ∀ n : ℕ, 2 ≤ n → ∀ m K c : ℕ, 1 ≤ K → K + 1 < m → K ≤ c → 2 * n < c →
      ∀ y : ℕ → ℕ, (∀ v < K, y (v + 1) ≤ y v) →
        ∑ v ∈ range (K + 1), y v = n * m →
        ∑ v ∈ range (K + 1), v * y v = c * m →
        ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
          ∑ i, B i = countMultiset K y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro K c hK hKm hKc h2n y hy mass wt
      have hm1 : 1 ≤ m := by omega
      obtain ⟨L, hL1, hLK, hyL, massL, wtL, eqL⟩ := trim_pos hm1 (by omega) y mass wt
      have hyL_mono : ∀ v < L, y (v + 1) ≤ y v := fun v hv => hy v (by omega)
      have hLm : L + 1 < m := by omega
      have hLc : L ≤ c := by omega
      have h2c_le : 2 * c ≤ L * n := mono_avg_le hm1 y hyL_mono massL wtL
      have hL5 : 5 ≤ L := by nlinarith
      suffices hsuff : ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n L c (B i)) ∧
          ∑ i, B i = countMultiset L y by
        obtain ⟨B, hB, hsum⟩ := hsuff
        exact ⟨B, fun i => block_lift_K hLK (hB i), hsum.trans eqL⟩
      -- 1. Uniform boundary 2 * c = L * n (includes all n = 2)
      by_cases hunif : 2 * c = L * n
      · have hconst := mono_uniform_of_eq y hyL_mono massL wtL hunif
        have hmass_u : (L + 1) * y 0 = n * m := by
          have h1 : ∑ v ∈ range (L + 1), y v = ∑ _v ∈ range (L + 1), y 0 :=
            sum_congr rfl fun v hv => hconst v (Nat.le_of_lt_succ (mem_range.mp hv))
          rw [h1, sum_const, card_range, smul_eq_mul] at massL
          exact massL
        obtain ⟨B, hB, hsum⟩ := uniform_blocks n L m c (y 0) hn hL1 hm1 hunif hmass_u
        refine ⟨B, hB, hsum.trans ?_⟩
        unfold countMultiset
        exact sum_congr rfl fun v hv => by rw [hconst v (Nat.le_of_lt_succ (mem_range.mp hv))]
      have h2c_lt : 2 * c < L * n := by omega
      have hn3 : 3 ≤ n := by
        by_contra h
        have hn2 : n = 2 := by omega
        subst hn2
        omega
      -- 2. Sparse high elements (closed by R3.H1.R1.sparse)
      by_cases hsp : (∑ v ∈ range (L - 2), y (3 + v)) ≤ m
      · have hL_eq : L - 2 + 2 = L := by omega
        have hres := OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.sparse
          (k := L - 2) (c := c) hn hm1 (by omega) y (by intro i hi; exact hyL_mono i (by omega))
          (by simpa [hL_eq] using massL) (by simpa [hL_eq] using wtL)
          (by rw [OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.high_card]; exact hsp)
        simpa [hL_eq] using hres
      have hmany : m < ∑ v ∈ range (L - 2), y (3 + v) := Nat.lt_of_not_ge hsp
      -- 3. Large odd-index pair stock (closed by manyPairs)
      by_cases hstock : L - 1 ≤ ∑ i ∈ range ((L + 1) / 2), y (2 * i + 1) / m
      · exact manyPairs n L m c hL1 hm1 y hyL_mono massL wtL hstock
      have hthin : (∑ i ∈ range ((L + 1) / 2), y (2 * i + 1) / m) < L - 1 :=
        Nat.lt_of_not_ge hstock
      -- 4. Constant-column peeling
      by_cases hcol : ∃ v ≤ L, L + v ≤ c ∧ 2 * (n - 1) < c - v ∧ m ≤ y v ∧
          (v = L ∨ y (v + 1) + m ≤ y v)
      · obtain ⟨v, hvL, hvc, h2nv, hmv, hstep⟩ := hcol
        let z : ℕ → ℕ := fun t => if t = v then y t - m else y t
        have hz_mono : ∀ i < L, z (i + 1) ≤ z i := by
          intro i hi
          have hle := hyL_mono i hi
          by_cases h1 : i + 1 = v
          · by_cases h2 : i = v
            · omega
            · simp only [z, if_pos h1, if_neg h2]; omega
          · by_cases h2 : i = v
            · subst h2
              simp only [z, if_neg h1, if_pos rfl]
              rcases hstep with rfl | hgap
              · omega
              · omega
            · simp only [z, if_neg h1, if_neg h2]; exact hle
        have hcnt : countMultiset L y = countMultiset L z + Multiset.replicate m v := by
          apply Multiset.ext.mpr
          intro w
          rw [Multiset.count_add, count_countMultiset, count_countMultiset, Multiset.count_replicate]
          by_cases hwv : w = v
          · subst hwv
            simp [z, hvL, Nat.sub_add_cancel hmv]
          · simp [z, hwv, Ne.symm hwv]
        have hz_mass : ∑ t ∈ range (L + 1), z t = (n - 1) * m := by
          have hcard := congrArg Multiset.card hcnt
          rw [Multiset.card_add, Multiset.card_replicate,
            OMA.R_finance_monotone_count_vector_blocks_R3.mass L y,
            OMA.R_finance_monotone_count_vector_blocks_R3.mass L z, massL] at hcard
          rw [Nat.sub_mul, one_mul]
          omega
        have hz_wt : ∑ t ∈ range (L + 1), t * z t = (c - v) * m := by
          have hsum := congrArg Multiset.sum hcnt
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
            OMA.R_finance_monotone_count_vector_blocks_R3.weight L y,
            OMA.R_finance_monotone_count_vector_blocks_R3.weight L z, wtL] at hsum
          rw [Nat.sub_mul, mul_comm v m]
          omega
        obtain ⟨B, hB, hBsum⟩ := ih_n (n - 1) (by omega) (by omega) m L (c - v)
          hL1 hLm (by omega) h2nv z hz_mono hz_mass hz_wt
        refine ⟨fun i => B i + {v}, fun i => ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · rw [Multiset.card_add, (hB i).1, Multiset.card_singleton]; omega
          · intro u hu
            rcases Multiset.mem_add.mp hu with hu' | hu'
            · exact (hB i).2.1 u hu'
            · rw [Multiset.mem_singleton] at hu'; omega
          · rw [Multiset.sum_add, (hB i).2.2, Multiset.sum_singleton]; omega
        · rw [sum_add_distrib, hBsum, sum_const, card_univ, Fintype.card_fin,
            Multiset.nsmul_singleton, ← hcnt]
      have hno_col : ∀ v ≤ L, L + v ≤ c → 2 * (n - 1) < c - v → m ≤ y v →
          v < L ∧ y v < y (v + 1) + m := by
        intro v hvL hvc h2nv hmv
        by_contra hbad
        apply hcol
        exact ⟨v, hvL, hvc, h2nv, hmv, by omega⟩
      have htop : y 0 < y 1 + m := by
        by_cases hm0 : m ≤ y 0
        · exact (hno_col 0 (by omega) (by omega) (by omega) hm0).2
        · omega
      have hwidth : n + 5 ≤ 4 * L := linearWidth n L m hL1 hm1 y hyL_mono massL htop hthin
      -- 5. Doubled two-staircase splitting (reduces to 4 * m ≤ L^2 * (L + 1)^2 * (L + 2))
      by_cases hsplit : ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ 2 * r + L + 1 < m ∧
          (∀ v ≤ L, y v = 2 * x v + z v) ∧
          (∀ v < L, x (v + 1) ≤ x v) ∧ (∀ v < L, z (v + 1) ≤ z v) ∧
          ∑ v ∈ range (L + 1), x v = n * r ∧ ∑ v ∈ range (L + 1), v * x v = c * r
      · obtain ⟨r, x, z, hr_pos, h2r_lt, hy_eq, hx_mono, hz_mono, hx_mass, hx_wt⟩ := hsplit
        have h2x_mono : ∀ v < L, 2 * x (v + 1) ≤ 2 * x v := fun v hv => by
          have := hx_mono v hv; omega
        have h2x_mass : ∑ v ∈ range (L + 1), 2 * x v = n * (2 * r) := by
          rw [← mul_sum, hx_mass]; ring
        have h2x_wt : ∑ v ∈ range (L + 1), v * (2 * x v) = c * (2 * r) := by
          calc
            ∑ v ∈ range (L + 1), v * (2 * x v) = 2 * ∑ v ∈ range (L + 1), v * x v := by
              rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
            _ = 2 * (c * r) := by rw [hx_wt]
            _ = c * (2 * r) := by ring
        have hB1_ex : ∃ B1 : Fin (2 * r) → Multiset ℕ, (∀ i, IsBlock n L c (B1 i)) ∧
            ∑ i, B1 i = countMultiset L (fun v => 2 * x v) := by
          obtain ⟨Lx, hLx1, hLxL, h2xLx, hx_mL, hx_wL, eqLx⟩ :=
            trim_pos (show 1 ≤ 2 * r by omega) (by omega) (fun v => 2 * x v) h2x_mass h2x_wt
          have h2x_m : ∀ v < Lx, 2 * x (v + 1) ≤ 2 * x v := fun v hv => h2x_mono v (by omega)
          by_cases hshort : Lx + 1 < 2 * r
          · obtain ⟨B1, hB1, hs1⟩ := ih_m (2 * r) (by omega) Lx c hLx1 hshort
              (by omega) h2n (fun v => 2 * x v) h2x_m hx_mL hx_wL
            exact ⟨B1, fun i => block_lift_K hLxL (hB1 i), hs1.trans eqLx⟩
          · have h2le : 2 ≤ 2 * x Lx := by omega
            obtain ⟨B1, hB1, hs1⟩ := two_intervals hn (show 2 ≤ 2 * r by omega)
              (by omega) (by omega) (fun v => 2 * x v) h2x_m h2le hx_mL hx_wL
            exact ⟨B1, fun i => block_lift_K hLxL (hB1 i), hs1.trans eqLx⟩
        obtain ⟨B1, hB1, hs1⟩ := hB1_ex
        have hz_mass : ∑ v ∈ range (L + 1), z v = n * (m - 2 * r) := by
          have hadd : (∑ v ∈ range (L + 1), 2 * x v) + ∑ v ∈ range (L + 1), z v = n * m := by
            rw [← sum_add_distrib, ← massL]
            exact sum_congr rfl fun v hv => (hy_eq v (Nat.le_of_lt_succ (mem_range.mp hv))).symm
          rw [h2x_mass] at hadd
          rw [Nat.mul_sub]
          omega
        have hz_wt : ∑ v ∈ range (L + 1), v * z v = c * (m - 2 * r) := by
          have hadd : (∑ v ∈ range (L + 1), v * (2 * x v)) + ∑ v ∈ range (L + 1), v * z v = c * m := by
            rw [← sum_add_distrib, ← wtL]
            refine sum_congr rfl fun v hv => ?_
            rw [hy_eq v (Nat.le_of_lt_succ (mem_range.mp hv))]
            ring
          rw [h2x_wt] at hadd
          rw [Nat.mul_sub]
          omega
        obtain ⟨B2, hB2, hs2⟩ := ih_m (m - 2 * r) (by omega) L c hL1 (by omega) hLc h2n
          z hz_mono hz_mass hz_wt
        exact concat_blocks (show 2 * r + (m - 2 * r) = m by omega) hy_eq B1 hB1 hs1 B2 hB2 hs2
      have hmbd : 4 * m ≤ L ^ 2 * (L + 1) ^ 2 * (L + 2) := by
        by_contra hbig
        exact hsplit (doubleSplit hL5 hn h2c_le (Nat.lt_of_not_ge hbig) y hyL_mono massL wtL)
      -- 6. Final split: saturated c = L (H1) vs strict slack L < c (H2)
      rcases hLc.eq_or_lt with rfl | hLlt
      · exact sat n L m hn3 hL5 h2n hLm hmbd y hyL hyL_mono massL wtL hmany htop hthin hsplit
      · exact slk n L m c hn3 hwidth hL5 hLm hmbd hLlt h2n h2c_lt y hyL hyL_mono massL wtL
          hmany hno_col hthin hsplit

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.H3 := by
  intro sat slk n k m c hn hkm hkc h2n y hy mass wt _
  obtain ⟨B, hB, hsum⟩ := reduce_blocks sat slk n hn m (k + 2) c (by omega) (by omega) hkc h2n
    y hy mass wt
  exact project_to_H3 B hB hsum

end OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1_H3_R1
