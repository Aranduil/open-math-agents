import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R2
import Mathlib

/-!
# Unconditional closure of `span(y) ≤ 2` (three levels) in `R3.H2.R1.H1.R2.H2`

Reduction of `finance-monotone-count-vector-blocks.R3.H2.R1.H1.R2.H2`.
Credit: @Magicalliuning

In the span-1 background unit-repair problem `R3.H2.R1.H1.R2.H2`, `x` and `y` are sorted
step-`0/1` sequences on `[a, b)` with monotone background `u` of span `1` (`u (b - 1) = u a + 1`),
strict interior prefix slack against consecutive targets `t + i`, and `y` no wider than `x`.

Working directly from the complementary residual `d i = (t + i) - (x i + y a + u i)` (without
using the contracted pairing for `g`), this reduction unconditionally discharges all instances
with **`y (b - 1) ≤ y a + 2`** (at most three distinct values in the narrower column `y`):
- Strict endpoint bounds and monotonicity of `d + u` force `d i ∈ {0, 1, 2}` and prevent `0`
  and `2` from both occurring.
- Monotonicity and step-`0/1` guarantee `freq (Ico a b) (y - y a) 1 ≥ 1`, leaving `2 * r + 1`
  copies of `1` in `d` across at most two runs (one per value of `u`).
- At most two indices of `d = 1` are run endpoints; one parity class of the remaining eligible
  left endpoints supplies `r` disjoint adjacent swaps on `x` replacing `(1, 1)` by `(0, 2)` and
  matching the histogram of `y - y a` exactly.

The remaining `3 ≤ span(y)` core splits cleanly into two canonical subproblems:
- `H1`: equal-span core (`y a + 3 ≤ y (b - 1)` and `y (b - 1) - y a = x (b - 1) - x a`),
- `H2`: strictly narrower `y` core (`y a + 3 ≤ y (b - 1)` and `y (b - 1) - y a < x (b - 1) - x a`).
-/

open Finset
open OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R2

namespace OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R2_H2_R1

/-- Equal-span span-1 background core (`3 ≤ span(y) = span(x)`). -/
def H1 : Prop :=
  ∀ (a b t : ℕ) (x y u : ℕ → ℕ), a + 1 < b →
    (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j) → u (b - 1) = u a + 1 →
    y a + 3 ≤ y (b - 1) → y (b - 1) + x a = x (b - 1) + y a →
    (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t + i) →
    (∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t + i)) →
    ∀ (l r : ℕ) (g : ℕ → ℕ), a ≤ l → l < r → r < b → x l = x a → x r = x (b - 1) →
    (∀ i, g i + (if i = r then 1 else 0) = x i + (if i = l then 1 else 0)) →
    (∀ i j, a ≤ i → i ≤ j → j < b → g i ≤ g j ∧ g j + i ≤ g i + j) →
    (∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → g (p i) + y (q i) + u i = t + i) →
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t + i

/-- Strictly narrower span-1 background core (`3 ≤ span(y) < span(x)`). -/
def H2 : Prop :=
  ∀ (a b t : ℕ) (x y u : ℕ → ℕ), a + 1 < b →
    (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j) →
    (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j) → u (b - 1) = u a + 1 →
    y a + 3 ≤ y (b - 1) → y (b - 1) + x a < x (b - 1) + y a →
    (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t + i) →
    (∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t + i)) →
    ∀ (l r : ℕ) (g : ℕ → ℕ), a ≤ l → l < r → r < b → x l = x a → x r = x (b - 1) →
    (∀ i, g i + (if i = r then 1 else 0) = x i + (if i = l then 1 else 0)) →
    (∀ i j, a ≤ i → i ≤ j → j < b → g i ≤ g j ∧ g j + i ≤ g i + j) →
    (∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → g (p i) + y (q i) + u i = t + i) →
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t + i

section Impl

private def freq (s : Finset ℕ) (f : ℕ → ℕ) (v : ℕ) : ℕ :=
  (s.filter (fun i => f i = v)).card

private lemma match_freq (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ v, freq s f v = freq s g v) :
    ∃ p : Equiv.Perm ℕ, (∀ i, i ∉ s → p i = i) ∧ ∀ i ∈ s, g (p i) = f i := by
  classical
  have hc (F : ℕ → ℕ) (v : ℕ) :
      Fintype.card {i : ↥s // F i.val = v} = freq s F v := by
    rw [Fintype.card_subtype, freq, card_filter, card_filter]
    exact (sum_subtype s (fun _ => Iff.rfl) (fun i => if F i = v then (1 : ℕ) else 0)).symm
  let e (v : ℕ) : {i : ↥s // f i.val = v} ≃ {i : ↥s // g i.val = v} :=
    Fintype.equivOfCardEq ((hc f v).trans ((h v).trans (hc g v).symm))
  let q : Equiv.Perm ↥s :=
    Equiv.ofFiberEquiv (f := fun i : ↥s => f i) (g := fun i : ↥s => g i) e
  let E : ↥s ≃ {i : ℕ // i ∈ s} := Equiv.refl _
  refine ⟨q.extendDomain E, fun i hi => Equiv.Perm.extendDomain_apply_not_subtype q E hi, ?_⟩
  intro i hi
  have he : (q.extendDomain E) i = (q ⟨i, hi⟩).val :=
    Equiv.Perm.extendDomain_apply_image q E ⟨i, hi⟩
  rw [he]
  exact Equiv.ofFiberEquiv_map (f := fun i : ↥s => f i) (g := fun i : ↥s => g i) e ⟨i, hi⟩

private lemma total2 (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≤ 2) :
    freq s f 0 + freq s f 1 + freq s f 2 = s.card ∧
    freq s f 1 + 2 * freq s f 2 = ∑ i ∈ s, f i := by
  simp only [freq, card_filter, mul_sum, ← sum_add_distrib]
  constructor
  · calc
      _ = ∑ _ ∈ s, (1 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        have := hf i hi
        split_ifs <;> omega
      _ = _ := by simp
  · apply sum_congr rfl
    intro i hi
    have := hf i hi
    split_ifs <;> omega

private lemma choose_sub {s : Finset ℕ} {r : ℕ} (hr : r ≤ s.card) :
    ∃ t : Finset ℕ, t ⊆ s ∧ t.card = r := by
  induction r generalizing s with
  | zero => exact ⟨∅, empty_subset _, card_empty⟩
  | succ r ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have er := card_erase_of_mem hi
    obtain ⟨t, h, e⟩ := ih (s := s.erase i) (by omega)
    refine ⟨insert i t, insert_subset hi (h.trans (erase_subset _ _)), ?_⟩
    rw [card_insert_of_notMem (fun a => notMem_erase _ _ (h a)), e]

private lemma parity_pick (s : Finset ℕ) (r : ℕ) (hr : 2 * r ≤ s.card + 1) :
    ∃ t : Finset ℕ, t ⊆ s ∧ t.card = r ∧ ∀ i ∈ t, i + 1 ∉ t := by
  have h := card_filter_add_card_filter_not (s := s) (fun i => i % 2 = 0)
  by_cases he : r ≤ (s.filter fun i => i % 2 = 0).card
  · obtain ⟨t, ht, et⟩ := choose_sub he
    refine ⟨t, ht.trans (filter_subset _ _), et, ?_⟩
    intro i hi hj
    have := (mem_filter.mp (ht hi)).2
    have := (mem_filter.mp (ht hj)).2
    omega
  · have ho : r ≤ (s.filter fun i => ¬ i % 2 = 0).card := by omega
    obtain ⟨t, ht, et⟩ := choose_sub ho
    refine ⟨t, ht.trans (filter_subset _ _), et, ?_⟩
    intro i hi hj
    have := (mem_filter.mp (ht hi)).2
    have := (mem_filter.mp (ht hj)).2
    omega

private lemma pairs_span1 {a b r : ℕ} (d u : ℕ → ℕ)
    (hu : ∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j)
    (hd : ∀ i j, a ≤ i → i ≤ j → j < b → d i + u i ≤ d j + u j)
    (nu : u (b - 1) ≤ u a + 1) (many : 2 * r + 1 ≤ freq (Ico a b) d 1) :
    ∃ t : Finset ℕ, t.card = r ∧ (∀ i ∈ t, i + 1 ∉ t) ∧
      ∀ i ∈ t, a ≤ i ∧ i + 1 < b ∧ d i = 1 ∧ d (i + 1) = 1 ∧ u i = u (i + 1) := by
  let S := (Ico a b).filter fun i => d i = 1
  let P := fun i => i + 1 < b ∧ d (i + 1) = 1 ∧ u i = u (i + 1)
  let E := S.filter fun i => ¬ P i
  have inj : Set.InjOn u ↑E := by
    have uniq (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (eq : u i = u j) (lt : i < j) : False := by
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      obtain ⟨ha, di⟩ := mem_filter.mp h1
      obtain ⟨hb, dj⟩ := mem_filter.mp (mem_filter.mp hj).1
      have ai := (mem_Ico.mp ha).1
      have jb := (mem_Ico.mp hb).2
      have v := hu i (i + 1) ai (by omega) (by omega)
      have w := hu (i + 1) j (by omega) lt jb
      have z := hd i (i + 1) ai (by omega) (by omega)
      have z' := hd (i + 1) j (by omega) lt jb
      exact h2 ⟨by omega, by omega, by omega⟩
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (uniq j i hj hi eq.symm)) (le_of_not_gt (uniq i j hi hj eq))
  have sub : E.image u ⊆ {u a, u (b - 1)} := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨ai, ib⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have low := hu a i le_rfl ai ib
    have high := hu i (b - 1) ai (by omega) (by omega)
    simp only [mem_insert, mem_singleton]
    omega
  have ec : E.card ≤ 2 := by
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans card_le_two
  have h : (S.filter P).card + E.card = S.card := card_filter_add_card_filter_not _
  change 2 * r + 1 ≤ S.card at many
  obtain ⟨t, ht, et, dis⟩ := parity_pick (S.filter P) r (by omega)
  refine ⟨t, et, dis, ?_⟩
  intro i hi
  obtain ⟨hi', hp⟩ := mem_filter.mp (ht hi)
  obtain ⟨hab, di⟩ := mem_filter.mp hi'
  exact ⟨(mem_Ico.mp hab).1, hp.1, di, hp.2⟩

private lemma flip_span1 {a b : ℕ} (t : Finset ℕ) (d x u : ℕ → ℕ)
    (apart : ∀ i ∈ t, i + 1 ∉ t)
    (good : ∀ i ∈ t, a ≤ i ∧ i + 1 < b ∧ d i = 1 ∧ d (i + 1) = 1 ∧ u i = u (i + 1))
    (step : ∀ i ∈ t, x (i + 1) = x i + 1)
    (small : ∀ i ∈ Ico a b, d i ≤ 2) :
    ∃ (p : Equiv.Perm ℕ) (f : ℕ → ℕ),
      (∀ i, i ∉ Ico a b → p i = i) ∧ (∀ i ∈ Ico a b, f i ≤ 2) ∧
      (∀ i ∈ Ico a b, x (p i) + f i = x i + d i) ∧
      freq (Ico a b) f 2 = freq (Ico a b) d 2 + t.card := by
  let w := t.image (fun i => i + 1)
  have shift (i : ℕ) (hi : i ∈ t) : i + 1 ∈ w := mem_image_of_mem _ hi
  have pred (i : ℕ) (hi : i ∈ w) : i - 1 ∈ t ∧ 0 < i := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa using hj
  have dis (i : ℕ) (hi : i ∈ w) : i ∉ t := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact apart j hj
  let P := fun i => if i ∈ t then i + 1 else if i ∈ w then i - 1 else i
  have inv : Function.Involutive P := by
    intro i
    by_cases hi : i ∈ t
    · simp [P, hi, apart i hi, shift i hi]
    by_cases wi : i ∈ w
    · have h := pred i wi
      simp [P, hi, wi, h.1, Nat.sub_add_cancel h.2]
    · simp [P, hi, wi]
  let p : Equiv.Perm ℕ := Equiv.ofBijective P inv.bijective
  let f := fun i => if i ∈ t then 0 else if i ∈ w then 2 else d i
  refine ⟨p, f, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [mem_Ico] at hi
    have l : i ∉ t := fun e => by have := good i e; omega
    have r : i ∉ w := fun e => by
      obtain ⟨j, hj, ej⟩ := mem_image.mp e
      have := good j hj
      omega
    change P i = i
    simp [P, l, r]
  · intro i hi
    dsimp [f]
    split_ifs <;> first | exact small i hi | omega
  · intro i _
    change x (P i) + f i = _
    by_cases h : i ∈ t
    · simp [P, f, h, step i h, (good i h).2.2.1]
    by_cases v : i ∈ w
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp v
      simp [P, f, h, shift j hj, step j hj, (good j hj).2.2.2.1, add_assoc]
    · simp [P, f, h, v]
  · have e : (Ico a b).filter (fun i => f i = 2) =
        (Ico a b).filter (fun i => d i = 2) ∪ w := by
      ext i
      by_cases ti : i ∈ t
      · have nw : i ∉ w := fun h => dis i h ti
        simp [f, ti, nw, (good i ti).2.2.1]
      by_cases wi : i ∈ w
      · have ab : i ∈ Ico a b := by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp wi
          have := good j hj
          simp; omega
        simp [f, ti, wi, ab]
      · simp [f, ti, wi]
    have di : Disjoint ((Ico a b).filter (fun i => d i = 2)) w := by
      rw [disjoint_left]
      intro i hi wi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp wi
      have := (mem_filter.mp hi).2
      have := (good j hj).2.2.2.1
      omega
    have cw : w.card = t.card :=
      card_image_of_injOn (fun _ _ _ _ e => Nat.succ.inj e)
    rw [freq, e, card_union_of_disjoint di, cw, freq]

private lemma balance2 {s : Finset ℕ} (d y : ℕ → ℕ)
    (hd : ∀ i ∈ s, d i ≤ 2) (hy : ∀ i ∈ s, y i ≤ 2)
    (one : 0 < freq s y 1)
    (sep : ∀ i ∈ s, ∀ j ∈ s, d i = 2 → d j ≠ 0)
    (same : (∑ i ∈ s, d i) = ∑ i ∈ s, y i) :
    ∃ r, freq s d 2 + r = freq s y 2 ∧ 2 * r + 1 ≤ freq s d 1 := by
  obtain ⟨dm, dw⟩ := total2 s d hd
  obtain ⟨ym, yw⟩ := total2 s y hy
  have h : freq s d 2 ≤ freq s y 2 := by
    by_cases pos : 0 < freq s d 2
    · obtain ⟨i, hi⟩ := card_pos.mp pos
      obtain ⟨is', di⟩ := mem_filter.mp hi
      have e : freq s d 0 = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨j, hj⟩ := card_pos.mp h
        exact sep i is' j (mem_filter.mp hj).1 di (mem_filter.mp hj).2
      omega
    · omega
  exact ⟨freq s y 2 - freq s d 2, by omega, by omega⟩

private lemma recover2 {s : Finset ℕ} (f y : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ≤ 2) (hy : ∀ i ∈ s, y i ≤ 2)
    (same : (∑ i ∈ s, f i) = ∑ i ∈ s, y i) (two : freq s f 2 = freq s y 2) :
    ∃ q : Equiv.Perm ℕ, (∀ i, i ∉ s → q i = i) ∧ ∀ i ∈ s, y (q i) = f i := by
  obtain ⟨fm, fw⟩ := total2 s f hf
  obtain ⟨ym, yw⟩ := total2 s y hy
  apply match_freq
  intro v
  by_cases h : v ≤ 2
  · rcases show v = 0 ∨ v = 1 ∨ v = 2 by omega with rfl | rfl | rfl <;> omega
  · have zero (g : ℕ → ℕ) (hg : ∀ i ∈ s, g i ≤ 2) : freq s g v = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hh
      obtain ⟨i, hi⟩ := card_pos.mp hh
      have := hg i (mem_filter.mp hi).1
      have := (mem_filter.mp hi).2
      omega
    rw [zero f hf, zero y hy]

private lemma middle1 {a b : ℕ} (y : ℕ → ℕ) (ab : a < b)
    (hy : ∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j) (pos : y a < y (b - 1)) :
    0 < freq (Ico a b) (fun i => y i - y a) 1 := by
  let s := (Ico a b).filter fun i => y a < y i
  have ne : s.Nonempty := ⟨b - 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, pos⟩⟩
  let i := s.min' ne
  obtain ⟨hi, yi⟩ := mem_filter.mp (show i ∈ s from min'_mem s ne)
  obtain ⟨ai, ib⟩ := mem_Ico.mp hi
  have lt : a < i := lt_of_le_of_ne ai (fun h => (ne_of_lt yi) (congrArg y h))
  have low : y (i - 1) ≤ y a := by
    by_contra! bad
    have : i ≤ i - 1 := min'_le s _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, bad⟩)
    omega
  have := hy (i - 1) i (by omega) (by omega) ib
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, by change y i - y a = 1; omega⟩⟩

set_option maxHeartbeats 1600000 in
private lemma strict_three_span1 {a b t : ℕ} {x y u : ℕ → ℕ}
    (ab : a + 1 < b)
    (hx : ∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j)
    (hy : ∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j)
    (hu : ∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j)
    (ny : y (b - 1) ≤ y a + 2) (nu : u (b - 1) ≤ u a + 1)
    (tot : (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t + i))
    (strict : ∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t + i)) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t + i := by
  obtain ⟨lo, hi⟩ := ends ab tot strict
  have xt := hx a (b - 1) le_rfl (by omega) (by omega)
  have pos : y a < y (b - 1) := by omega
  let d := fun i => t + i - (x i + y a + u i)
  let Y := fun i => y i - y a
  let S := Ico a b
  have pair (i : ℕ) (ai : a ≤ i) (ib : i < b) : x i + (d i + y a) + u i = t + i := by
    have ux := hu i (b - 1) ai (by omega) (by omega)
    have xi := hx a i le_rfl ai ib
    dsimp [d]; omega
  have shift (i : ℕ) (ai : a ≤ i) (ib : i < b) :
      u a + 1 ≤ d i + u i ∧ d i + u i ≤ u (b - 1) + 1 := by
    have h := pair i ai ib
    have xi := hx a i le_rfl ai ib
    have xj := hx i (b - 1) ai (by omega) (by omega)
    omega
  have small (i : ℕ) (h : i ∈ S) : d i ≤ 2 := by
    obtain ⟨ai, ib⟩ := mem_Ico.mp h
    have := shift i ai ib
    have := hu a i le_rfl ai ib
    omega
  have smY (i : ℕ) (h : i ∈ S) : Y i ≤ 2 := by
    obtain ⟨ai, ib⟩ := mem_Ico.mp h
    have := hy i (b - 1) ai (by omega) (by omega)
    dsimp [Y]; omega
  have sep (i : ℕ) (his : i ∈ S) (j : ℕ) (hjs : j ∈ S) (di : d i = 2) : d j ≠ 0 := by
    obtain ⟨ai, ib⟩ := mem_Ico.mp his
    obtain ⟨aj, jb⟩ := mem_Ico.mp hjs
    have h := pair i ai ib
    have h' := pair j aj jb
    rcases le_total i j with ij | ji
    · have := hx i j ai ij jb
      have := hu a i le_rfl ai ib
      have := hu j (b - 1) aj (by omega) (by omega)
      omega
    · have := hu j i aj ji ib
      have := shift j aj jb
      have := shift i ai ib
      omega
  have mono (i j : ℕ) (ai : a ≤ i) (ij : i ≤ j) (jb : j < b) : d i + u i ≤ d j + u j := by
    have hi := pair i ai (by omega)
    have hj := pair j (by omega) jb
    have := hx i j ai ij jb
    omega
  have ye (i : ℕ) (h : i ∈ S) : Y i + y a = y i :=
    Nat.sub_add_cancel (hy a i le_rfl (mem_Ico.mp h).1 (mem_Ico.mp h).2).1
  have same : (∑ i ∈ S, d i) = ∑ i ∈ S, Y i := by
    have h : (∑ i ∈ S, (x i + (d i + y a) + u i)) =
        ∑ i ∈ S, (x i + (Y i + y a) + u i) := by
      refine (sum_congr rfl fun i hi => pair i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).trans
        (tot.symm.trans ?_)
      exact sum_congr rfl fun i hi => by rw [ye i hi]
    simp only [sum_add_distrib] at h
    omega
  obtain ⟨r, tw, slots⟩ := balance2 d Y small smY (middle1 y (by omega) hy pos) sep same
  obtain ⟨T, ct, dis, good⟩ := pairs_span1 d u hu mono nu slots
  have step (i : ℕ) (hi : i ∈ T) : x (i + 1) = x i + 1 := by
    obtain ⟨ai, ib, di, dj, ui⟩ := good i hi
    have h1 := pair i ai (by omega)
    have h2 := pair (i + 1) (by omega) ib
    omega
  obtain ⟨p, f, off, smf, ef, ff⟩ := flip_span1 T d x u dis good step small
  have fm : (∑ i ∈ S, f i) = ∑ i ∈ S, Y i := by
    have h : (∑ i ∈ S, (x (p i) + f i)) = ∑ i ∈ S, (x i + d i) := sum_congr rfl ef
    have pre : (∑ i ∈ S, x (p i)) = ∑ i ∈ S, x i :=
      preserve (a := a) (b := b) p x (fun i hi => off i (by simp; omega))
    rw [sum_add_distrib, sum_add_distrib, pre, same] at h
    exact Nat.add_left_cancel h
  rw [ct] at ff
  obtain ⟨q, fixq, eq⟩ := recover2 f Y smf smY fm (ff.trans tw)
  have out (i : ℕ) (hi : i < a ∨ b ≤ i) : p i = i ∧ q i = i :=
    ⟨off i (by simp; omega), fixq i (by simp; omega)⟩
  refine ⟨p, q, out, ?_⟩
  intro i ai ib
  have is' : i ∈ S := mem_Ico.mpr ⟨ai, ib⟩
  have qi : q i ∈ S := mem_Ico.mpr (stays (p := q) (fun j hj => (out j hj).2) ai ib)
  have h1 := pair i ai ib
  have h2 := ef i is'
  have h3 := ye (q i) qi
  have h4 := eq i is'
  omega

end Impl

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R2.H2 := by
  intro h1 h2 a b t x y u hab hx hy hu huspan hwide hspanxy tot strict l r g al lr rb xl xr hg hgs hsol
  by_cases hle2 : y (b - 1) ≤ y a + 2
  · exact strict_three_span1 hab hx hy hu hle2 (by omega) tot strict
  have hge3 : y a + 3 ≤ y (b - 1) := by omega
  rcases eq_or_lt_of_le hspanxy with heq | hlt
  · exact h1 a b t x y u hab hx hy hu huspan hge3 heq tot strict l r g al lr rb xl xr hg hgs hsol
  · exact h2 a b t x y u hab hx hy hu huspan hge3 hlt tot strict l r g al lr rb xl xr hg hgs hsol

end OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R2_H2_R1
