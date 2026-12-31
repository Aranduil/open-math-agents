import OMAReductions.R_oeis_a301743_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Decimal growth and a single liminf-zero reverse de Bruijn condition for A301743

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The queue law, valid cuts, avoidance counting, and insertion proof are
adapted from @bjquinn, PR 385781 (following @brennanmceachran, desk notes
1774423 and 1774673, notes 1774610 and 1774614, and parent reduction by
@qxy2003). The single-width reverse de Bruijn transfer lemmas are adapted
from @Magicalliuning, PR 400172 (`oeis-a301743.R1.H2.R2.H2.R1`).
The weakening to `WeakReverseShift` (`H2` below) comes from
`ReverseShift.lean` in
https://github.com/Magicalliuning/math-research-supplements/commit/692c88682055898be5fc6d2052f2cf505e915111
(where `ModDensity.full_growth_to_window_h1` is also published, eliminating
`Window.H1` of PR 400065).

This reduces `oeis-a301743.R1.H2` to two open hypotheses:
* `H1`: full power-scale decimal growth of the set of terms (identical to
  `R1.H2.R2.H1`, already reduced in PR 400491).
* `H2`: at arbitrarily large decimal widths `n`, some finite post-seed
  sample `M` makes the reverse de Bruijn transition failure ratio
  `|B(n, M)| / |A(n, M)|` arbitrarily small. Unlike PR 400172, no right
  deficit `R` and no uniform comparison constant `c` are required.

The permutation conjecture remains open.
-/

namespace OMA.R_oeis_a301743_R1_H2_R4
open OMA.S_oeis_a301743
open scoped Classical

private theorem after_zeros (l : List ℕ) :
    (∀ d ∈ l, d = 0) ∨ ∃ z d u, l = z ++ d :: u ∧ (∀ t ∈ z, t = 0) ∧ d ≠ 0 := by
  induction l with
  | nil => left; simp
  | cons h t ih =>
    by_cases hh : h = 0
    · rcases ih with ht | ⟨z, d, u, he, hz, hd⟩
      · left; simp [hh]; exact ht
      · right; exact ⟨h :: z, d, u, by simp [he], by simp [hh]; exact hz, hd⟩
    · exact Or.inr ⟨[], h, t, rfl, by simp, hh⟩

private theorem expose {a : ℕ → ℕ}
    (shift : ∀ i d z e u, (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
      (∀ t ∈ z, t = 0) → e ≠ 0 → ∃ j ≥ 12, e :: u <+: (Nat.digits 10 (a j)).reverse)
    {e : ℕ} (he : e ≠ 0) (u v : List ℕ) (hv : v ≠ [])
    {i : ℕ} (hi : v ++ e :: u <+: (Nat.digits 10 (a i)).reverse) :
    ∃ j ≥ 12, e :: u <+: (Nat.digits 10 (a j)).reverse := by
  generalize hsize : v.length = n
  induction n using Nat.strong_induction_on generalizing v i with
  | h n ih =>
    cases v with
    | nil => contradiction
    | cons d w =>
      obtain ⟨t, ht⟩ := hi
      rcases after_zeros w with hz | ⟨z, b, l, hw, hz, hb⟩
      · obtain ⟨j, hj, hs⟩ := shift i d w e (u ++ t) (by simpa using ht.symm) hz he
        exact ⟨j, hj, List.IsPrefix.trans ⟨t, rfl⟩ hs⟩
      · subst w
        obtain ⟨j, hj, hs⟩ := shift i d z b (l ++ (e :: u ++ t)) (by simpa using ht.symm) hz hb
        exact ih (b :: l).length (by simp at hsize ⊢; omega) (b :: l) (by simp)
          (i := j) (List.IsPrefix.trans ⟨t, by simp⟩ hs) rfl

private theorem count_avoiding (p : ℕ) (k : ℕ) :
    let digits := fun x : ℕ => (Nat.digits 10 x).reverse
    let b := 10 ^ (Nat.digits 10 p).length
    ∃ S : Finset ℕ, S.card ≤ (b - 1)^k ∧
      ∀ x < b^k, (∀ u v, digits x ≠ u ++ digits p ++ v) → x ∈ S := by
  intro digits b
  have hb : 0 < b := Nat.pow_pos (by decide : 0 < 10)
  have hp : p < b := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  induction k with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro x hx _
    simp at hx
    simp [show x = 0 by omega]
  | succ k ih =>
    obtain ⟨T, hT, ht⟩ := ih
    let R := (Finset.range b).erase p
    have hr : R.card = b - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp), Finset.card_range]
    refine ⟨(T ×ˢ R).image (fun z => z.2 + b * z.1), ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, hr, pow_succ]
      exact Nat.mul_le_mul_right _ hT
    intro x hx havoid
    have hq : x / b < b^k := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [pow_succ] at hx; exact hx)
    have hsplit : ∃ w, digits x = digits (x / b) ++ w := by
      by_cases h : x / b = 0
      · exact ⟨digits x, by simp [digits, h]⟩
      have hlen : (Nat.digits 10 (x % b)).length ≤ (Nat.digits 10 p).length :=
        (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt x hb)
      let j := (Nat.digits 10 p).length - (Nat.digits 10 (x % b)).length
      have he := Nat.digits_append_zeroes_append_digits (b := 10) (k := j) (n := x % b) (by decide)
        (Nat.pos_of_ne_zero h)
      rw [Nat.add_sub_of_le hlen, show 10 ^ (Nat.digits 10 p).length = b from rfl,
        Nat.mod_add_div] at he
      unfold digits
      rw [← he, List.reverse_append]
      exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hsplit
    have ht' : x / b ∈ T := ht _ hq (by
      intro u v he
      exact havoid u (v ++ w) (by rw [hw, he, List.append_assoc (u ++ digits p)]))
    have hr' : x % b ∈ R := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt x hb)⟩
      intro eq
      have he := Nat.digits_append_digits (b := 10) (m := x / b) (n := p) (by decide)
      have hnum : p + b * (x / b) = x := by rw [← eq, Nat.mod_add_div]
      change _ = Nat.digits 10 (p + b * (x / b)) at he
      rw [hnum] at he
      exact havoid (digits (x / b)) []
        (by simp only [digits, ← he, List.reverse_append, List.append_nil])
    exact Finset.mem_image.mpr ⟨(x / b, x % b), Finset.mem_product.mpr ⟨ht', hr'⟩, Nat.mod_add_div x b⟩

private theorem transfer {b n k : ℕ} (hb : 1 < b) (hk : k < n)
    {S B : Finset ℕ}
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n * d) / b ∈ S)
    (p d : ℕ) (hd : d < b) :
    (S.filter (fun x => x / b^(n - k) = p)).card ≤ B.card +
      b * (S.filter (fun x => x / b^(n - (k + 1)) = p + b^k * d)).card := by
  let C := S.filter (fun x => x / b^(n - (k + 1)) = p + b^k * d)
  let T := (Finset.range b ×ˢ C).image (fun z => z.1 + b * z.2 - b^n * d)
  have sub : S.filter (fun x => x / b^(n - k) = p) ⊆ B ∪ T := by
    intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    by_cases hex : x ∈ B
    · exact Finset.mem_union_left _ hex
    have hx' : (x + b^n * d) / b ∈ C := by
      refine Finset.mem_filter.mpr ⟨move x hx hex d hd, ?_⟩
      have hn : b * b^(n - (k + 1)) = b^(n - k) := by
        rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
      have he : b^n * d = b^(n - k) * (b^k * d) := by
        rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le]
      rw [Nat.div_div_eq_div_mul, hn, he, Nat.add_mul_div_left _ _ (by positivity), hp]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((x + b^n * d) % b, (x + b^n * d) / b), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hx'⟩,
        (show (x + b^n * d) % b + b * ((x + b^n * d) / b) - b^n * d = x by
          rw [Nat.mod_add_div, Nat.add_sub_cancel])⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

private theorem cylinder_bound {b n : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b^n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n * d) / b ∈ S)
    {k p : ℕ} (hk : k ≤ n) (hp : p < b^k) :
    (b - 1) * S.card + B.card ≤
      b^k * ((b - 1) * (S.filter (fun x => x / b^(n - k) = p)).card + B.card) := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero] at hp
    have eq : S.filter (fun x => x / b^(n - 0) = p) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      rw [Nat.sub_zero, Nat.div_eq_of_lt (width x hx)]
      omega
    rw [eq, pow_zero, one_mul]
  | succ k ih =>
    have d : p / b^k < b := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [← pow_succ']; exact hp)
    have step := transfer hb hk (S := S) (B := B) move (p % b^k) _ d
    rw [Nat.mod_add_div] at step
    refine (ih (by omega) (Nat.mod_lt p (by positivity))).trans ?_
    rw [pow_succ, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h : (b - 1) * B.card + B.card = b * B.card := by
      rw [← Nat.succ_mul, show (b - 1).succ = b by omega]
    have z := Nat.mul_le_mul_left (b - 1) step
    rw [Nat.mul_add, Nat.mul_left_comm (b - 1) b] at z
    rw [Nat.mul_add b]
    omega

private theorem covers {b n k : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b^n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n * d) / b ∈ S)
    (hk : k ≤ n) (small : b^k * B.card < (b - 1) * S.card + B.card)
    {p : ℕ} (hp : p < b^k) : ∃ x ∈ S, x / b^(n - k) = p := by
  have h := cylinder_bound hb S B width move hk hp
  by_contra no
  have he : S.filter (fun x => x / b^(n - k) = p) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨hx, hq⟩ => no ⟨x, hx, hq⟩
  rw [he, Finset.card_empty, Nat.mul_zero, Nat.zero_add] at h
  exact small.not_ge h

/-- Growth of the set of terms. At each block size, some power-scale
cutoff beats a dictionary missing one block at every position. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ, (∀ i, a i < b^k → a i ∈ S) →
      (b - 1)^k < S.card

/-- Single `liminf = 0` reverse de Bruijn deficit condition. At arbitrarily
large decimal widths `n`, some finite post-seed sample `M` makes the fraction
of prefixes in `A(n, M)` failing a reverse de Bruijn transition arbitrarily
small. No right-deficit count `R` or uniform constant `c` is required. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let B := fun n N : ℕ => (A n N).filter (fun x => ∃ d < 10, (x + 10^n * d) / 10 ∉ A n N)
    ∀ L K : ℕ, ∃ n ≥ K, ∃ M : ℕ, L * (B n M).card < (A n M).card

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a301743_R1.H2 := by
  let digits (x : ℕ) := (Nat.digits 10 x).reverse
  let sums (a : ℕ → ℕ) (i : ℕ) := a i + a (i + 1)
  have step (a : ℕ → ℕ) (n : ℕ) : digitStr a (n + 1) = digitStr a n ++ digits (a n) := by
    simp [digitStr, digits, List.range_succ]
  have pref (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : digitStr a n <+: digitStr a m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih => exact ih.trans ⟨_, (step a (n + k)).symm⟩
  have agree {a f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = f i) : digitStr a n = digitStr f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, step f, ih (fun i hi => h i (by omega)), h n (by omega)]
  let fib (t r k : ℕ) :=
    (Nat.rec (motive := fun _ => ℕ × ℕ) (t, r) (fun _ z => (z.2, z.1 + z.2)) k).1
  have fib_pos {t r : ℕ} (ht : 0 < t) (hr : 0 < r) (k : ℕ) : 0 < fib t r k := by
    induction k using Nat.twoStepInduction with
    | zero => exact ht
    | one => exact hr
    | more k ih _ => change 0 < fib t r k + _; omega

  have extend (a : ℕ → ℕ) (n r : ℕ) (pos : ∀ i ≤ n, 0 < a i)
      (inj : ∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j)
      (fresh : ∀ i ≤ n, a i < r)
      (sync : digitStr (sums a) n = digitStr a (n + 1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i ≤ n, f i = a i) ∧ f (n + 1) = r := by
    let u := fib (a n) r
    let f (i : ℕ) := if i < n then a i else u (i - n)
    have after (k : ℕ) : f (n + k) = u k := by simp [f]
    have before (i : ℕ) (hi : i ≤ n) : f i = a i := by
      rcases lt_or_eq_of_le hi with h | rfl
      · simp [f, h]
      · simp [f, u, fib]
    have h0 := pos n le_rfl
    have hr : 0 < r := lt_trans h0 (fresh n le_rfl)
    have up : StrictMono u := strictMono_nat_of_lt_succ (by
      intro k
      cases k with
      | zero => exact fresh n le_rfl
      | succ k => change u (k + 1) < u k + u (k + 1); have := fib_pos h0 hr k; dsimp [u] at *; omega)
    have beyond {i j : ℕ} (hi : i ≤ n) (hj : n < j) : f i < f j := by
      rw [before i hi, show j = n + (j - n) by omega, after]
      exact (fresh i hi).trans_le (up.monotone (show 1 ≤ j - n by omega))
    have fi : Function.Injective f := by
      intro i j e
      by_cases hi : i ≤ n <;> by_cases hj : j ≤ n
      · exact inj i hi j hj ((before i hi).symm.trans (e.trans (before j hj)))
      · exact False.elim ((beyond hi (by omega)).ne e)
      · exact False.elim ((beyond hj (by omega)).ne e.symm)
      · have ee : u (i - n) = u (j - n) := by
          simpa [f, show ¬ i < n by omega, show ¬ j < n by omega] using e
        have := up.injective ee
        omega
    have fp (i : ℕ) : 0 < f i := by
      by_cases h : i ≤ n
      · rw [before i h]; exact pos i h
      · simp only [f, if_neg (show ¬ i < n by omega)]; exact fib_pos h0 hr _
    have align (k : ℕ) : digitStr (sums f) (n + k) = digitStr f (n + k + 2) := by
      induction k with
      | zero =>
        rw [Nat.add_zero, step f (n + 1), after]
        have left := agree (a := sums f) (f := sums a) (n := n) (fun i h => by
          simp [sums, before i (by omega), before (i + 1) (by omega)])
        rw [left, sync, agree (a := f) (f := a) (n := n + 1) (fun i h => before i (by omega))]
        rfl
      | succ k ih =>
        change digitStr (sums f) ((n + k) + 1) = digitStr f ((n + k + 2) + 1)
        rw [step (sums f) (n + k), step f (n + k + 2), ih]
        congr 2
        change f (n + k) + f (n + (k + 1)) = f (n + (k + 2))
        rw [after, after, after]
    refine ⟨f, ⟨fp, fi, ?_⟩, before, after 1⟩
    intro N M
    have h := pref (sums f) (show M ≤ n + (N + M) by omega)
    rw [align] at h
    exact List.prefix_or_prefix_of_prefix (pref f (show N ≤ n + (N + M) + 2 by omega)) h

  let compat (A B : List ℕ) : Prop := A <+: B ∨ B <+: A
  have digits_start {v : ℕ} (hv : 0 < v) : ∃ h t, digits v = h :: t ∧ h ≠ 0 := by
    have hne : (Nat.digits 10 v) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne'
    have h := Nat.getLast_digit_ne_zero 10 hv.ne'
    rw [List.getLast_eq_head_reverse hne] at h
    change (digits v).head _ ≠ 0 at h
    have nz : digits v ≠ [] := fun eq => hne (List.reverse_eq_nil_iff.mp eq)
    exact ⟨(digits v).head nz, (digits v).tail, (List.cons_head_tail nz).symm, h⟩
  have cancel {A B P : List ℕ} : compat (P ++ A) (P ++ B) ↔ compat A B := by
    simp [compat]
  have mismatch {d e : ℕ} {x y : List ℕ} (hc : compat (d :: x) (e :: y)) : d = e := by
    rcases hc with ⟨t, h⟩ | ⟨t, h⟩ <;> simp_all
  have valid_cuts (f : ℕ → ℕ) (hf : Valid f) (n m : ℕ) :
      compat (digitStr f n) (digitStr (sums f) m) ∧
      (∀ t, digitStr (sums f) m ≠ digitStr f n ++ 0 :: t) ∧
      (∀ t, digitStr f n ≠ digitStr (sums f) m ++ 0 :: t) := by
    refine ⟨hf.2.2 n m, ?_, ?_⟩
    · intro t ht
      obtain ⟨h, r, hr, hn⟩ := digits_start (hf.1 n)
      have hc : compat (digitStr f (n + 1)) (digitStr (sums f) m) := hf.2.2 _ _
      rw [step, ht, hr] at hc
      exact hn (mismatch (cancel.mp hc))
    · intro t ht
      have hpos : 0 < sums f m := by dsimp [sums]; have := hf.1 m; omega
      obtain ⟨h, r, hr, hn⟩ := digits_start hpos
      have hc : compat (digitStr f n) (digitStr (sums f) (m + 1)) := hf.2.2 _ _
      rw [step, ht, hr] at hc
      exact hn (mismatch (cancel.mp hc)).symm

  let put (a : ℕ → ℕ) (n m i : ℕ) := if i = n then m else a i
  have insert_at (a : ℕ → ℕ) (ha : Valid a) (n m r : ℕ)
      (hm : 0 < m) (miss : ∀ i < n, a i ≠ m)
      (large : ∀ i < n, a i < r) (hmr : m < r)
      (sync : digitStr (sums (put a n m)) n = digitStr (put a n m) (n + 1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = m := by
    let b := put a n m
    have pre (i : ℕ) (h : i < n) : b i = a i := by simp [b, put, h.ne]
    have atn : b n = m := by simp [b, put]
    have pos (i : ℕ) (h : i ≤ n) : 0 < b i := by
      rcases lt_or_eq_of_le h with h | rfl
      · rw [pre i h]; exact ha.1 i
      · rwa [atn]
    have fresh (i : ℕ) (h : i ≤ n) : b i < r := by
      rcases lt_or_eq_of_le h with h | rfl
      · rw [pre i h]; exact large i h
      · rwa [atn]
    have inj (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) (e : b i = b j) : i = j := by
      rcases lt_or_eq_of_le hi with hi | rfl <;> rcases lt_or_eq_of_le hj with hj | rfl
      · exact ha.2.1 ((pre i hi).symm.trans (e.trans (pre j hj)))
      · exact False.elim (miss i hi ((pre i hi).symm.trans (e.trans atn)))
      · exact False.elim (miss j hj ((pre j hj).symm.trans (e.symm.trans atn)))
      · rfl
    obtain ⟨f, hf, hpre, _⟩ := extend b n r pos inj fresh sync
    exact ⟨f, hf, fun i hi => (hpre i hi.le).trans (pre i hi), (hpre n le_rfl).trans atn⟩

  let safe (a : ℕ → ℕ) (n r : ℕ) : Prop :=
    digitStr (sums a) n = digitStr a (n + 1) ++ digits r ∧
    (∀ i ≤ n, a i < r) ∧
    ((∀ i ≤ n, (digits (a i)).length < (digits r).length) ∨
      (digits (a n)).length = (digits r).length)

  let cut (r x : ℕ) : Prop :=
    ∃ u, digits r = digits x ++ u ∧ ∀ v, u ≠ 0 :: v

  have len_mono {x y : ℕ} (h : x ≤ y) : (digits x).length ≤ (digits y).length := by
    simp only [digits, List.length_reverse]
    rw [Nat.digits_length_le_iff (by decide : 1 < 10)]
    exact lt_of_le_of_lt h ((Nat.digits_length_le_iff (by decide : 1 < 10) y).mp le_rfl)

  have lt_by_len {x y : ℕ} (h : (digits x).length < (digits y).length) : x < y :=
    lt_of_not_ge (fun h' => h.not_ge (len_mono h'))

  have normal {u : List ℕ} (h : ∀ x ∈ u, x < 10) (h0 : ∀ v, u ≠ 0 :: v) :
      ∃ r, digits r = u := by
    refine ⟨Nat.ofDigits 10 u.reverse, ?_⟩
    unfold digits
    rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using h) ?_, List.reverse_reverse]
    intro hn
    rw [List.getLast_eq_head_reverse hn]
    cases u with
    | nil => simp at hn
    | cons x l =>
      have hx : x ≠ 0 := by rintro rfl; exact h0 l rfl
      simpa using hx

  have dig_bound (v : ℕ) : ∀ d ∈ digits v, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [digits] using hd : d ∈ Nat.digits 10 v)

  have transition {a : ℕ → ℕ} {n r x : ℕ} (hs : safe a n r) (hp : 0 < a n)
      (hx : 0 < x) (hc : cut r x) :
      ∃ s, (∀ i ≤ n, a i < s) ∧ x < s ∧
      (((∀ i ≤ n, (digits (a i)).length < (digits s).length) ∧
         (digits x).length < (digits s).length) ∨ (digits x).length = (digits s).length) ∧
      digitStr (sums a) n ++ digits (a n + x) =
        digitStr a (n + 1) ++ digits x ++ digits s := by
    obtain ⟨hs, hi, hl⟩ := hs
    obtain ⟨u, hu, hn⟩ := hc
    have hy := len_mono (Nat.le_add_left x (a n))
    have hz := len_mono (Nat.le_add_right (a n) x)
    cases u with
    | nil =>
      have hr : r = x := Nat.digits_inj_iff.mp (List.reverse_injective
        (by simpa [digits] using hu : (Nat.digits 10 r).reverse = (Nat.digits 10 x).reverse))
      subst x
      refine ⟨a n + r, fun i h => (hi i h).trans_le (Nat.le_add_left _ _), by omega, ?_, by rw [hs]⟩
      rcases hy.eq_or_lt with h | h
      · exact Or.inr h
      · exact Or.inl ⟨fun i h' => lt_of_le_of_lt (len_mono (hi i h').le) h, h⟩
    | cons d v =>
      obtain ⟨s, he⟩ := normal (u := (d :: v) ++ digits (a n + x)) (by
        intro b hb
        rcases List.mem_append.mp hb with h | h
        · apply dig_bound r b; rw [hu]; exact List.mem_append_right _ h
        · exact dig_bound _ b h) (by
          intro w hw
          have hd := (List.cons.inj hw).1
          exact hn v (by rw [hd]))
      have h1 := congrArg List.length hu
      have h2 := congrArg List.length he
      simp only [List.length_append, List.length_cons] at h1 h2
      have hshort (i : ℕ) (h : i ≤ n) : (digits (a i)).length < (digits s).length := by
        rcases hl with l | l
        · have := l i h; omega
        · have := len_mono (hi i h).le; omega
      have hxs : (digits x).length < (digits s).length := by omega
      refine ⟨s, fun i h => lt_by_len (hshort i h), lt_by_len hxs, Or.inl ⟨hshort, hxs⟩, ?_⟩
      rw [hs, hu, he]
      simp only [List.append_assoc]

  have insert_cut {a : ℕ → ℕ} {n r x : ℕ} (hv : Valid a) (hs : safe a n r)
      (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n + 1, f i = a i) ∧ f (n + 1) = x := by
    obtain ⟨s, hlt, hx', _, he⟩ := transition hs (hv.1 n) hx hc
    apply insert_at a hv (n + 1) x s hx (fun i h => miss i (by omega))
      (fun i h => hlt i (by omega)) hx'
    have hp (i : ℕ) (h : i ≤ n) : put a (n + 1) x i = a i := by
      simp [put, show i ≠ n + 1 by omega]
    have hq : put a (n + 1) x (n + 1) = x := by simp [put]
    have l : digitStr (sums (put a (n + 1) x)) n = digitStr (sums a) n :=
      agree (fun i h => by simp [sums, hp i (by omega), hp (i + 1) (by omega)])
    have m : digitStr (put a (n + 1) x) (n + 1) = digitStr a (n + 1) :=
      agree (fun i h => hp i (by omega))
    rw [step (sums _) n, step (put _ _ _) (n + 1), l, m, hq,
      show sums (put a (n + 1) x) n = a n + x by simp only [sums, hp n le_rfl, hq]]
    exact he

  have lex_bound {a : ℕ → ℕ} {n r x : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      a (n + 1) ≤ x := by
    obtain ⟨f, hf, he, hx'⟩ := insert_cut hv hs hx miss hc
    rw [ha (n + 1)]
    exact Nat.sInf_le ⟨f, hf, he, hx'⟩

  have actual_cut {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : cut r (a (n + 1)) := by
    have hle : a (n + 1) ≤ r := lex_bound ha hv hs ((hv.1 n).trans (hs.2.1 n le_rfl))
      (fun i h => (hs.2.1 i h).ne) ⟨[], by simp, by simp⟩
    have hlen := len_mono hle
    obtain ⟨hc, h0, _⟩ := valid_cuts a hv (n + 1 + 1) n
    rw [step a (n + 1), hs.1] at hc h0
    have hpre : digits (a (n + 1)) <+: digits r := by
      rcases cancel.mp hc with h | ⟨u, hu⟩
      · exact h
      · have ht := congrArg List.length hu
        rw [List.length_append] at ht
        have nil : u = [] := List.length_eq_zero_iff.mp (by omega)
        rw [nil, List.append_nil] at hu
        rw [hu]
    obtain ⟨u, hu⟩ := hpre
    refine ⟨u, hu.symm, fun v he => h0 v ?_⟩
    rw [← hu, he, List.append_assoc]

  have advance {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : ∃ s, safe a (n + 1) s := by
    obtain ⟨s, hlt, hx, hl, he⟩ := transition hs (hv.1 n) (hv.1 _) (actual_cut ha hv hs)
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [step (sums a) n, step a (n + 1)]
      exact he
    · intro i hi
      rcases lt_or_eq_of_le hi with h | rfl
      · exact hlt i (by omega)
      · exact hx
    · rcases hl with ⟨hl, hl'⟩ | h
      · left
        intro i hi
        rcases lt_or_eq_of_le hi with h | rfl
        · exact hl i (by omega)
        · exact hl'
      · exact Or.inr h

  let seed (i : ℕ) := [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0

  have seed_extend : ∃ f, Valid f ∧ ∀ i ≤ 11, f i = seed i := by
    have pos : ∀ i : Fin 12, 0 < seed i := by decide
    have inj : ∀ i j : Fin 12, seed i = seed j → i = j := by decide
    have gt : ∀ i : Fin 12, seed i < 9100 := by decide
    have sync : digitStr (sums seed) 11 = digitStr seed 12 ++ digits 9100 := by decide
    obtain ⟨f, hf, hpre, _⟩ := extend seed 11 9100 (fun i hi => pos ⟨i, by omega⟩)
      (fun i hi j hj e => congrArg Fin.val (inj ⟨i, by omega⟩ ⟨j, by omega⟩ e))
      (fun i hi => gt ⟨i, by omega⟩) sync
    exact ⟨f, hf, hpre⟩

  let fits (U V : List ℕ) : Bool :=
    (U.isPrefixOf V && (V.drop U.length).head? != some 0) ||
    (V.isPrefixOf U && (U.drop V.length).head? != some 0)

  have fits_ok (a : ℕ → ℕ) (hv : Valid a) (n m : ℕ) :
      fits (digitStr a n) (digitStr (sums a) m) = true := by
    obtain ⟨hc, h0, h1⟩ := valid_cuts a hv n m
    unfold fits
    rw [Bool.or_eq_true]
    rcases hc with ⟨t, ht⟩ | ⟨t, ht⟩
    · left
      rw [← ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h0 u ht.symm
        simp [hd]
    · right
      rw [← ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h1 u ht.symm
        simp [hd]

  let allowed (n x : ℕ) : Bool :=
    fits (digitStr (put seed n x) (n + 1)) (digitStr (sums (put seed n x)) n)

  have rejected : ∀ n : Fin 12, ∀ x : Fin (seed n), 0 < (x : ℕ) →
      allowed n x = true → ∃ i : Fin n, seed i = x := by decide +kernel

  have initial {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) :
      ∀ i ≤ 11, a i = seed i := by
    obtain ⟨f, hf, hpre⟩ := seed_extend
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have high : a n ≤ seed n := by
        rw [ha n]
        exact Nat.sInf_le ⟨f, hf, fun i h => (hpre i (by omega)).trans (ih i h (by omega)).symm, hpre n hn⟩
      by_contra hne
      have low := high.lt_of_ne hne
      have he (i : ℕ) (h : i ≤ n) : put seed n (a n) i = a i := by
        rcases lt_or_eq_of_le h with h' | rfl
        · simp [put, h'.ne, ih i h' (by omega)]
        · simp [put]
      have he' : allowed n (a n) = true := by
        unfold allowed
        have hp : digitStr (put seed n (a n)) (n + 1) = digitStr a (n + 1) :=
          agree (fun i h => he i (by omega))
        have hq : digitStr (sums (put seed n (a n))) n = digitStr (sums a) n := agree
          (fun i h => by simp only [sums, he i (by omega), he (i + 1) (by omega)])
        rw [hp, hq]
        exact fits_ok a hv _ _
      obtain ⟨i, hi⟩ := rejected ⟨n, by omega⟩ ⟨a n, low⟩ (hv.1 n) he'
      have ilt : i.val < n := i.isLt
      have eq := hv.2.1 ((ih i.val ilt (by omega)).trans hi)
      omega

  have first_safe {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) : safe a 11 9100 := by
    have h := initial ha hv
    have sh : digitStr (sums a) 11 = digitStr (sums seed) 11 :=
      agree (fun i hi => by simp only [sums, h i (by omega), h (i + 1) (by omega)])
    have th : digitStr a 12 = digitStr seed 12 := agree (fun i hi => h i (by omega))
    have hh : ∀ i : Fin 12, (digits (seed i)).length < (digits 9100).length := by decide
    have ht (i : ℕ) (hi : i ≤ 11) : (digits (a i)).length < (digits 9100).length := by
      rw [h i hi]; exact hh ⟨i, by omega⟩
    refine ⟨?_, fun i hi => lt_by_len (ht i hi), Or.inl ht⟩
    rw [sh, th]
    decide

  have safe_forever {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) (n : ℕ)
      (hn : 11 ≤ n) : ∃ r, safe a n r := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨9100, first_safe ha hv⟩
    | succ n hn ih =>
      obtain ⟨r, hr⟩ := ih
      exact advance ha hv hr

  have queue_rule {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (n : ℕ) (h : 11 ≤ n) :
      ∃ r, safe a n r ∧ cut r (a (n + 1)) ∧
      ∀ x, 0 < x → cut r x → (∀ i ≤ n, a i ≠ x) →
        a (n + 1) ≤ x ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n + 1, f i = a i) ∧ f (n + 1) = x := by
    obtain ⟨r, hr⟩ := safe_forever ha hv n h
    exact ⟨r, hr, actual_cut ha hv hr, fun x hx hc hm =>
      ⟨lex_bound ha hv hr hx hm hc, insert_cut hv hr hx hm hc⟩⟩

  have ancestors {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      {n m d : ℕ} {u : List ℕ} (h : 12 ≤ n) (hm : 0 < m) (hd : d ≠ 0)
      (he : digits (a n) = digits m ++ d :: u) : ∃ i < n, a i = m := by
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r, hs, ⟨w, hw, _⟩, hl⟩ := queue_rule ha hv n (by omega)
      have hc : cut r m := by
        refine ⟨d :: (u ++ w), ?_, by simp [hd]⟩
        rw [hw, he, List.append_assoc, List.cons_append]
      by_contra hno
      have hb := (hl m hm hc (fun i hi h' => hno ⟨i, by omega, h'⟩)).1
      have ht := len_mono hb
      rw [he, List.length_append, List.length_cons] at ht
      omega

  intro growth hw a ha hv m N hm _ miss
  have first := initial ha hv
  have law (n : ℕ) (h : 11 ≤ n) : ∃ r,
      digitStr (sums a) n = digitStr a (n + 1) ++ digits r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ cut r (a (n + 1))) ∧
      ∀ x, 0 < x → cut r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x := by
    obtain ⟨r, hs, hc, hl⟩ := queue_rule ha hv n h
    exact ⟨r, hs.1, hs.2.1, ⟨hv.1 _, fun i hi he => by have := hv.2.1 he; omega, hc⟩,
      fun x hx c f => (hl x hx c f).1⟩
  have shift : ∀ i d z e u, digits (a i) = d :: (z ++ e :: u) →
      (∀ t ∈ z, t = 0) → e ≠ 0 → ∃ j ≥ 12, e :: u <+: digits (a j) := by
    intro i d z e u he _ hn
    let P := fun (M x : ℕ) => ∃ j, 12 ≤ j ∧ j < M ∧ digits x <+: digits (a j)
    let A := fun n M : ℕ => (Finset.range (10^n)).filter (P M)
    let B := fun n M : ℕ => (A n M).filter (fun x => ∃ v < 10, (x + 10^n * v) / 10 ∉ A n M)
    have dig_mem (v : ℕ) (hv' : v ∈ e :: u) : v < 10 := by
      have hv'' : v ∈ digits (a i) := by
        rw [he]; exact List.mem_cons_of_mem _ (List.mem_append_right z hv')
      exact dig_bound (a i) v hv''
    let q := Nat.ofDigits 10 (e :: u).reverse
    have hq_dig : digits q = e :: u := by
      dsimp [digits, q]
      rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv' => dig_mem v (List.mem_reverse.mp hv')) ?_,
        List.reverse_reverse]
      intro hnil
      rw [List.getLast_eq_head_reverse hnil]
      simpa using hn
    have hq_pos : 0 < q := by
      by_contra! h
      have h0 : q = 0 := by omega
      simp [digits, h0] at hq_dig
    let k := (Nat.digits 10 q).length
    have hqk : q < 10^k := (Nat.digits_length_le_iff (by decide : 1 < 10) q).mp le_rfl
    obtain ⟨n, hnk, M, hM⟩ := hw a first law (10^k) k
    change 10^k * (B n M).card < (A n M).card at hM
    have small : 10^k * (B n M).card < (10 - 1) * (A n M).card + (B n M).card := by omega
    have move : ∀ x ∈ A n M, x ∉ B n M → ∀ v < 10, (x + 10^n * v) / 10 ∈ A n M := by
      intro x hx hgood v hv'
      by_contra h
      exact hgood (Finset.mem_filter.mpr ⟨hx, v, hv', h⟩)
    obtain ⟨x, hx, hdiv⟩ := covers (by decide : 1 < 10) (A n M) (B n M)
      (fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1) move hnk small hqk
    obtain ⟨j, hj, _, hpre⟩ := (Finset.mem_filter.mp hx).2
    have hl : (Nat.digits 10 (x % 10^(n - k))).length ≤ n - k :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
    have ht := Nat.digits_append_zeroes_append_digits (b := 10)
      (k := n - k - (Nat.digits 10 (x % 10^(n - k))).length) (n := x % 10^(n - k)) (by decide) hq_pos
    rw [Nat.add_sub_of_le hl, ← hdiv, Nat.mod_add_div, hdiv] at ht
    refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
    rw [← hq_dig]
    dsimp only [digits]
    rw [← ht, List.reverse_append]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := normal (u := 1 :: (digits m ++ [1])) (by
    intro d hd
    simp at hd
    rcases hd with rfl | hd | rfl
    · decide
    · exact dig_bound _ d hd
    · decide) (by simp)
  have hlen : 0 < (Nat.digits 10 p).length := by
    have ht := congrArg List.length hp
    simp only [digits, List.length_reverse, List.length_cons] at ht
    omega
  let b := 10 ^ (Nat.digits 10 p).length
  have hb : 1 < b := Nat.one_lt_pow hlen.ne' (by decide : 1 < 10)
  obtain ⟨k, hk⟩ := growth a first law b hb
  obtain ⟨S, hS, hs⟩ := count_avoiding p k
  have hit : ∃ i u v, digits (a i) = u ++ digits p ++ v := by
    by_contra h
    exact (hk S (fun i hi => hs _ hi (fun u v he => h ⟨i, u, v, he⟩))).not_ge hS
  obtain ⟨i, u, v, hi⟩ := hit
  obtain ⟨e, w, hw_eq, he⟩ := digits_start hm
  have hpre : (u ++ [1]) ++ e :: (w ++ [1]) <+: digits (a i) :=
    ⟨v, by rw [hi, hp, hw_eq]; simp⟩
  obtain ⟨j, hj, t, ht⟩ := expose (a := a) shift he (w ++ [1]) (u ++ [1]) (by simp) hpre
  change (e :: (w ++ [1])) ++ t = digits (a j) at ht
  have hword : digits (a j) = digits m ++ 1 :: t := by rw [← ht, hw_eq]; simp
  obtain ⟨q, _, hq⟩ := ancestors ha hv hj hm (by decide : (1 : ℕ) ≠ 0) hword
  exact ⟨q, le_of_not_gt (fun h => miss q h hq), a, hv, fun _ _ => rfl, hq⟩

end OMA.R_oeis_a301743_R1_H2_R4
