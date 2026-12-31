import OMAStatements.S_arxiv_2611_24563
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_arxiv_2611_24563_R4

open OMA.S_arxiv_2611_24563

/-- The curvature ratio decreases towards the balanced row. -/
def H1 : Prop :=
  ∀ k j n : ℕ, 2 * (j+1) ≤ k →
    let x := newtonCoefficient k j
    let y := newtonCoefficient k (j+1)
    0 < x n → 0 < x (n+1) → 0 < x (n+2) →
    0 < y n → 0 < y (n+1) → 0 < y (n+2) →
    y (n+1)^2 * (x n * x (n+2)) ≤ x (n+1)^2 * (y n * y (n+2))

/-- At even degree the last drop is at most the curvature ratio of t. -/
def H2 : Prop :=
  ∀ j n : ℕ, 14 ≤ 2 * (j+1) →
    let x := newtonCoefficient (2 * (j+1)) j
    let y := newtonCoefficient (2 * (j+1)) (j+1)
    let t := (n : ℤ) + 1
    0 < x n → 0 < x (n+1) → 0 < x (n+2) →
    0 < y n → 0 < y (n+1) → 0 < y (n+2) →
    (t^2 - 1) * x (n+1)^2 * (y n * y (n+2)) ≤
      t^2 * y (n+1)^2 * (x n * x (n+2))

/-- Only strict positivity for nonzero Schur indices inside the interval. -/
def H3 : Prop :=
  ∀ k j n : ℕ, 14 ≤ k → 0 < j → 2 * j ≤ k → k ≤ n + 1 → n ≤ 2*k →
    0 < newtonCoefficient k j n

open Finset Polynomial

noncomputable section

private def elem {α R : Type} [CommRing R] (f : α → R) (s : Finset α) (k : ℕ) :=
  ∑ I ∈ s.powersetCard k, ∏ i ∈ I, f i

private lemma elem_zero {α R : Type} [CommRing R] (f : α → R) (s : Finset α) :
    elem f s 0 = 1 := by simp [elem]

private lemma elem_map {α β R : Type} [CommRing R] (f : β → R) (e : α ↪ β)
    (s : Finset α) (k : ℕ) :
    elem f (s.map e) k = elem (fun i => f (e i)) s k := by
  unfold elem
  rw [powersetCard_map, sum_map]
  exact sum_congr rfl fun I _ => prod_map I e f

private lemma elem_insert {α R : Type} [DecidableEq α] [CommRing R] (f : α → R)
    {s : Finset α} {a : α} (ha : a ∉ s) (k : ℕ) :
    elem f (insert a s) (k+1) = elem f s (k+1) + f a * elem f s k := by
  have hn : ∀ I ∈ s.powersetCard k, a ∉ I :=
    fun I h m => ha ((mem_powersetCard.mp h).1 m)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro I hi h
    obtain ⟨J, _, rfl⟩ := mem_image.mp h
    exact ha ((mem_powersetCard.mp hi).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert a) (↑(s.powersetCard k) : Set (Finset α)) := by
    intro I hi J hj h
    simpa [hn I hi, hn J hj] using congrArg (fun T : Finset α => T.erase a) h
  unfold elem
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image inj, Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun I hi => prod_insert (hn I hi))

private abbrev P := Polynomial ℤ

private def line (d : ℕ) (i : Fin (d+1)) : P :=
  C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X

-- Directional differentiation at (1,X).
private def lower (k : ℕ) (p : P) : P := C (k : ℤ) * p + (1-X) * derivative p

private lemma lower_step (k d : ℕ) (a b : P) (i : Fin (d+1)) :
    lower (k+1) (a + line d i * b) =
      lower (k+1) a + C (d : ℤ) * b + line d i * lower k b := by
  have h : C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) = (C (d : ℤ) : P) := by
    rw [← map_add, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
  unfold lower line
  rw [map_add (derivative (R := ℤ)), derivative_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, derivative_C, derivative_mul,
    derivative_X, zero_mul, mul_one, zero_add]
  rw [← h]
  ring

private lemma lower_elem (d : ℕ) (s : Finset (Fin (d+1))) (k : ℕ) :
    lower (k+1) (elem (line d) s (k+1)) =
      C ((d : ℤ) * (s.card - (k : ℤ))) * elem (line d) s k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have hz (t : ℕ) : (∅ : Finset (Fin (d+1))).powersetCard (t+1) = ∅ :=
      powersetCard_eq_empty.mpr (by simp)
    cases k <;> simp [lower, elem, hz]
  | @insert i s hi ih =>
    rw [elem_insert _ hi, lower_step, ih, card_insert_of_notMem hi]
    cases k with
    | zero =>
      simp only [elem_zero, lower, derivative_one, Nat.cast_succ, Nat.cast_zero, map_mul,
        map_sub, map_add, map_zero, map_one]
      ring
    | succ k =>
      rw [ih, elem_insert _ hi]
      simp only [Nat.cast_succ, map_mul, map_sub, map_add, map_one]
      ring

private lemma lower_schur (k d : ℕ) :
    lower (k+2) ((1-X) * chernAtOne (k+1) d) =
      C ((d : ℤ) * (d + 1 - (k : ℤ))) * ((1-X) * chernAtOne k d) := by
  have h := lower_elem d univ k
  rw [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  change lower (k+1) (chernAtOne (k+1) d) = _ * chernAtOne k d at h
  rw [mul_left_comm, ← h]
  unfold lower
  rw [derivative_mul, map_sub, derivative_one, derivative_X]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
  ring

private lemma extract (k j d : ℕ) :
    ((1-X) * chernAtOne k d).coeff j = schurCoefficient k j d := by
  cases j <;> simp [sub_mul, coeff_sub, coeff_X_mul, schurCoefficient]

private lemma lower_coeff (r j : ℕ) (p : P) :
    (lower r p).coeff j =
      ((r : ℤ) - j) * p.coeff j + (j + 1 : ℤ) * p.coeff (j+1) := by
  cases j <;> simp [lower, sub_mul, coeff_add, coeff_sub, coeff_X_mul,
    coeff_derivative]
  ring

private lemma schur_rec (k j d : ℕ) :
    ((k : ℤ) + 2 - j) * schurCoefficient (k+1) j d +
      (j + 1 : ℤ) * schurCoefficient (k+1) (j+1) d =
      (d : ℤ) * (d + 1 - (k : ℤ)) * schurCoefficient k j d := by
  have h := congrArg (fun p : P => p.coeff j) (lower_schur k d)
  simpa only [lower_coeff, extract, coeff_C_mul, Nat.cast_add, Nat.cast_ofNat] using h

-- Reversing the factors exchanges the central coefficients in odd degree.
private lemma reflect_prod (d : ℕ) (s : Finset (Fin (d+1))) :
    (∏ i ∈ s, line d i).natDegree ≤ s.card ∧
    reflect s.card (∏ i ∈ s, line d i) = ∏ i ∈ s, line d i.rev := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : (line d i).natDegree ≤ 1 := by unfold line; compute_degree
    have hr : reflect 1 (line d i) = line d i.rev := by
      have h : i.rev.val = d - i.val := by rw [Fin.val_rev]; omega
      simp only [line, reflect_add, reflect_C_mul, reflect_one_X, reflect_C, pow_one, h,
        Nat.sub_sub_self (show i.val ≤ d by omega)]
      ring
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.add_comm s.card 1]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add hd ih.1), by
      rw [reflect_mul _ _ hd ih.1, hr, ih.2]⟩

private lemma odd_zero (m n : ℕ) : newtonCoefficient (2*m+1) (m+1) n = 0 := by
  unfold newtonCoefficient
  refine sum_eq_zero fun d _ => ?_
  have he : elem (line d) univ (2*m+1) =
      elem (fun i : Fin (d+1) => line d i.rev) univ (2*m+1) := by
    simpa using elem_map (line d) Fin.revPerm.toEmbedding univ (2*m+1)
  have hc : (chernAtOne (2*m+1) d).coeff (m+1) = (chernAtOne (2*m+1) d).coeff m := by
    change (elem (line d) univ (2*m+1)).coeff _ = (elem (line d) univ (2*m+1)).coeff _
    conv_lhs => rw [he]
    unfold elem
    rw [finsetSum_coeff, finsetSum_coeff]
    refine sum_congr rfl fun s hs => ?_
    rw [← (reflect_prod d s).2, (mem_powersetCard.mp hs).2, coeff_reflect,
      revAt_le (by omega : m+1 ≤ 2*m+1), show 2*m+1-(m+1) = m by omega]
  simp [schurCoefficient, hc]

private lemma edge (k d : ℕ) :
    schurCoefficient k 0 d = elem (fun i : ℕ => (i : ℤ)) (range (d+1)) k := by
  have hm : (univ : Finset (Fin (d+1))).map Fin.valEmbedding = range (d+1) := by
    ext i
    simp
  rw [← hm, elem_map]
  simp [schurCoefficient, chernAtOne, coeff_zero_eq_eval_zero, eval_finsetSum, eval_prod, elem]

private abbrev Row := ℕ → ℤ
private abbrev B := newtonCoefficient
private def T (f : Row) (n : ℕ) := (fwdDiff 1)^[n] f 0
private def step (c : ℤ) (v : Row) (n : ℕ) :=
  (n + c : ℤ) * v n + n * v (n-1)

private lemma newton (k j : ℕ) : B k j = T (schurCoefficient k j) := by
  funext n
  simp [B, T, newtonCoefficient, fwdDiff_iter_eq_sum_shift, smul_eq_mul]

private lemma T_add (f g : Row) : T (f + g) = T f + T g := by
  funext n
  simp [T]

private lemma T_smul (c : ℤ) (f : Row) : T (c • f) = c • T f := by
  funext n
  simp only [T, fwdDiff_iter_const_smul, Pi.smul_apply]

private lemma T_succ (f : Row) (n : ℕ) : T f (n+1) = T (fwdDiff 1 f) n := by
  rw [T, Function.iterate_succ_apply]
  rfl

private lemma T_mul (c : ℤ) (f : Row) :
    T (fun d => (d + c : ℤ) * f d) = step c (T f) := by
  funext n
  induction n generalizing c f with
  | zero => simp [T, step]
  | succ n ih =>
    have h : fwdDiff 1 (fun d : ℕ => (d + c : ℤ) * f d) =
        (fun d : ℕ => (d + (c+1) : ℤ) * fwdDiff 1 f d) + f := by
      funext d
      simp only [fwdDiff, Pi.add_apply, Nat.cast_add, Nat.cast_one]
      ring
    rw [T_succ, h, T_add, Pi.add_apply, ih, step, step, T_succ, Nat.add_sub_cancel_right]
    cases n with
    | zero => simp [add_comm c]
    | succ n => rw [Nat.add_sub_cancel_right, ← T_succ f n]; push_cast; ring

private lemma recurrence (k j n : ℕ) :
    ((k : ℤ) + 2 - j) * B (k+1) j n + (j + 1 : ℤ) * B (k+1) (j+1) n =
      step 0 (step (1 - (k : ℤ)) (B k j)) n := by
  have h : ((k : ℤ) + 2 - j) • schurCoefficient (k+1) j +
      (j + 1 : ℤ) • schurCoefficient (k+1) (j+1) =
      fun d : ℕ => (d + (0 : ℤ)) *
        ((d + (1 - (k : ℤ))) * schurCoefficient k j d) := by
    funext d
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, ← add_sub_assoc,
      ← mul_assoc] using schur_rec k j d
  have ht := congrArg T h
  rw [T_add, T_smul, T_smul, T_mul, T_mul] at ht
  rw [newton, newton, newton]
  exact congrFun ht n

private lemma edge_rec (k n : ℕ) : B (k+1) 0 (n+1) = step 1 (B k 0) n := by
  have h : fwdDiff 1 (schurCoefficient (k+1) 0) =
      fun d : ℕ => (d + (1 : ℤ)) * schurCoefficient k 0 d := by
    funext d
    simp only [fwdDiff, edge]
    rw [range_add_one, elem_insert _ notMem_range_self]
    push_cast
    ring
  rw [newton, T_succ, h, T_mul, newton]

private lemma origin (k : ℕ) : B (k+1) 0 0 = 0 := by
  rw [newton]
  change schurCoefficient (k+1) 0 0 = 0
  rw [edge, range_add_one, elem_insert _ notMem_range_self]
  have h : (range 0).powersetCard (k+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
  rw [elem, h]
  simp

private lemma initial (n : ℕ) : B 0 0 n = if n = 0 then 1 else 0 := by
  rw [newton, show schurCoefficient 0 0 = fun _ => 1 by
    funext d; rw [edge, elem_zero]]
  cases n with
  | zero => rfl
  | succ n =>
    rw [T_succ, fwdDiff_const]
    simp [T, fwdDiff_iter_eq_sum_shift]

private lemma above (k j n : ℕ) (hj : 2*j ≤ k) (hn : 2*k < n) : B k j n = 0 := by
  induction k generalizing j n with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [initial, if_neg (by omega)]
  | succ k ih =>
    induction j with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [edge_rec, step, ih 0 n (by omega) (by omega), ih 0 (n-1) (by omega) (by omega)]
        ring
    | succ j prev =>
      have h := recurrence k j n
      have z (i : ℕ) (hi : 2*k < i) := ih j i (by omega) hi
      rw [prev (by omega), step, step, step, z n (by omega), z (n-1) (by omega),
        z (n-1-1) (by omega)] at h
      simpa [show (j + 1 : ℤ) ≠ 0 by omega] using h

private lemma below (k j n : ℕ) (hn : n+1 < k) : B k j n = 0 := by
  unfold B newtonCoefficient
  refine sum_eq_zero fun d hd => ?_
  have he : (univ : Finset (Fin (d+1))).powersetCard k = ∅ := by
    apply powersetCard_eq_empty.mpr
    rw [card_univ, Fintype.card_fin]
    have := mem_range.mp hd
    omega
  simp [schurCoefficient, chernAtOne, he]

private lemma below_edge (k n : ℕ) (hn : n < k) : B k 0 n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => exact origin k
    | succ n =>
      rw [edge_rec, step, ih n (by omega), ih (n-1) (by omega)]
      ring

private lemma edge_pos (k n : ℕ) (hl : k ≤ n) (hu : n ≤ 2*k) : 0 < B k 0 n := by
  induction k generalizing n with
  | zero =>
    rw [initial, if_pos (by omega)]
    decide
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
    rw [edge_rec, step]
    by_cases h : n ≤ 2*k
    · apply add_pos_of_pos_of_nonneg (mul_pos (by positivity) (ih n (by omega) h))
      apply mul_nonneg (by positivity)
      by_cases h' : k ≤ n-1
      · exact (ih _ h' (by omega)).le
      rw [below_edge k _ (by omega)]
    rw [above k 0 n (by omega) (by omega), mul_zero, zero_add]
    exact mul_pos (by omega) (ih _ (by omega) (by omega))

-- Finite certificates use the same two recurrences. The kernel checks each
-- row from the preceding rows, without expanding the original powersets.
private def entry (v : List ℤ) (i : ℕ) : ℤ := v[i]?.getD 0

private def matchesRow (k j : ℕ) (v : List ℤ) :=
  ∀ n : ℕ, n ≤ 26 → B k j n = entry v n

private lemma certEdge {k : ℕ} {u v : List ℤ} (hu : matchesRow k 0 u)
    (hv : entry v 0 = 0)
    (h : (List.range 26).all (fun n => decide (entry v (n+1) = step 1 (entry u) n))) :
    matchesRow (k+1) 0 v := by
  intro n hn
  cases n with
  | zero => rw [origin, hv]
  | succ n =>
    have e := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
    rw [edge_rec, e, step, step, hu n (by omega), hu (n-1) (by omega)]

private lemma certNext {k j : ℕ} {u v w : List ℤ}
    (hu : matchesRow k j u) (hv : matchesRow (k+1) j v)
    (h : (List.range 27).all (fun n => decide
      (((k : ℤ) + 2 - j) * entry v n + (j + 1 : ℤ) * entry w n =
        step 0 (step (1 - (k : ℤ)) (entry u)) n))) :
    matchesRow (k+1) (j+1) w := by
  intro n hn
  have e := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  have r := recurrence k j n
  rw [hv n hn, step, step, step, hu n hn, hu (n-1) (by omega), hu (n-1-1) (by omega)] at r
  exact mul_left_cancel₀ (by omega : (j + 1 : ℤ) ≠ 0)
    (add_left_cancel (r.trans e.symm))

private def LC (v : Row) := ∀ n, v n * v (n+2) ≤ v (n+1)^2

private lemma certLC {k j : ℕ} {v : List ℤ} (hk : k ≤ 13) (hj : 2*j ≤ k)
    (hv : matchesRow k j v)
    (h : (List.range 25).all (fun n => decide
      (entry v n * entry v (n+2) ≤ entry v (n+1)^2))) : LC (B k j) := by
  intro n
  by_cases hn : n < 25
  · rw [hv n (by omega), hv (n+2) (by omega), hv (n+1) (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr hn))
  rw [above k j (n+2) hj (by omega), mul_zero]
  exact sq_nonneg _

private def Base (k j : ℕ) :=
  LC (B k j) ∧ ∀ n, k ≤ n+1 → (j = 0 → k ≤ n) → n ≤ 2*k → 0 < B k j n

private lemma certBase {k j : ℕ} {v : List ℤ} (hk : k ≤ 13) (hj : 2*j ≤ k)
    (hv : matchesRow k j v)
    (h : (List.range 25).all (fun n => decide
      (entry v n * entry v (n+2) ≤ entry v (n+1)^2)))
    (hp : (List.range 27).all (fun n => decide
      (k ≤ n+1 → (j = 0 → k ≤ n) → n ≤ 2*k → 0 < entry v n))) : Base k j := by
  refine ⟨certLC hk hj hv h, ?_⟩
  intro n hl he hu
  rw [hv n (by omega)]
  exact of_decide_eq_true (List.all_eq_true.mp hp n (List.mem_range.mpr (by omega))) hl he hu

private lemma row0 : matchesRow 0 0 [1] := by
  intro n _
  rw [initial]
  cases n <;> simp [entry]

private lemma small0 {j : ℕ} (hj : 2*j ≤ 0) : Base 0 j := by
  have h : j ≤ 0 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row0 (by decide +kernel) (by decide +kernel)

private lemma row1_0 : matchesRow 1 0
    [0, 1, 1] :=
  certEdge row0 (by decide) (by decide +kernel)

private lemma small1 {j : ℕ} (hj : 2*j ≤ 1) : Base 1 j := by
  have h : j ≤ 0 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row1_0 (by decide +kernel) (by decide +kernel)

private lemma row2_0 : matchesRow 2 0
    [0, 0, 2, 5, 3] :=
  certEdge row1_0 (by decide) (by decide +kernel)

private lemma row2_1 : matchesRow 2 1
    [0, 1, 4, 6, 3] :=
  certNext row1_0 row2_0 (by decide +kernel)

private lemma small2 {j : ℕ} (hj : 2*j ≤ 2) : Base 2 j := by
  have h : j ≤ 1 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row2_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row2_1 (by decide +kernel) (by decide +kernel)

private lemma row3_0 : matchesRow 3 0
    [0, 0, 0, 6, 26, 35, 15] :=
  certEdge row2_0 (by decide) (by decide +kernel)

private lemma row3_1 : matchesRow 3 1
    [0, 0, 4, 30, 76, 80, 30] :=
  certNext row2_0 row3_0 (by decide +kernel)

private lemma small3 {j : ℕ} (hj : 2*j ≤ 3) : Base 3 j := by
  have h : j ≤ 1 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row3_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row3_1 (by decide +kernel) (by decide +kernel)

private lemma row4_0 : matchesRow 4 0
    [0, 0, 0, 0, 24, 154, 340, 315, 105] :=
  certEdge row3_0 (by decide) (by decide +kernel)

private lemma row4_1 : matchesRow 4 1
    [0, 0, 0, 18, 208, 785, 1330, 1050, 315] :=
  certNext row3_0 row4_0 (by decide +kernel)

private lemma row4_2 : matchesRow 4 2
    [0, 0, 0, 27, 212, 660, 1000, 735, 210] :=
  certNext row3_1 row4_1 (by decide +kernel)

private lemma small4 {j : ℕ} (hj : 2*j ≤ 4) : Base 4 j := by
  have h : j ≤ 2 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row4_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row4_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row4_2 (by decide +kernel) (by decide +kernel)

private lemma row5_0 : matchesRow 5 0
    [0, 0, 0, 0, 0, 120, 1044, 3304, 4900, 3465, 945] :=
  certEdge row4_0 (by decide) (by decide +kernel)

private lemma row5_1 : matchesRow 5 1
    [0, 0, 0, 0, 96, 1540, 7968, 19264, 24080, 15120, 3780] :=
  certNext row4_0 row5_0 (by decide +kernel)

private lemma row5_2 : matchesRow 5 2
    [0, 0, 0, 0, 320, 3375, 14010, 29575, 33740, 19845, 4725] :=
  certNext row4_1 row5_1 (by decide +kernel)

private lemma small5 {j : ℕ} (hj : 2*j ≤ 5) : Base 5 j := by
  have h : j ≤ 2 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row5_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row5_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row5_2 (by decide +kernel) (by decide +kernel)

private lemma row6_0 : matchesRow 6 0
    [0, 0, 0, 0, 0, 0, 720, 8028, 33740, 70532, 78750, 45045, 10395] :=
  certEdge row5_0 (by decide) (by decide +kernel)

private lemma row6_1 : matchesRow 6 1
    [0, 0, 0, 0, 0, 600, 12528, 84000, 269836, 473389, 466200, 242550, 51975] :=
  certNext row5_0 row6_0 (by decide +kernel)

private lemma row6_2 : matchesRow 6 2
    [0, 0, 0, 0, 0, 3250, 44004, 233604, 646492, 1022217, 932400, 457380, 93555] :=
  certNext row5_1 row6_1 (by decide +kernel)

private lemma row6_3 : matchesRow 6 3
    [0, 0, 0, 0, 0, 2875, 33150, 159145, 411460, 619640, 544950, 259875, 51975] :=
  certNext row5_2 row6_2 (by decide +kernel)

private lemma small6 {j : ℕ} (hj : 2*j ≤ 6) : Base 6 j := by
  have h : j ≤ 3 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row6_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row6_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row6_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row6_3 (by decide +kernel) (by decide +kernel)

private lemma row7_0 : matchesRow 7 0
    [0, 0, 0, 0, 0, 0, 0, 5040, 69264, 367884, 1008980, 1571570, 1406790, 675675, 135135] :=
  certEdge row6_0 (by decide) (by decide +kernel)

private lemma row7_1 : matchesRow 7 1
    [0, 0, 0, 0, 0, 0, 4320, 112392, 938208, 3818016, 8776740, 12018930, 9743580, 4324320, 810810]
      :=
  certNext row6_0 row7_0 (by decide +kernel)

private lemma row7_2 : matchesRow 7 2
    [0, 0, 0, 0, 0, 0, 33264, 558012, 3665088, 12753090, 26216260, 32999890, 25045020, 10540530,
      1891890] :=
  certNext row6_1 row7_1 (by decide +kernel)

private lemma row7_3 : matchesRow 7 3
    [0, 0, 0, 0, 0, 0, 60480, 841036, 4892608, 15640632, 30205700, 36244670, 26486460, 10810800,
      1891890] :=
  certNext row6_2 row7_2 (by decide +kernel)

private lemma small7 {j : ℕ} (hj : 2*j ≤ 7) : Base 7 j := by
  have h : j ≤ 3 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row7_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row7_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row7_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row7_3 (by decide +kernel) (by decide +kernel)

private lemma row8_0 : matchesRow 8 0
    [0, 0, 0, 0, 0, 0, 0, 0, 40320, 663696, 4302216, 14777620, 29957620, 37147110, 27747720,
      11486475, 2027025] :=
  certEdge row7_0 (by decide) (by decide +kernel)

private lemma row8_1 : matchesRow 8 1
    [0, 0, 0, 0, 0, 0, 0, 35280, 1108224, 11179620, 55697936, 160386710, 285455940, 319804485,
      220089870, 85135050, 14189175] :=
  certNext row7_0 row8_0 (by decide +kernel)

private lemma row8_2 : matchesRow 8 2
    [0, 0, 0, 0, 0, 0, 0, 358092, 7239840, 57312144, 243133456, 623045665, 1014140820, 1058347290,
      687386700, 253378125, 40540500] :=
  certNext row7_1 row8_1 (by decide +kernel)

private lemma row8_3 : matchesRow 8 3
    [0, 0, 0, 0, 0, 0, 0, 1009792, 16667392, 115389666, 444825276, 1060732365, 1632259860,
      1628286660, 1019098080, 364188825, 56756700] :=
  certNext row7_2 row8_2 (by decide +kernel)

private lemma row8_4 : matchesRow 8 4
    [0, 0, 0, 0, 0, 0, 0, 698005, 10554712, 68720463, 253223306, 583368170, 873632760, 852596745,
      524053530, 184459275, 28378350] :=
  certNext row7_3 row8_3 (by decide +kernel)

private lemma small8 {j : ℕ} (hj : 2*j ≤ 8) : Base 8 j := by
  have h : j ≤ 4 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row8_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row8_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row8_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row8_3 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row8_4 (by decide +kernel) (by decide +kernel)

private lemma row9_0 : matchesRow 9 0
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 362880, 6999840, 53961336, 224655816, 566780500, 909508600,
      936275340, 599999400, 218243025, 34459425] :=
  certEdge row8_0 (by decide) (by decide +kernel)

private lemma row9_1 : matchesRow 9 1
    [0, 0, 0, 0, 0, 0, 0, 0, 322560, 11946528, 142340400, 846149744, 2956094592, 6545061380,
      9477668200, 8973264300, 5362156800, 1837836000, 275675400] :=
  certNext row8_0 row9_0 (by decide +kernel)

private lemma row9_2 : matchesRow 9 2
    [0, 0, 0, 0, 0, 0, 0, 0, 4110336, 97997364, 915584520, 4624453944, 14334440472, 28928107065,
      38884015170, 34622713125, 19648629000, 6443912475, 930404475] :=
  certNext row8_1 row9_1 (by decide +kernel)

private lemma row9_3 : matchesRow 9 3
    [0, 0, 0, 0, 0, 0, 0, 0, 15984640, 308335968, 2499456800, 11388421924, 32630436432,
      61876769240, 79067548560, 67504737300, 36972936000, 11762150400, 1654052400] :=
  certNext row8_2 row9_2 (by decide +kernel)

private lemma row9_4 : matchesRow 9 4
    [0, 0, 0, 0, 0, 0, 0, 0, 21518336, 372858129, 2798846470, 12037306589, 32975021772,
      60323007745, 74847582810, 62353015725, 33448615200, 10452692250, 1447295850] :=
  certNext row8_3 row9_3 (by decide +kernel)

private lemma small9 {j : ℕ} (hj : 2*j ≤ 9) : Base 9 j := by
  have h : j ≤ 4 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row9_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row9_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row9_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row9_3 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row9_4 (by decide +kernel) (by decide +kernel)

private lemma row10_0 : matchesRow 10 0
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3628800, 80627040, 724534272, 3568061640, 10855452608,
      21577556000, 28623034440, 25180395240, 14128364250, 4583103525, 654729075] :=
  certEdge row9_0 (by decide) (by decide +kernel)

private lemma row10_1 : matchesRow 10 1
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 3265920, 139996800, 1934720568, 13450621536, 55658958212,
      148639715224, 266474908700, 324777933480, 266073472665, 140456616300, 43212118950,
      5892561675] :=
  certNext row9_0 row10_0 (by decide +kernel)

private lemma row10_2 : matchesRow 10 2
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 50493456, 1394994240, 15122265576, 89241105888, 327067836238,
      794361259692, 1318686018650, 1507689183000, 1170049355475, 589531842900, 174157933950,
      22915517625] :=
  certNext row9_1 row10_1 (by decide +kernel)

private lemma row10_3 : matchesRow 10 3
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 253490796, 5635460840, 52738295456, 279380685408, 942014197553,
      2140250194082, 3363525990825, 3673047978600, 2741173234800, 1335302718750, 383016508875,
      49104680625] :=
  certNext row9_2 row10_2 (by decide +kernel)

private lemma row10_4 : matchesRow 10 4
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 510463296, 10065255840, 86312709681, 427764927348, 1368449172948,
      2979408143712, 4520047206675, 4791526740000, 3486252369600, 1661357798100, 467476559550,
      58925616750] :=
  certNext row9_3 row10_3 (by decide +kernel)

private lemma row10_5 : matchesRow 10 5
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 305093061, 5694236590, 46858317814, 224921894736, 701430186457,
      1495742794546, 2230311283200, 2330013045360, 1674235412850, 789258670200, 219988969200,
      27498621150] :=
  certNext row9_4 row10_4 (by decide +kernel)

private lemma small10 {j : ℕ} (hj : 2*j ≤ 10) : Base 10 j := by
  have h : j ≤ 5 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row10_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row10_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row10_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row10_3 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row10_4 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row10_5 (by decide +kernel) (by decide +kernel)

private lemma row11_0 : matchesRow 11 0
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39916800, 1007441280, 10386470016, 59371808496,
      212784652080, 508072685120, 831832481480, 939838699800, 721686035070, 360100991250,
      105411381075, 13749310575] :=
  certEdge row10_0 (by decide) (by decide +kernel)

private lemma row11_1 : matchesRow 11 1
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36288000, 1773794880, 28018282752, 224182511904, 1078436751392,
      3394492941840, 7309515973760, 10989837258400, 11553804121860, 8338542201990, 3941469031500,
      1099944846000, 137493105750] :=
  certNext row10_0 row11_0 (by decide +kernel)

private lemma row11_2 : matchesRow 11 2
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 663696000, 20945468808, 259766949024, 1763901942088,
      7508023194672, 21461807607240, 42721576177280, 60144177233140, 59783279676120,
      41103192950820, 18620494893000, 5004749049300, 604969665300] :=
  certNext row10_1 row11_1 (by decide +kernel)

private lemma row11_3 : matchesRow 11 3
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4120776000, 104309558144, 1113230059392, 6763243839352,
      26396010745104, 70352096374560, 132156535871360, 177168241250000, 168869116716300,
      111948632645850, 49117775206500, 12832689870000, 1512424163250] :=
  certNext row10_2 row11_2 (by decide +kernel)

private lemma row11_4 : matchesRow 11 4
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11154176000, 248305323794, 2410637151912, 13613475093647,
      50122069851854, 127361627878485, 229898436527760, 297942008364000, 275829686332200,
      178274433887550, 76491997832250, 19592767569375, 2268636244875] :=
  certNext row10_3 row11_3 (by decide +kernel)

private lemma row11_5 : matchesRow 11 5
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12493096000, 259440351214, 2388717833304, 12938288768548,
      46056883921048, 113821599001110, 200715614779680, 254998001097840, 232055152809480,
      147753146841300, 62565910407000, 15839205782400, 1814908995900] :=
  certNext row10_4 row11_4 (by decide +kernel)

private lemma small11 {j : ℕ} (hj : 2*j ≤ 11) : Base 11 j := by
  have h : j ≤ 5 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row11_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row11_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row11_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row11_3 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row11_4 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row11_5 (by decide +kernel) (by decide +kernel)

private lemma row12_0 : matchesRow 12 0
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 479001600, 13575738240, 158507316864, 1035987707664,
      4295131560720, 12041790080320, 23610220313680, 32829919962840, 32290655997600,
      21995841517650, 9881171199900, 2635284526875, 316234143225] :=
  certEdge row11_0 (by decide) (by decide +kernel)

private lemma row12_1 : matchesRow 12 1
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 439084800, 24178590720, 431265803904, 3919560333312,
      21593132831088, 78683144620080, 198978639499640, 358198767006080, 463243314143610,
      427958276545800, 275937969332025, 118069913011050, 30147654987450, 3478575575475] :=
  certNext row11_0 row12_0 (by decide +kernel)

private lemma row12_2 : matchesRow 12 2
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9316787040, 331898857344, 4654102727664, 35906249686112,
      174951089155752, 578445123416160, 1350684892837280, 2273750621862720, 2776298401851975,
      2439797265605700, 1505457845892000, 619488937267200, 152741091177675, 17076643734150] :=
  certNext row11_1 row12_1 (by decide +kernel)

private lemma row12_3 : matchesRow 12 3
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69407571816, 1979540117280, 23839697976952, 164188933097904,
      731793202716576, 2250489292731680, 4947123741339780, 7911739166010680, 9242498220600645,
      7814609081779500, 4660447980087900, 1860483377352600, 446417198852625, 48700058056650] :=
  certNext row11_2 row12_2 (by decide +kernel)

private lemma row12_4 : matchesRow 12 4
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 237985829356, 5934588438768, 64680420654278,
      412136793830476, 1725404867386200, 5038870369252720, 10605189758733570, 16341342421544140,
      18484907339848950, 15194483877573000, 8838492232444875, 3450847799148750, 811667634277500,
      86964389386875] :=
  certNext row11_3 row12_3 (by decide +kernel)

private lemma row12_5 : matchesRow 12 5
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 387828278706, 8930395488168, 91522323579687,
      555269560233102, 2233419592370967, 6308644063001280, 12908208526403190, 19414043675846820,
      21503511617007420, 17352499425861600, 9930210407617500, 3820988406034800, 887036771746125,
      93921540537825] :=
  certNext row11_4 row12_4 (by decide +kernel)

private lemma row12_6 : matchesRow 12 6
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 210480374951, 4667974592556, 46447890936590,
      275181398381604, 1085419290834879, 3016209320043920, 6086395704429040, 9045278535733440,
      9915217490087910, 7928494985010600, 4500650437182900, 1719323788782600, 396557615604150,
      41742906905700] :=
  certNext row11_5 row12_5 (by decide +kernel)

private lemma small12 {j : ℕ} (hj : 2*j ≤ 12) : Base 12 j := by
  have h : j ≤ 6 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row12_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row12_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row12_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row12_3 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row12_4 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row12_5 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row12_6 (by decide +kernel) (by decide +kernel)

private lemma row13_0 : matchesRow 13 0
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6227020800, 196287356160, 2567670088320,
      18953413075584, 89593039854864, 289769457978000, 665346407405680, 1105192585216720,
      1334702175206400, 1162012289337900, 711175450986000, 290513766242700, 71152682225625,
      7905853580625] :=
  certEdge row12_0 (by decide) (by decide +kernel)

private lemma row13_1 : matchesRow 13 1
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5748019200, 352969194240, 7037427979008, 71859761807040,
      447820564299264, 1862127890418432, 5434478920110240, 11457039173099520, 17696260784922720,
      20064975928697700, 16526426878962000, 9627853901866200, 3762764658853200, 885455601030000,
      94870242967500] :=
  certNext row12_0 row13_0 (by decide +kernel)

private lemma row13_2 : matchesRow 13 2
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 139323525120, 5546656058112, 87069506928768,
      755129087593920, 4161740609829504, 15694493435744760, 42260316599460960, 83236180054707680,
      121256443478490320, 130639096325412675, 102853211848036650, 57556968254460675,
      21695770452856500, 4941158487890625, 513880482740625] :=
  certNext row12_1 row13_1 (by decide +kernel)

private lemma row13_3 : matchesRow 13 3
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1217507106816, 38768603012256, 522051002234944,
      4035855095425920, 20312190336615424, 71120370082824608, 179956286877407040,
      336110078991847160, 467612842470693920, 483864865947262800, 367568813620008000,
      199224980358604200, 72968287853260800, 16191188133120000, 1644417544770000] :=
  certNext row12_2 row13_2 (by decide +kernel)

private lemma row13_4 : matchesRow 13 4
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5089148393472, 141120349203548, 1713435703427448,
      12212633656225860, 57546054632141504, 190753324331535966, 460791789775136820,
      826991082042114990, 1111287063540774120, 1115308381142981025, 824571200315812950,
      436205260488222225, 156308633958777300, 34003076250268125, 3391611186088125] :=
  certNext row12_3 row13_3 (by decide +kernel)

private lemma row13_5 : matchesRow 13 5
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10918707351552, 277541666042212, 3148779525803912,
      21251555630508060, 95738294260340160, 305608750821005632, 714885511225485600,
      1247878629793115320, 1636678938611516800, 1607837096598232500, 1166308649463157200,
      606561542145959400, 214039074209360400, 45917197596270000, 4522148248117500] :=
  certNext row12_4 row13_4 (by decide +kernel)

private lemma row13_6 : matchesRow 13 6
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10790608637952, 261256434836111, 2851439709708590,
      18647274013726215, 81834306785282480, 255513586831909406, 586498511468649780,
      1007128498257551670, 1302107091916230600, 1263059972275251150, 905937368467131000,
      466411278243660750, 163089537280569900, 34698791365363125, 3391611186088125] :=
  certNext row12_5 row13_5 (by decide +kernel)

private lemma small13 {j : ℕ} (hj : 2*j ≤ 13) : Base 13 j := by
  have h : j ≤ 6 := by omega
  interval_cases j
  · exact certBase (by decide) (by decide) row13_0 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row13_1 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row13_2 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row13_3 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row13_4 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row13_5 (by decide +kernel) (by decide +kernel)
  · exact certBase (by decide) (by decide) row13_6 (by decide +kernel) (by decide +kernel)

private lemma small {k j : ℕ} (hk : k ≤ 13) (hj : 2*j ≤ k) : Base k j := by
  interval_cases k
  · exact small0 hj
  · exact small1 hj
  · exact small2 hj
  · exact small3 hj
  · exact small4 hj
  · exact small5 hj
  · exact small6 hj
  · exact small7 hj
  · exact small8 hj
  · exact small9 hj
  · exact small10 hj
  · exact small11 hj
  · exact small12 hj
  · exact small13 hj

private lemma positive (hp : H3) (k j n : ℕ) (hj : 2*j ≤ k) (hl : k ≤ n+1)
    (he : j = 0 → k ≤ n) (hu : n ≤ 2*k) : 0 < B k j n := by
  by_cases hk : k ≤ 13
  · exact (small hk hj).2 n hl he hu
  by_cases h : j = 0
  · subst j
    exact edge_pos k n (he rfl) hu
  exact hp k j n (by omega) (by omega) hj hl hu

private def inside (k j n : ℕ) := k ≤ n+1 ∧ (j = 0 → k ≤ n) ∧ n ≤ 2*k

private lemma support (hp : H3) {k j : ℕ} (hj : 2*j ≤ k) (n : ℕ) :
    (inside k j n ∧ 0 < B k j n) ∨ (¬ inside k j n ∧ B k j n = 0) := by
  by_cases h : inside k j n
  · exact Or.inl ⟨h, positive hp k j n hj h.1 h.2.1 h.2.2⟩
  right
  refine ⟨h, ?_⟩
  unfold inside at h
  by_cases ha : n+1 < k
  · exact below k j n ha
  by_cases hb : 2*k < n
  · exact above k j n hj hb
  obtain rfl : j = 0 := by omega
  exact below_edge k n (by omega)

private lemma nn (hp : H3) {k j : ℕ} (hj : 2*j ≤ k) (n : ℕ) : 0 ≤ B k j n := by
  rcases support hp hj n with h | h
  · exact h.2.le
  · exact h.2.ge

-- Two neighboring LC inequalities also control the outer product.
private lemma outer {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : a*c ≤ b^2) (h' : b*d ≤ c^2) : a*d ≤ b*c := by
  apply le_of_mul_le_mul_left _ hb
  calc
    b * (a*d) = a*(b*d) := by ring
    _ ≤ a*c^2 := mul_le_mul_of_nonneg_left h' ha
    _ = (a*c)*c := by ring
    _ ≤ b^2*c := mul_le_mul_of_nonneg_right h hc
    _ = b*(b*c) := by ring

private lemma weighted {a b c d x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : a*c ≤ b^2) (h' : b*d ≤ c^2) (ho : a*d ≤ b*c) :
    ((x-1)*b + (y-1)*a) * ((x+1)*d + (y+1)*c) ≤ (x*c + y*b)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ (y-1)*(y+1) by
    exact mul_nonneg (by omega) (by omega))
  have h₂ := mul_le_mul_of_nonneg_left h' (show 0 ≤ (x-1)*(x+1) by
    exact mul_nonneg (by omega) (by omega))
  have h₃ := mul_le_mul_of_nonneg_left ho (show 0 ≤ (y-1)*(x+1) by
    exact mul_nonneg (by omega) (by omega))
  linarith only [h₁, h₂, h₃, sq_nonneg (b+c)]

private lemma step_lc {v : Row} (hl : LC v) (hn : ∀ i, 0 ≤ v i)
    (r : ℕ) (hp : 0 < v (r+1)) (c : ℤ) (hc : 1 ≤ (r : ℤ)+2+c) :
    step c v (r+1) * step c v (r+3) ≤ step c v (r+2)^2 := by
  have h := weighted hc (show 1 ≤ (r : ℤ)+2 by omega) (hl r) (hl (r+1))
    (outer (hn r) hp (hn (r+2)) (hl r) (hl (r+1)))
  simp only [step, show r+1-1 = r by omega, show r+3-1 = r+2 by omega,
    show r+2-1 = r+1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  convert h using 1
  ring

private def pairSum (w : Row) (n : ℕ) := w n + w (n-1)

private lemma pair_lc (w : Row) (r : ℕ)
    (ha : 0 ≤ w (r+1)) (hb : 0 < w (r+2)) (hc : 0 ≤ w (r+3))
    (h : w (r+1) * w (r+3) ≤ w (r+2)^2)
    (h' : w (r+2) * w (r+4) ≤ w (r+3)^2) :
    pairSum w (r+2) * pairSum w (r+4) ≤ pairSum w (r+3)^2 := by
  have ho := outer ha hb hc h h'
  simp only [pairSum, show r+2-1 = r+1 by omega, show r+4-1 = r+3 by omega,
    show r+3-1 = r+2 by omega]
  linarith only [h, h', ho]

private lemma transformed (hp : H3) {k j n : ℕ} (_hk : 13 ≤ k) (hj : 2*j ≤ k) (hj' : 0 < j)
    (hl : LC (B k j)) (hn : k ≤ n) (hu : n ≤ 2*k) :
    let w := step (1 - (k : ℤ)) (B k j)
    pairSum w n * pairSum w (n+2) ≤ pairSum w (n+1)^2 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r+2 := ⟨n-2, by omega⟩
  let v := B k j
  let w := step (1 - (k : ℤ)) v
  have hv : ∀ i, 0 ≤ v i := nn hp hj
  have hpos (i : ℕ) (h : k ≤ i+1) (h' : i ≤ 2*k) : 0 < v i := by
    exact positive hp k j i hj h (by omega) h'
  have hw (i : ℕ) (hi : r+1 ≤ i) : 0 ≤ w i :=
    add_nonneg (mul_nonneg (by omega : 0 ≤ (i : ℤ) + (1 - (k : ℤ))) (hv i))
      (mul_nonneg (by positivity) (hv _))
  have hw' : 0 < w (r+2) :=
    add_pos_of_pos_of_nonneg
      (mul_pos (by omega : 0 < ((r+2 : ℕ) : ℤ) + (1 - (k : ℤ)))
        (hpos _ (by omega) (by omega))) (mul_nonneg (by positivity) (hv _))
  exact pair_lc w r (hw _ le_rfl) hw' (hw _ (by omega))
    (step_lc hl hv r (hpos _ (by omega) (by omega)) _ (by omega))
    (step_lc hl hv (r+1) (hpos _ (by omega) (by omega)) _ (by omega))

private def mix (k j : ℕ) (n : ℕ) :=
  ((k : ℤ) + 2 - j) * B (k+1) j n + (j + 1 : ℤ) * B (k+1) (j+1) n

private lemma strong (hp : H3) {k j n : ℕ} (hk : 13 ≤ k) (hj : 2*j ≤ k) (hj' : 0 < j)
    (hl : LC (B k j)) (hn : k ≤ n) (hu : n ≤ 2*k) :
    let f := mix k j
    ((n : ℤ)+1)^2 * (f n * f (n+2)) ≤ (((n : ℤ)+1)^2-1) * f (n+1)^2 := by
  let w := step (1 - (k : ℤ)) (B k j)
  have he (i : ℕ) : mix k j i = (i : ℤ) * pairSum w i := by
    rw [mix, recurrence, step, add_zero, ← mul_add]
    rfl
  have h := transformed hp hk hj hj' hl hn hu
  change pairSum w n * pairSum w (n+2) ≤ pairSum w (n+1)^2 at h
  dsimp only
  rw [he, he, he]
  push_cast
  have hc : 0 ≤ (n : ℤ)*(n+2)*(n+1)^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h hc]

-- Cauchy-Schwarz with all denominators cleared. Both summands obey the
-- same upper bound p/q on their curvature ratios.
private lemma cs {p q a b c d e f : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hx : q*b^2 ≤ p*(a*c)) (hy : q*e^2 ≤ p*(d*f)) :
    q*(2*b*e) ≤ p*(a*f+c*d) := by
  have h := mul_le_mul hx hy (mul_nonneg hq (sq_nonneg _))
    (mul_nonneg hp (mul_nonneg ha hc))
  have hs : (q*(2*b*e))^2 ≤ (p*(a*f+c*d))^2 := by
    linarith only [h, sq_nonneg (p*(a*f-c*d))]
  exact le_of_sq_le_sq hs (by positivity)

private lemma cs_add {p q a b c d e f u v : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : q*b^2 ≤ p*(a*c)) (hy : q*e^2 ≤ p*(d*f)) :
    q*(u*b+v*e)^2 ≤ p*((u*a+v*d)*(u*c+v*f)) := by
  have h := cs hp hq ha hc hd hf hx hy
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg u),
    mul_le_mul_of_nonneg_left hy (sq_nonneg v),
    mul_le_mul_of_nonneg_left h (mul_nonneg hu hv)]

private lemma even_lc {t u v a b c d e f : ℤ} (ht : 1 < t)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hf : 0 < f)
    (bound : (t^2-1)*b^2*(d*f) ≤ t^2*e^2*(a*c))
    (h : t^2*((u*a+v*d)*(u*c+v*f)) ≤ (t^2-1)*(u*b+v*e)^2) : d*f ≤ e^2 := by
  have hq : 0 ≤ (t^2-1)*(d*f) := mul_nonneg (by nlinarith) (by positivity)
  have h₁ : (t^2-1)*(d*f)*b^2 ≤ t^2*e^2*(a*c) := by linarith only [bound]
  have h₂ : (t^2-1)*(d*f)*e^2 ≤ t^2*e^2*(d*f) := by
    linarith only [mul_nonneg (mul_nonneg hd.le hf.le) (sq_nonneg e)]
  have h₃ := cs_add (by positivity) hq ha.le hc.le hd.le hf.le hu.le hv.le h₁ h₂
  have ht' : 0 < t := by omega
  apply le_of_mul_le_mul_left _ (show 0 < t^2*((u*a+v*d)*(u*c+v*f)) by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hd.le hf.le), h₃]

private lemma odd_lc {t u a b c : ℤ} (ht : 1 < t) (hu : 0 < u)
    (h : t^2*((u*a)*(u*c)) ≤ (t^2-1)*(u*b)^2) : a*c ≤ b^2 := by
  have ht' : 0 < t := by omega
  apply le_of_mul_le_mul_left _ (show 0 < t^2*u^2 by positivity)
  linarith only [h, sq_nonneg (u*b)]

private lemma on_interval (hp : H3) {k j : ℕ} (hj : 2*j ≤ k)
    (h : ∀ n, k ≤ n+1 → (j = 0 → k ≤ n) → n+2 ≤ 2*k →
      B k j n * B k j (n+2) ≤ B k j (n+1)^2) : LC (B k j) := by
  intro n
  rcases support hp hj n with ha | ha
  · rcases support hp hj (n+2) with hc | hc
    · exact h n ha.1.1 ha.1.2.1 hc.1.2.2
    rw [hc.2, mul_zero]
    exact sq_nonneg _
  rw [ha.2, zero_mul]
  exact sq_nonneg _

private lemma balanced (h₂ : H2) (hp : H3) {k : ℕ} (hk : 13 ≤ k)
    (hl : LC (B k (k/2))) : LC (B (k+1) ((k+1)/2)) := by
  apply on_interval hp (by omega)
  intro n hn _ hu
  have h := strong hp hk (by omega : 2*(k/2) ≤ k) (by omega) hl
    (show k ≤ n by omega) (by omega)
  dsimp only [mix] at h
  let j := k/2
  have ht : 1 < (n : ℤ)+1 := by omega
  have hw : 0 < (k : ℤ)+2-j := by omega
  by_cases he : (k+1)/2 = j
  · rw [he]
    have hz (i : ℕ) : B (k+1) (k/2+1) i = 0 := by
      rw [show k+1 = 2*(k/2)+1 by omega]
      exact odd_zero _ _
    simp only [hz, mul_zero, add_zero] at h
    exact odd_lc ht hw h
  have he' : (k+1)/2 = j+1 := by omega
  rw [he']
  have p (i r : ℕ) (hi : i = j ∨ i = j+1) (hr : n ≤ r) (hr' : r ≤ n+2) :
      0 < B (k+1) i r := positive hp _ _ _ (by omega) (by omega) (by omega) (by omega)
  have px := fun r => p j r (Or.inl rfl)
  have py := fun r => p (j+1) r (Or.inr rfl)
  have hb := h₂ j n (by omega)
  rw [show 2*(j+1) = k+1 by omega] at hb
  exact even_lc ht hw (by omega : 0 < (j : ℤ)+1)
    (px n le_rfl (by omega)) (px (n+2) (by omega) le_rfl)
    (py n le_rfl (by omega)) (py (n+2) (by omega) le_rfl)
    (hb (px n le_rfl (by omega)) (px (n+1) (by omega) (by omega))
      (px (n+2) (by omega) le_rfl) (py n le_rfl (by omega))
      (py (n+1) (by omega) (by omega)) (py (n+2) (by omega) le_rfl)) h

private lemma central (h₂ : H2) (hp : H3) (k : ℕ) : LC (B k (k/2)) := by
  induction k with
  | zero => exact (small0 (j := 0) (by decide)).1
  | succ k ih =>
    by_cases hk : k+1 ≤ 13
    · exact (small hk (show 2*((k+1)/2) ≤ k+1 by omega)).1
    exact balanced h₂ hp (by omega) ih

private lemma propagate (h₁ : H1) (hp : H3) {k j : ℕ} (hj : 2*(j+1) ≤ k)
    (hl : LC (B k (j+1))) : LC (B k j) := by
  apply on_interval hp (by omega)
  intro n hn hj' hu
  have p (i r : ℕ) (hi : i = j ∨ i = j+1) (hr : n ≤ r) (hr' : r ≤ n+2) :
      0 < B k i r := positive hp _ _ _ (by omega) (by omega) (by omega) (by omega)
  have px := fun r => p j r (Or.inl rfl)
  have py := fun r => p (j+1) r (Or.inr rfl)
  have ha := px n le_rfl (by omega)
  have hc := px (n+2) (by omega) le_rfl
  have hd := py n le_rfl (by omega)
  have hf := py (n+2) (by omega) le_rfl
  have h := h₁ k j n hj ha (px (n+1) (by omega) (by omega)) hc hd
    (py (n+1) (by omega) (by omega)) hf
  apply le_of_mul_le_mul_right _ (mul_pos hd hf)
  rw [mul_comm (B k j n * _)]
  exact (mul_le_mul_of_nonneg_right (hl n) (mul_pos ha hc).le).trans h

private lemma rows (h₁ : H1) (h₂ : H2) (hp : H3) (k j : ℕ) (hj : 2*j ≤ k) :
    LC (B k j) := by
  by_cases hk : k ≤ 13
  · exact (small hk hj).1
  suffices ∀ i ≤ k/2, LC (B k (k/2-i)) by
    simpa [Nat.sub_sub_self (show j ≤ k/2 by omega)] using this (k/2-j) (by omega)
  intro i hi
  induction i with
  | zero => exact central h₂ hp k
  | succ i ih =>
    apply propagate h₁ hp (by omega)
    rw [show k/2-(i+1)+1 = k/2-i by omega]
    exact ih (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_24563.main := by
  intro h₁ h₂ hp k j hj
  refine ⟨nn hp hj, rows h₁ h₂ hp k j hj, ?_⟩
  intro a b c hab hbc ha hc
  have h : inside k j a := ((support hp hj a).resolve_right fun t => ha t.2).1
  have g : inside k j c := ((support hp hj c).resolve_right fun t => hc t.2).1
  unfold inside at h g
  exact (positive hp k j b hj (by omega) (by omega) (by omega)).ne'

end

end OMA.R_arxiv_2611_24563_R4
