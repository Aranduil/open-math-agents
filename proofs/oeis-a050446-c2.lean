import OMAStatements.S_oeis_a050446_c2
import Mathlib

/-!
Proof of oeis-a050446-c2.

* `f m n b` counts the words of length n with letters 0, ..., m, adjacent sums at most m and first letter at most b, by
  the recursion on the first letter (`ok_card`, `words_eq`).
* `f_split`: f (m+1) n (b+1) = f m n b + Σ_k f m (2k) b * f (m+1) (n-1-2k) (m+1), by induction on n in steps of two.
  For b = m this is the recurrence of the entry, so T(n, m) = f m n m (`T_eq`).
* A magic labeling is determined by its edge labels, and they are the words (`labelings_eq`).
* The printed form fails since T(n, m) = T(n, m-1) + a positive sum (`printed`).
-/

open Finset

namespace OMA.S_oeis_a050446_c2

/-- Words with letters `0, ..., m`, adjacent sums at most `m` and first letter at most `b`, by first letters. -/
private def f (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, b => ∑ x ∈ range (b + 1), f m n (m - x)

/-- Splitting at the first letter `0` in an odd place. -/
private lemma f_split (m : ℕ) (n : ℕ) : ∀ b ≤ m, f (m + 1) n (b + 1) =
    f m n b + ∑ k ∈ range ((n + 1) / 2), f m (2 * k) b * f (m + 1) (n - 1 - 2 * k) (m + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => intro b _; simp [f]
    | 1, _ =>
      intro b _
      simp [f]
    | n + 2, ih =>
      intro b hb
      have h1 : f (m + 1) (n + 2) (b + 1) = f (m + 1) (n + 1) (m + 1) + ∑ x ∈ range (b + 1), f (m + 1) (n + 1) (m - x) := by
        rw [f, sum_range_succ']
        rw [add_comm]
        congr 1
        exact sum_congr rfl fun x _ => by rw [show m + 1 - (x + 1) = m - x by omega]
      have h2 : ∀ x ∈ range (b + 1), f (m + 1) (n + 1) (m - x) =
          f m (n + 1) (m - x) + ∑ k ∈ range ((n + 1) / 2), f m (2 * k + 1) (m - x) *
            f (m + 1) (n - 1 - 2 * k) (m + 1) := by
        intro x _
        rw [f, f]
        have h3 : ∀ y ∈ range (m - x + 1), f (m + 1) n (m + 1 - y) =
            f m n (m - y) + ∑ k ∈ range ((n + 1) / 2), f m (2 * k) (m - y) * f (m + 1) (n - 1 - 2 * k) (m + 1) := by
          intro y hy
          have hy := mem_range.mp hy
          rw [show m + 1 - y = m - y + 1 by omega]
          exact ih n (by omega) (m - y) (by omega)
        rw [sum_congr rfl h3, sum_add_distrib, sum_comm]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [f, sum_mul]
      rw [h1, sum_congr rfl h2, sum_add_distrib, sum_comm, show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega,
        sum_range_succ' _ ((n + 1) / 2)]
      have h4 : f m (n + 2) b = ∑ x ∈ range (b + 1), f m (n + 1) (m - x) := rfl
      have h5 : ∀ k ∈ range ((n + 1) / 2), ∑ x ∈ range (b + 1), f m (2 * k + 1) (m - x) *
          f (m + 1) (n - 1 - 2 * k) (m + 1) = f m (2 * (k + 1)) b * f (m + 1) (n + 2 - 1 - 2 * (k + 1)) (m + 1) := by
        intro k _
        rw [← sum_mul, show n + 2 - 1 - 2 * (k + 1) = n - 1 - 2 * k by omega]
        rfl
      rw [← h4, sum_congr rfl h5]
      have h6 : f m (2 * 0) b * f (m + 1) (n + 2 - 1 - 2 * 0) (m + 1) = f (m + 1) (n + 1) (m + 1) := by simp [f]
      rw [h6]; ring

private lemma f_zero (n b : ℕ) (hb : b = 0) : f 0 n b = 1 := by
  subst hb
  induction n with
  | zero => rfl
  | succ n ih => simp [f, ih]

private lemma T_eq (m : ℕ) : ∀ n, T n m = f m n m := by
  induction m with
  | zero => intro n; rw [T, f_zero n 0 rfl]
  | succ m ihm =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rw [T, f_split m n m le_rfl, ihm, ← Fin.sum_univ_eq_sum_range
        (fun k => f m (2 * k) m * f (m + 1) (n - 1 - 2 * k) (m + 1))]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [ihm, ihn _ (by have := k.isLt; omega)]

/-! ### Words -/

/-- Adjacent sums at most `m`. -/
private def adj (m : ℕ) {n : ℕ} (w : Fin n → Fin (m + 1)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n), (w ⟨i, by omega⟩ : ℕ) + w ⟨i + 1, h⟩ ≤ m

private def ok (m b : ℕ) {n : ℕ} (w : Fin n → Fin (m + 1)) : Prop :=
  adj m w ∧ ∀ h : 0 < n, (w ⟨0, h⟩ : ℕ) ≤ b

private lemma ok_cons {m b n : ℕ} (x : Fin (m + 1)) (w : Fin n → Fin (m + 1)) :
    ok m b (Fin.cons x w : Fin (n + 1) → Fin (m + 1)) ↔ (x : ℕ) ≤ b ∧ ok m (m - x) w := by
  have hx := x.isLt
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2 (Nat.succ_pos n), fun i h => ?_, fun h => ?_⟩
    · exact h1 (i + 1) (by omega)
    · have h3 : (x : ℕ) + w ⟨0, h⟩ ≤ m := h1 0 (Nat.succ_lt_succ h)
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i h => ?_, fun _ => h1⟩
    cases i with
    | zero =>
      have h4 := h3 (by omega)
      change (x : ℕ) + w ⟨0, _⟩ ≤ m
      omega
    | succ i => exact h2 i (by omega)

open Classical in
private lemma ok_card (m n : ℕ) : ∀ b ≤ m, (univ.filter fun w : Fin n → Fin (m + 1) => ok m b w).card = f m n b := by
  induction n with
  | zero =>
    intro b _
    rw [f, filter_true_of_mem]
    · simp
    · intro w _; exact ⟨fun i h => by omega, fun h => by omega⟩
  | succ n ih =>
    intro b hb
    rw [f, card_filter, ← (Fin.consEquiv fun _ : Fin (n + 1) => Fin (m + 1)).sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ x : Fin (m + 1), (∑ w : Fin n → Fin (m + 1),
        if ok m b (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (m + 1)) (x, w)) then 1 else 0) =
        if (x : ℕ) ≤ b then f m n (m - x) else 0 := by
      intro x
      have h2 : ∀ w : Fin n → Fin (m + 1), ok m b (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (m + 1)) (x, w)) ↔
          (x : ℕ) ≤ b ∧ ok m (m - x) w := fun w => ok_cons x w
      simp only [h2]
      split_ifs with h3
      · rw [← ih (m - x) (by omega), card_filter]
        simp [h3]
      · simp [h3]
    rw [sum_congr rfl fun x _ => h1 x, Fin.sum_univ_eq_sum_range (fun x => if x ≤ b then f m n (m - x) else 0),
      ← sum_filter]
    congr 1
    ext x; simp only [mem_filter, mem_range]; omega

private lemma words_eq (n m : ℕ) : words n (m + 1) = f m n m := by
  classical
  rw [← ok_card m n m le_rfl, words, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  unfold ok adj
  constructor
  · intro h
    exact ⟨fun i hi => by have := h i hi; omega, fun h0 => by have := (w ⟨0, h0⟩).isLt; omega⟩
  · rintro ⟨h, -⟩ i hi
    have := h i hi
    omega

/-! ### Magic labelings -/

private lemma labelings_eq (n m : ℕ) : labelings n m = words n (m + 1) := by
  rw [labelings, words]
  refine Nat.card_congr ⟨fun p => ⟨fun i => ⟨p.1.1 i, ?_⟩, ?_⟩, fun w => ⟨(fun i => (w.1 i : ℕ), fun v =>
    m - (if h : 0 < (v : ℕ) then (w.1 ⟨v - 1, by omega⟩ : ℕ) else 0) - (if h : (v : ℕ) < n then (w.1 ⟨v, h⟩ : ℕ) else 0)),
      ?_⟩, ?_, ?_⟩
  · have h := p.2 ⟨i, by omega⟩
    simp only [Fin.eta, i.isLt, dif_pos] at h
    omega
  · intro i h
    have h1 := p.2 ⟨i + 1, by omega⟩
    simp only [Nat.succ_pos, dif_pos, h, Nat.add_sub_cancel] at h1
    change (p.1.1 ⟨i, _⟩ + 1) + (p.1.1 ⟨i + 1, _⟩ + 1) ≤ m + 1 + 1
    omega
  · intro v
    dsimp only
    split_ifs with h1 h2 h2
    · have h3 := w.2 (v - 1) (by omega)
      simp only [show (v : ℕ) - 1 + 1 = v by omega] at h3
      omega
    · have := (w.1 ⟨v - 1, by omega⟩).isLt; omega
    · have := (w.1 ⟨v, h2⟩).isLt; omega
    · omega
  · rintro ⟨⟨e, l⟩, h⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext v
    have := h v
    dsimp only at this ⊢
    omega
  · rintro ⟨w, h⟩
    rfl

private lemma word_thm (n m : ℕ) : T n m = words n (m + 1) := by rw [T_eq, words_eq]

private lemma label_thm (n m : ℕ) : T n m = labelings n m := by rw [labelings_eq, word_thm]

private lemma T_pos (n m : ℕ) : 0 < T n m := by
  cases m with
  | zero => rw [T]; norm_num
  | succ m =>
    rw [T]
    have : ∀ k n, 0 < T n k := by
      intro k
      induction k with
      | zero => intro n; rw [T]; norm_num
      | succ k ih => intro n; rw [T]; exact Nat.add_pos_left (ih n) _
    exact Nat.add_pos_left (this m n) _

private lemma printed (n m : ℕ) (hn : 1 ≤ n) : words n m < T n m := by
  cases m with
  | zero =>
    have : IsEmpty (Fin n → Fin 0) := ⟨fun w => (w ⟨0, hn⟩).elim0⟩
    rw [words, Nat.card_of_isEmpty]
    exact T_pos n 0
  | succ m =>
    rw [← word_thm, T.eq_2 n m]
    refine Nat.lt_add_of_pos_right (lt_of_lt_of_le ?_
      (single_le_sum (f := fun k : Fin ((n + 1) / 2) => T (2 * k) m * T (n - 1 - 2 * k) (m + 1))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨0, by omega⟩)))
    exact Nat.mul_pos (T_pos _ _) (T_pos _ _)

private lemma rows : (List.range 8).map (fun n => (List.range 6).map (T n)) =
      [[1, 1, 1, 1, 1, 1], [1, 2, 3, 4, 5, 6], [1, 3, 6, 10, 15, 21], [1, 5, 14, 30, 55, 91], [1, 8, 31, 85, 190, 371],
        [1, 13, 70, 246, 671, 1547], [1, 21, 157, 707, 2353, 6405], [1, 34, 353, 2037, 8272, 26585]] := by
  have h : (fun n => (List.range 6).map (T n)) = fun n => (List.range 6).map fun m => f m n m :=
    funext fun n => List.map_congr_left fun m _ => T_eq m n
  rw [h]
  decide +kernel

end OMA.S_oeis_a050446_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a050446_c2.main :=
  ⟨OMA.S_oeis_a050446_c2.word_thm, OMA.S_oeis_a050446_c2.label_thm, OMA.S_oeis_a050446_c2.printed, OMA.S_oeis_a050446_c2.rows⟩
