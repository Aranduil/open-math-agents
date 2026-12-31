import OMAStatements.S_oeis_a288480
import Mathlib

open OMA.S_oeis_a288480 Filter Topology

def σ : ℕ → List ℕ
  | 0 => [0, 1]
  | 1 => [0, 2]
  | _ => [0, 2, 1, 0]

def f : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 0]
  | _ => [1, 0, 0]

theorem S1 (w : List ℕ) : step (w.flatMap f) = (w.flatMap σ).flatMap f ∧ step (0 :: w.flatMap f) = 0 :: (w.flatMap σ).flatMap f := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons x w h => obtain _ | _ | x := x <;> simp_all [σ, f, step]

def g (v : List ℕ) : ℕ → List ℕ
  | 0 => v
  | n + 1 => (g v n).flatMap σ

theorem S2 (n : ℕ) : iter (n + 1) = 0 :: (g [1, 0] n).flatMap f := by
  induction n with
  | zero => rfl
  | succ n h => rw [iter, h, (S1 _).2, g]

theorem S3 (u v : List ℕ) (n : ℕ) : g (u ++ v) n = g u n ++ g v n ∧ g u (n + 1) = g (u.flatMap σ) n := by
  induction n <;> simp_all [g]
  done

theorem Q : 4 / 3 ≤ √2 ∧ √2 ≤ 10 / 7 ∧ √2 ^ 2 = 2 := ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 (by norm_num), by simp⟩

noncomputable def D (l : List ℕ) : ℝ := (1 + √2) * l.count 1 - √2 * l.length

theorem D0 (u v) : D (u ++ v) = D u + D v := by
  simp [D]
  ring

noncomputable def d (w : List ℕ) : ℝ := D ((w.flatMap σ).flatMap f)

theorem S4 (q r : List ℕ) : d (q.flatMap σ ++ r) = (1 - √2) * d q + d r := by
  have t (u v) : d (u ++ v) = d u + d v := by simp [d, D0]
  rw [t]
  congr
  induction q with
  | nil => simp [d, D]
  | cons x q h =>
    rw [List.flatMap_cons, t, h, ← List.singleton_append, t, mul_add]
    have := Q
    obtain _ | _ | x := x <;> simp [d, D, σ, f] <;> grind

theorem P (h : ℕ → List ℕ) : ∀ v p : List ℕ, p <+: v.flatMap h → ∃ q r x, q <+: v ∧ r <+: h x ∧ p = q.flatMap h ++ r
  | [], p, i => ⟨[], [], 0, by simp_all⟩
  | x :: v, p, i => by
    obtain j | ⟨p, rfl⟩ := List.prefix_or_prefix_of_prefix i (List.prefix_append (h x) (v.flatMap h))
    · exact ⟨[], p, x, by simp [j]⟩
    · obtain ⟨q, r, y, j, k, l⟩ := P h v p ((List.prefix_append_right_inj _).1 i)
      exact ⟨x :: q, r, y, by simp_all⟩

def G (v : List ℕ) := ∀ p : List ℕ, p <+: v → |d p| ≤ 1

theorem R (x : ℕ) : (∀ r ∈ (σ x).inits, |d r| ≤ 2 - √2) ∧ ∀ r ∈ ((σ x).flatMap f).inits, 3 - 3 * √2 ≤ D r ∧ D r ≤ 2 := by
  have := Q
  obtain _ | _ | x := x <;> simp [σ, f, d, D, abs_le] <;> and_intros <;> linarith

theorem G2 : ∀ n, G (g [0] n)
  | 0 => fun p i => by
    have := Q
    have := (List.mem_inits _ _).2 i
    simp [g] at this
    rcases this with rfl | rfl <;> simp [d, D, σ, f, abs_le] <;> grind
  | n + 1 => fun p i => by
    obtain ⟨q, r, x, j, k, rfl⟩ := P σ _ p i
    have := Q
    have := G2 n q j
    have := (R x).1 r ((List.mem_inits _ _).2 k)
    rw [S4, abs_le] at *
    constructor <;> nlinarith

theorem E1 (n : ℕ) (p : List ℕ) (i : p <+: 0 :: (g [0] (n + 1)).flatMap f) : 2 - 4 * √2 ≤ D p ∧ D p ≤ 3 - √2 := by
  have := Q
  obtain _ | ⟨y, p⟩ := p
  · simp [D]
    grind
  obtain ⟨rfl, l⟩ := List.cons_prefix_cons.1 i
  rw [g, List.flatMap_assoc] at l
  obtain ⟨q, r, x, j, k, rfl⟩ := P _ _ p l
  have := abs_le.1 (G2 n q j)
  have := (R x).2 r ((List.mem_inits _ _).2 k)
  rw [← List.flatMap_assoc, ← List.singleton_append, D0, D0, show D [0] = -√2 by simp [D], ← d]
  constructor <;> linarith

theorem N (w : List ℕ) : w.length ≤ (w.flatMap σ).length ∧ w.length ≤ (w.flatMap f).length := by
  induction w with
  | nil => simp
  | cons x w h => obtain _ | _ | x := x <;> simp [σ, f] at * <;> lia

def H (n : ℕ) : List ℕ := 0 :: (g [0] n).flatMap f

theorem H1 (n : ℕ) : H (n + 1) = H n ++ (g [1] n).flatMap f := by
  rw [H, (S3 _ [] n).2]
  simp [H, ← (S3 [0] [1] n).1, ← List.flatMap_append, σ]

theorem L : ∀ n, n < (H n).length ∧ 1 ≤ (g [1] n).length
  | 0 => by decide
  | n + 1 => by
    have := L n
    have := N (g [1] n)
    rw [H1, g]
    simp
    simp at this
    lia

theorem Ge {i n : ℕ} (h : i < (H n).length) : ∀ k, (H (n + k)).getD i 0 = (H n).getD i 0 ∧ i < (H (n + k)).length
  | 0 => ⟨rfl, h⟩
  | k + 1 => by
    have := Ge h k
    rw [← add_assoc, H1, List.getD_append _ _ _ _ this.2]
    simp
    grind

theorem W1 {n i : ℕ} (h : i < (H n).length) : W i = (H n).getD i 0 := by
  have k := (L i).1
  have e : OMA.S_oeis_a288480.iter (i + 2) = H i ++ (g [2, 0, 1] i).flatMap f := by
    rw [S2, (S3 _ [] i).2]
    simp [H, ← List.flatMap_append, ← (S3 [0] [2, 0, 1] i).1, σ]
  rw [W, e, List.getD_append _ _ _ _ k, ← (Ge k n).1, add_comm, (Ge h _).1]

theorem W2 (n : ℕ) : ∀ t ≤ (H n).length, Nat.count (fun i => W i = 1) t = ((H n).take t).count 1
  | 0, _ => by simp
  | t + 1, h => by
    rw [Nat.count_succ, W2 n t (by lia), W1 h, List.take_add_one, List.count_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp [List.count_singleton]

theorem E (t : ℕ) : 2 - 4 * √2 ≤ (1 + √2) * Nat.count (fun i => W i = 1) t - √2 * t ∧ (1 + √2) * Nat.count (fun i => W i = 1) t - √2 * t ≤ 3 - √2 := by
  have := (L (t + 1)).1
  rw [W2 (t + 1) t (by lia)]
  simpa [D, (by lia : t ≤ (H (t + 1)).length)] using E1 t _ ((H (t + 1)).take_prefix t)

theorem T {n : ℕ} (h : 1 ≤ n) : 3 - 4 * √2 ≤ (1 + √2) * n - √2 * a n ∧ (1 + √2) * n - √2 * a n ≤ 3 - √2 := by
  have i : (setOf fun i => W i = 1).Infinite := fun i => by
    have := Q
    obtain ⟨t, k⟩ := exists_nat_gt (3 + (1 + √2) * (i.toFinset.card : ℝ))
    have := E t
    have : (Nat.count (fun i => W i = 1) t : ℝ) ≤ i.toFinset.card := mod_cast Nat.count_le_card i t
    nlinarith
  have e := Nat.count_nth_of_infinite i (n - 1)
  have j := Nat.nth_mem_of_infinite i (n - 1)
  have x := (E (Nat.nth (fun i => W i = 1) (n - 1))).1
  have y := (E (a n)).2
  rw [a, Nat.count_succ, if_pos j, e, Nat.sub_add_cancel h] at y
  rw [e] at x
  rw [a]
  push_cast [h] at *
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a288480.main := by
  have q := Q
  rw [show √(1 / 2) = √2 / 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> grind]
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (eventually_atTop.2 ⟨1, fun n h => ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat 4)), fun n h => ?_⟩
  all_goals
    have := T h
    have k : (1 : ℝ) ≤ n := mod_cast h
    have e : (a n : ℝ) / n = 1 + √2 / 2 - √2 / 2 * ((1 + √2) * n - √2 * a n) / n := by
      field_simp
      grind
  · rw [e, sub_sub_cancel_left, norm_neg, norm_div, Real.norm_natCast]
    gcongr
    exact abs_le.2 (by constructor <;> nlinarith)
  · obtain rfl | h := h.eq_or_lt
    · have : a 1 = 2 := congrArg (· + 1) (Nat.nth_count (p := fun i => W i = 1) (n := 1) rfl)
      rw [this]
      norm_num
      constructor <;> linarith
    have : (2 : ℝ) ≤ n := mod_cast h
    rw [e, sub_sub_cancel, div_lt_one (by linarith), lt_div_iff₀ (by linarith)]
    constructor <;> nlinarith
