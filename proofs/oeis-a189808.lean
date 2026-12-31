import OMAStatements.S_oeis_a189808
import Mathlib

open OMA.S_oeis_a189808 Finset PowerSeries

abbrev G (d e : ℤ) (t : Fin 4 × Fin 4 × Fin 4) :=
  ((t.2.1 : ℤ) - t.1) * (t.2.2 - t.1) + d * e = 0 ∧ ((t.2.2 : ℤ) - t.1) * d < (t.2.1 - t.1) * e

def F (d e : ℤ) : ℕ := #{t | G d e t}

def f (a b c : ℕ) := F (b - a) (c - a)

def S (n : ℕ) := ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, f a b c

def P (m y : ℕ) := f 0 (m + 1) y + f 0 y (m + 1) + f (m + 1) 0 y + f (m + 1) y 0 + f y 0 (m + 1) + f y (m + 1) 0

def c (m : ℕ) := (P m 0 + P m (m + 1)) / 2 + ∑ y ∈ range m, P m (y + 1)

theorem F0 {d e : ℤ} (h : d = 0 ∨ e = 0 ∨ 10 < d.natAbs + e.natAbs) :
    F d e = if d = 0 ↔ e = 0 then 0 else 6 := by
  have : d = 0 ∨ e = 0 ∨ 9 < (d * e).natAbs := by
    rw [Int.natAbs_mul]
    by_contra!
    nlinarith [show 1 ≤ d.natAbs by omega, show 1 ≤ e.natAbs by omega, show 11 ≤ d.natAbs + e.natAbs by omega]
  obtain rfl | rfl | h := this <;> simp [F, G, card_filter, Fintype.sum_prod_type, Fin.sum_univ_four, -sum_boole]
  iterate 2 grind
  repeat rw [if_neg (by grind)]
  grind

theorem E (m : ℕ) : S (m + 2) + S m = 2 * S (m + 1) + c m := by
  have k a b c : f (a + 1) (b + 1) (c + 1) = f a b c := by simp [f]
  have i := S.eq_1 (m + 1)
  have j := i
  have l := S.eq_1 (m + 2)
  simp only [sum_range_succ _ m, sum_add_distrib, ← S.eq_1] at i
  simp only [sum_range_succ' _ m, sum_add_distrib, k, ← S.eq_1] at j
  simp only [sum_range_succ' _ (m + 1), sum_range_succ _ m, sum_add_distrib, k, ← S.eq_1] at l
  simp only [c, P, sum_add_distrib]
  omega

theorem Q (m : ℕ) (h : 9 < m) : c m = 24 := by
  have g y (_ : y < m + 2) : P m y = if y = 0 ∨ y = m + 1 then 24 else 0 := by
    unfold P f
    repeat rw [F0 (by omega)]
    grind
  rw [c, sum_eq_zero] <;> grind

theorem A (n : ℕ) : A189808 n = S (n + 1) := by
  classical
  trans #{t : (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) × Fin 4 × Fin 4 × Fin 4 |
    G (t.1.2.1 - t.1.1) (t.1.2.2 - t.1.1) t.2}
  · rw [A189808, eq_comm]
    apply card_bij fun t _ => {(t.2.1, t.1.1), (t.2.2.1, t.1.2.1), (t.2.2.2, t.1.2.2)}
    · intro t h
      have := (mem_filter.1 h).2
      simp [IsRightSet, IsRightTriple]
      grind
    · intro s h t i e
      simp [Subset.antisymm_iff, insert_subset_iff] at h i e
      have := (mul_pos (sub_pos.2 h.2) (sub_pos.2 h.2)).ne'
      grind
    · intro T hT
      obtain ⟨⟨x, a⟩, -, ⟨y, b⟩, -, ⟨z, c⟩, -, rfl, h, g⟩ := (mem_filter.1 hT).2
      obtain i | i := lt_or_gt_of_ne h <;> obtain g | g | g := g <;> [use ((a, c, b), x, z, y); use ((b, a, c), y, x, z); use ((c, b, a), z, y, x); use ((a, b, c), x, y, z); use ((b, c, a), y, z, x); use ((c, a, b), z, x, y)] <;> grind
  · simp [S, f, F, sum_range, card_filter, Fintype.sum_prod_type, -sum_boole]

theorem OMA.solution : type_of% @OMA.S_oeis_a189808.main := by
  have h : S 0 = 0 ∧ S 1 = 0 ∧ c 0 = 28 ∧ c 1 = 38 ∧ c 2 = 40 ∧ c 3 = 36 ∧ c 4 = 40 ∧ c 5 = 26 ∧ c 6 = 32 ∧ c 7 = 24 ∧ c 8 = 24 ∧ c 9 = 28 := by decide +kernel
  have q n := Q (n + 10) (by omega)
  ext n
  have e := E (n - 1)
  have i := E (n - 2)
  have a := A
  generalize S = s, c = d at *
  rcases n with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [h, q, a, pow_succ, mul_add, sub_mul, mul_assoc, add_assoc, coeff_X, coeff_succ_X_mul, -eq_intCast, ← map_ofNat C] at e i ⊢ <;> omega
