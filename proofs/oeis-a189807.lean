import OMAStatements.S_oeis_a189807
import Mathlib

open OMA.S_oeis_a189807 Finset PowerSeries

abbrev G (d e : ℤ) (t : Fin 3 × Fin 3 × Fin 3) :=
  ((t.2.1 : ℤ) - t.1) * (t.2.2 - t.1) + d * e = 0 ∧ ((t.2.2 : ℤ) - t.1) * d < (t.2.1 - t.1) * e

def F (d e : ℤ) : ℕ := #{t | G d e t}

def f (a b c : ℕ) := F (b - a) (c - a)

def S (n : ℕ) := ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, f a b c

theorem F0 {d e : ℤ} (h : d = 0 ∨ e = 0 ∨ 5 < d.natAbs + e.natAbs) :
    F d e = if d = 0 ↔ e = 0 then 0 else 3 := by
  have : d = 0 ∨ e = 0 ∨ 4 < (d * e).natAbs := by
    rw [Int.natAbs_mul]
    by_contra!
    nlinarith [show 1 ≤ d.natAbs by omega, show 1 ≤ e.natAbs by omega, show 6 ≤ d.natAbs + e.natAbs by omega]
  obtain rfl | rfl | h := this <;> simp [F, G, card_filter, Fintype.sum_prod_type, Fin.sum_univ_three, -sum_boole, *] <;> grind (splits := 40)

theorem E (m : ℕ) (h : 4 < m) : S (m + 2) + S m = 2 * S (m + 1) + 12 := by
  have g y (_ : y < m + 2) : f 0 (m + 1) y + f 0 y (m + 1) + f (m + 1) 0 y + f (m + 1) y 0 + f y 0 (m + 1) +
      f y (m + 1) 0 = if y = 0 ∨ y = m + 1 then 12 else 0 := by
    unfold f
    repeat rw [F0 (by omega)]
    grind
  have k a b c : f (a + 1) (b + 1) (c + 1) = f a b c := by simp [f]
  have i := S.eq_1 (m + 1)
  have j := i
  have l := S.eq_1 (m + 2)
  have o : ∑ y ∈ range m, _ = 0 := sum_eq_zero fun y hy => (g (y + 1) (by grind)).trans (by grind)
  simp only [sum_range_succ _ m, sum_add_distrib, ← S.eq_1] at i
  simp only [sum_range_succ' _ m, sum_add_distrib, k, ← S.eq_1] at j
  simp only [sum_range_succ' _ (m + 1), sum_range_succ _ m, sum_add_distrib, k, ← S.eq_1] at l
  have p := g 0
  have q := g (m + 1)
  simp only [sum_add_distrib] at o
  simp at p q
  omega

theorem R {u v d e : ℤ} (h : u * v + d * e = 0) (g : v * d = u * e) : u = 0 ∧ d = 0 ∨ v = 0 ∧ e = 0 := by
  simp only [← mul_self_add_mul_self_eq_zero, ← mul_eq_zero]
  grind

theorem A (n : ℕ) : a n = S (n + 1) := by
  classical
  trans #{t : (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) × Fin 3 × Fin 3 × Fin 3 |
    G (t.1.2.1 - t.1.1) (t.1.2.2 - t.1.1) t.2}
  · rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]
    apply card_bij fun t _ => {(t.2.1, t.1.1), (t.2.2.1, t.1.2.1), (t.2.2.2, t.1.2.2)}
    · intro t h
      have := (mem_filter.1 h).2
      simp [IsRight, Perp, card_insert_eq_ite]
      grind
    · intro s h t i e
      simp [Subset.antisymm_iff, insert_subset_iff] at h i e
      have := (mul_pos (sub_pos.2 h.2) (sub_pos.2 h.2)).ne'
      grind
    · intro T hT
      obtain ⟨h3, ⟨x, a⟩, hp, ⟨y, b⟩, hq, ⟨z, c⟩, hr, h1, h2, h4, h⟩ := (mem_filter.1 hT).2
      have : {(x, a), (y, b), (z, c)} = T := eq_of_subset_of_card_le (by grind) (by grind)
      unfold Perp at h
      obtain g | g | g := lt_trichotomy (((z : ℤ) - x) * (b - a)) ((y - x) * (c - a)) <;> [use ((a, b, c), x, y, z); have := R h g; use ((a, c, b), x, z, y)] <;> grind
  · simp [S, f, F, sum_range, card_filter, Fintype.sum_prod_type, -sum_boole]

theorem OMA.solution : type_of% @OMA.S_oeis_a189807.main := by
  have h : S 1 = 0 ∧ S 2 = 14 ∧ S 3 = 44 ∧ S 4 = 94 ∧ S 5 = 158 ∧ S 6 = 238 ∧ S 7 = 330 := by decide +kernel
  have e n := E (n + 5) (by omega)
  have g n := e (n + 1)
  simp only [A]
  constructor
  · ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [h, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind
  · intro n h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    grind
