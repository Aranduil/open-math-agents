import OMAReductions.R_wpc_lang_trotter_conjecture_R2_H1_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open Matrix OMA.S_wpc_lang_trotter_conjecture

namespace ShearGeneration

variable {R : Type} [CommRing R]

/-- A finite-ring pivot. If a^i = a^(i+k), then 1-a^k vanishes
in precisely the residue fields where a is nonzero. -/
theorem pivot [Finite R] (r a b c d : R) (h : a * d - b * c = 1) (ha : r ^ 2 ∣ a - 1) :
    ∃ t : R, IsUnit (a + r * t * c) := by
  have eqpow : ∃ i k : ℕ, 0 < k ∧ a ^ i = a ^ (i+k) := by
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i, j-i, by omega, by rw [Nat.add_sub_of_le lt.le]; exact e⟩
    · exact ⟨j, i-j, by omega, by rw [Nat.add_sub_of_le gt.le]; exact e.symm⟩
  obtain ⟨i, k, hk, eq⟩ := eqpow
  refine ⟨1 - a ^ k, ?_⟩
  by_contra bad
  obtain ⟨I, hI, hi⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr bad)
  let f := Ideal.Quotient.mk I
  have z : f (a + r * (1 - a ^ k) * c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hi
  rw [map_add, map_mul, map_mul, map_sub, map_one, map_pow] at z
  by_cases a0 : f a = 0
  · rw [a0, zero_pow hk.ne', sub_zero, mul_one, zero_add] at z
    rcases mul_eq_zero.mp z with r0 | c0
    · obtain ⟨x, hx⟩ := ha
      have w := congrArg f hx
      simp [a0, r0] at w
    · have w := congrArg f h
      simp [a0, c0] at w
  · have w := congrArg f eq
    rw [map_pow, map_pow, pow_add] at w
    have one : f a ^ k = 1 := mul_left_cancel₀ (pow_ne_zero i a0) (w.symm.trans (mul_one _).symm)
    simp [one, a0] at z

def U (x : R) : Matrix (Fin 2) (Fin 2) R := !![1, x; 0, 1]
def L (x : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; x, 1]

theorem diagonal (r w u v : R) (ha : u - 1 = r ^ 2 * w) (hv : u * v = 1) :
    U r * L (r * w) * U (r * (-v)) * L (r * (-w * u)) = !![u, 0; 0, v] := by
  have first : U r * L (r * w) = !![u, r; r * w, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, L]
    linear_combination -ha
  have second : !![u, r; r * w, 1] * U (r * (-v)) = !![u, 0; r * w, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]
    · linear_combination -r * hv
    · linear_combination v * ha - hv
  rw [first, second]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L]
  linear_combination -r * w * hv

theorem gauss (u v b c d : R) (hv : u * v = 1) (det : u * d - b * c = 1) :
    L (c * v) * !![u, 0; 0, v] * U (b * v) = !![u, b; c, d] := by
  have first : L (c * v) * !![u, 0; 0, v] = !![u, 0; c, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
    linear_combination c * hv
  rw [first]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U]
  · linear_combination b * hv
  · linear_combination d * hv - v * det

theorem bigcell {S : Set (Matrix (Fin 2) (Fin 2) R)} (r : R)
    (mul : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S) (lines : ∀ x, U (r * x) ∈ S ∧ L (r * x) ∈ S)
    (u b c d : R) (hu : IsUnit u) (det : u * d - b * c = 1)
    (ha : r ^ 2 ∣ u - 1) (hb : r ∣ b) (hc : r ∣ c) :
    !![u, b; c, d] ∈ S := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨w, hw⟩ := ha
  have hd : !![u, 0; 0, v] ∈ S := by
    rw [← diagonal r w u v hw hv]
    exact mul _ (mul _ (mul _ (by simpa only [mul_one] using (lines 1).1) _ (lines w).2)
      _ (lines (-v)).1) _ (lines (-w * u)).2
  rw [← gauss u v b c d hv det]
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy⟩ := hb
  rw [hx, hy, mul_assoc r, mul_assoc r]
  exact mul _ (mul _ (lines (x * v)).2 _ hd) _ (lines (y * v)).1

end ShearGeneration

open ShearGeneration

theorem OMA.solution : OMA.R_wpc_lang_trotter_conjecture_R2_H1_R2.H2 := by
  intro n _ r S mul lines M hd hm
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  have det : a * d - b * c = 1 := by
    rw [Matrix.det_fin_two] at hd
    exact hd
  have ha : r ^ 2 ∣ a - 1 := by simpa [a] using hm 0 0
  have hb : r ^ 2 ∣ b := by simpa [b] using hm 0 1
  have hc : r ^ 2 ∣ c := by simpa [c] using hm 1 0
  obtain ⟨t, hu⟩ := pivot r a b c d det ha
  have rr : r ∣ r ^ 2 := dvd_pow_self r (by decide)
  have core : !![a + r * t * c, b + r * t * d; c, d] ∈ S := by
    apply bigcell r mul lines _ _ _ _ hu
    · linear_combination det
    · rw [add_sub_right_comm]
      exact dvd_add ha (dvd_mul_of_dvd_right hc _)
    · exact dvd_add (rr.trans hb) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · exact rr.trans hc
  have recov : U (r * (-t)) * !![a + r * t * c, b + r * t * d; c, d] = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, a, b, c, d]
  rw [← recov]
  exact mul _ (lines (-t)).1 _ core
