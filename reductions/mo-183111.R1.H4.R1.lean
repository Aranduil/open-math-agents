import OMAReductions.R_mo_183111_R1
import Mathlib

/-!
# Splitting step `mo-183111.R1.H4` at `k = 2000`

Source: https://mathoverflow.net/q/183111

Step `mo-183111.R1.H4` asks that `3^k` has a decimal digit `0` for every `k ≥ 69` in the listed residue
classes mod `500`. The range `69 ≤ k < 2000` is a finite kernel computation over all exponents: the
kernel finds a zero among the lowest 90 positions below the leading digit (position 81 is the
deepest needed). It is proved in this file as `H1_holds`. The tail `k ≥ 2000` is the open part `H2`.
-/

namespace OMA.R_mo_183111_R1_H4_R1

/-- A zero digit at a position below the leading digit. -/
lemma digit {n i : ℕ} (lo : 10 ^ i ≤ n) (zero : n / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 n := by
  have h : i < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, zero] at e
  change (Nat.digits 10 n)[i] = 0 at e
  rw [← e]
  exact List.getElem_mem h

set_option maxHeartbeats 1000000 in
/-- The kernel table of zero digits. -/
lemma table : ∀ k < 1931, ∃ i < 90, 10 ^ i ≤ 3 ^ (k + 69) ∧ 3 ^ (k + 69) / 10 ^ i % 10 = 0 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The finite range `69 ≤ k < 2000`. -/
def H1 : Prop := ∀ k : ℕ, 69 ≤ k → k < 2000 → k % 500 ∈ ([377, 378, 379, 383, 384, 386, 387, 388, 389, 390, 391, 393, 394, 396, 397, 399, 405, 406, 407,
    408, 409, 411, 412, 413, 414, 416, 417, 418, 419, 423, 424, 425, 428, 429, 430, 431, 432, 433,
    434, 436, 437, 439, 443, 445, 446, 447, 448, 450, 451, 454, 456, 457, 458, 463, 464, 465, 466,
    467, 468, 469, 470, 471, 473, 474, 476, 477, 478, 479, 483, 484, 486, 487, 488, 489, 490, 493,
    494, 496, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The tail `k ≥ 2000`. -/
def H2 : Prop := ∀ k : ℕ, 2000 ≤ k → k % 500 ∈ ([377, 378, 379, 383, 384, 386, 387, 388, 389, 390, 391, 393, 394, 396, 397, 399, 405, 406, 407,
    408, 409, 411, 412, 413, 414, 416, 417, 418, 419, 423, 424, 425, 428, 429, 430, 431, 432, 433,
    434, 436, 437, 439, 443, 445, 446, 447, 448, 450, 451, 454, 456, 457, 458, 463, 464, 465, 466,
    467, 468, 469, 470, 471, 473, 474, 476, 477, 478, 479, 483, 484, 486, 487, 488, 489, 490, 493,
    494, 496, 497, 498, 499] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

theorem H1_holds : H1 := by
  intro k h1 h2 _
  obtain ⟨i, -, lo, zero⟩ := table (k - 69) (by omega)
  rw [show k - 69 + 69 = k by omega] at lo zero
  exact digit lo zero

theorem main : H1 → H2 → OMA.R_mo_183111_R1.H4 := by
  intro h1 h2 k hk hc
  by_cases hlt : k < 2000
  · exact h1 k hk hlt hc
  · exact h2 k (by omega) hc

end OMA.R_mo_183111_R1_H4_R1
