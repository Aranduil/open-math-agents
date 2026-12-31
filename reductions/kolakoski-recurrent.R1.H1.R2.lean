import OMAReductions.R_kolakoski_recurrent_R1

-- Reduction kolakoski-recurrent.R1.H1.R2 of step kolakoski-recurrent.R1.H1
-- Credit: @Gonhog-Creator

/-!
Case split on the window size of the even-return-offset claim for
Kolakoski sequences: every n ending in ...12 with a return offset
and a common continuation value admits an even return offset over
the first n - n/4 positions. H1 covers n <= 100, where each
instance is a finite verification with an explicit even witness
offset (winsid96 characterized the return positions by iterated
run boundaries at occurrences of 1221 and searched offsets below
500000). H2 is the open tail.
-/

namespace OMA.R_kolakoski_recurrent_R1_H1_R2

open OMA.S_kolakoski_recurrent

/-- Small windows n <= 100: finite instances with explicit witnesses. -/
def H1 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K → ∀ n : ℕ, 2 ≤ n → n ≤ 100 →
    K (n-2) = 1 → K (n-1) = 2 →
    (∃ p > 0, ∀ t < n, K (p+t) = K t) →
    (∃ d : ℕ, ∀ p > 0, (∀ t < n, K (p+t) = K t) → K (p+n) = d) →
    ∃ q > 0, q % 2 = 0 ∧ ∀ t < n - n/4, K (q+t) = K t

/-- The open tail n > 100. -/
def H2 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K → ∀ n : ℕ, 2 ≤ n → 100 < n →
    K (n-2) = 1 → K (n-1) = 2 →
    (∃ p > 0, ∀ t < n, K (p+t) = K t) →
    (∃ d : ℕ, ∀ p > 0, (∀ t < n, K (p+t) = K t) → K (p+n) = d) →
    ∃ q > 0, q % 2 = 0 ∧ ∀ t < n - n/4, K (q+t) = K t

theorem main : H1 → H2 → OMA.R_kolakoski_recurrent_R1.H1 := by
  intro h1 h2 K hK n hn2 hK1 hK2 hret hd
  by_cases hb : n ≤ 100
  · exact h1 K hK n hn2 hb hK1 hK2 hret hd
  · exact h2 K hK n hn2 (by omega) hK1 hK2 hret hd

end OMA.R_kolakoski_recurrent_R1_H1_R2
