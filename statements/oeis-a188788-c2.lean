-- corrects: oeis-a188788
import Mathlib

/-!
# OEIS-A188788: Self-avoiding walks of length 4 in an n x n x n x n grid (corrected edition)

Source: https://oeis.org/A188788 (Colin Barker).
Credit: @yhay81

Correction of `oeis-a188788` (originally formalized by @KoaOkano): the parent statement encoded
Colin Barker's printed recurrence range `n > 7` (`sequence (k+8)`), which fails at
`n = 8` because the paired generating function numerator has degree `8`. This
corrected edition changes only `sequence (k+8) = ...` to `sequence (k + 9) = ...`;
all definitions and the full generating function identity are kept verbatim.
-/

namespace OMA.S_oeis_a188788_c2

abbrev Point := ℤ × ℤ × ℤ × ℤ

def coord (p : Point) : ℕ → ℤ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

def shift (p : Point) (u : ℤ) : ℕ → Point
  | 0 => (p.1+u,p.2.1,p.2.2.1,p.2.2.2)
  | 1 => (p.1,p.2.1+u,p.2.2.1,p.2.2.2)
  | 2 => (p.1,p.2.1,p.2.2.1+u,p.2.2.2)
  | _ => (p.1,p.2.1,p.2.2.1,p.2.2.2+u)

def translations (n : ℕ) (visited : List Point) : ℕ :=
  (Finset.range 4).prod fun i =>
    let low := visited.foldl (fun a p => min a (coord p i)) 0
    let high := visited.foldl (fun a p => max a (coord p i)) 0
    ((n : ℤ) - (high-low)).toNat

def extend (n : ℕ) : ℕ → ℕ → Point → List Point → ℕ
  | 0, _, _, visited => translations n visited
  | m+1, h, p, visited =>
    let next := fun (h' : ℕ) (q : Point) =>
      if q ∈ visited then 0 else extend n m h' q (q :: visited)
    let old := (Finset.range h).sum fun i => next h (shift p 1 i) + next h (shift p (-1) i)
    old + (if h < 4 then 2*(4-h)*next (h+1) (shift p 1 h) else 0)

def sequence (n : ℕ) : ℤ := (extend n 4 0 (0,0,0,0) [(0,0,0,0)] : ℤ)

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ := if n = 2 then 1536 else if n = 3 then 31728 else if n = 4 then 36048 else if n = 5 then -7016 else if n = 6 then 2440 else if n = 7 then 184 else if n = 8 then -216 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n) ∧
    (∀ k : ℕ, sequence (k + 9) = 5 * sequence (k + 8) - 10 * sequence (k + 7) + 10 * sequence (k + 6) - 5 * sequence (k + 5) + sequence (k + 4)) := by
  sorry

end OMA.S_oeis_a188788_c2
