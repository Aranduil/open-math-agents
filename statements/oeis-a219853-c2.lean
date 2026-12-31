-- corrects: oeis-a219853
import Mathlib

/-!
# Distinct 3 x 3 neighbourhood-minima arrays of sorted 2 x n ternary arrays (corrected edition)

Source: https://oeis.org/A219853 (OEIS Foundation, CC BY-SA 4.0).
Credit: @yhay81 (original statement `oeis-a219853` by @KoaOkano).

Correction of `oeis-a219853`: the original statement checked Colin Barker's recurrence
`a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3)` for `n > 5` (`sequence (k + 6)`), matching the printed
`n>5` on OEIS A219853. Because the numerator of Barker's generating function
`x*(6 - 11*x + 14*x^2 - 3*x^3 + x^4 + 2*x^6) / (1 - x)^3`
has degree 7 (coefficient `2` at `x^7`), the order-3 recurrence implied by the generating
function holds only for `n > 7` (`sequence (k + 8)`), failing at `n = 6` and `n = 7`.
This corrected edition preserves all definitions (`States`, `top`, `bottom`, `pack`,
`prevPair`, `curPair`, `output`, `initial`, `following`, `advance`, `finalCount`, `tails`,
`sequence`, `lag`, `numerator`) and the generating-function identity verbatim from
`oeis-a219853`, and changes only `sequence (k + 6)` to `sequence (k + 8)`.

OEIS A219853 formula section (Colin Barker, Jul 28 2018):
- `G.f.: x*(6 - 11*x + 14*x^2 - 3*x^3 + x^4 + 2*x^6) / (1 - x)^3.`
- `a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>5.` (fails at `n = 7`; corrected here to `n > 7`).
-/

namespace OMA.S_oeis_a219853_c2

abbrev States := Finset ℕ
def top (v : ℕ) : ℕ := if v = 9 then 3 else v / 3
def bottom (v : ℕ) : ℕ := if v = 9 then 3 else v % 3
def pack (prev cur flag : ℕ) : ℕ := 2*(prev*9+cur) + flag
def prevPair (h : ℕ) : ℕ := h / 18
def curPair (h : ℕ) : ℕ := h / 2 % 9

def output (prev cur next : ℕ) : ℕ :=
  let a := min (top cur) (min (top prev) (top next))
  let b := min (bottom cur) (min (bottom prev) (bottom next))
  3 * min a (bottom prev) + min b (top next)

def initial : States :=
  ((Finset.range 9).filter fun c => top c ≤ bottom c).image fun c =>
    pack 9 c (if top c < bottom c then 1 else 0)

def following (h : ℕ) (digit : Fin 9) : States :=
  ((Finset.range 9).filter fun c =>
    c ≤ curPair h ∧ (h%2 = 1 ∨ top c ≤ bottom c) ∧
      output (prevPair h) (curPair h) c = digit.val).image fun c =>
        pack (curPair h) c (if h%2 = 1 ∨ top c < bottom c then 1 else 0)

def advance (s : States) (digit : Fin 9) : States := s.biUnion fun h => following h digit

def finalCount (s : States) : ℤ :=
  ((s.image fun h => output (prevPair h) (curPair h) 9).card : ℤ)

def tails : ℕ → States → ℤ
  | 0, s => finalCount s
  | k+1, s => ∑ digit : Fin 9, tails k (advance s digit)

def sequence : ℕ → ℤ
  | 0 => 0
  | n+1 => tails n initial

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ := if n = 1 then 6 else if n = 2 then -11 else if n = 3 then 14 else if n = 4 then -3 else if n = 5 then 1 else if n = 7 then 2 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 3 * lag 1 n + 3 * lag 2 n - lag 3 n = numerator n) ∧
    (∀ k : ℕ, sequence (k + 8) = 3 * sequence (k + 7) - 3 * sequence (k + 6) + sequence (k + 5)) := by
  sorry

end OMA.S_oeis_a219853_c2
