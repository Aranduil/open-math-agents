import Mathlib

/-!
# Lucy's Moonlight: prove that this machine finally halts

Source: https://wiki.bbchallenge.org/wiki/Lucy%27s_Moonlight
Credit: @sbkoth

Open problem: Lucy's Moonlight (`1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`) is a BB(6)
cryptid whose dynamics reduce (per Shawn Ligocki's macro-rule analysis on the bbchallenge wiki)
to iterating the transition `step` on pairs `(a, b) ∈ ℕ × ℕ` starting from `(0, 0)`.
Writing `b = 3k + r` with `r ∈ {0, 1, 2}`:
* `r = 0, a ≥ 1  ↦ (a - 1, 8k + 6)`
* `r = 1, a ≥ 2  ↦ (a - 2, 8k + 16)`
* `r = 2, a ≥ 2  ↦ (a - 2, 8k + 22)`
* `a = 0, r = 0  ↦ (2k, 8)`
* `a = 0, r ≠ 0  ↦ (0, 8k + 5)`
* `a = 1, r = 2  ↦ (2k + 4, 8)`
* `a = 1, r = 1  ↦ halt` (`none`)

Small-step sanity check: `(0, 0) ↦ (0, 8) ↦ (0, 21) ↦ (14, 8)`, matching `c₀ = 14`.
`main` states that the process eventually halts (`∃ n, run n = none`). (A proof of either
`main` or its negation resolves the problem.)
-/

namespace OMA.S_lucys_moonlight_bb6

/-- Single macro-step of Lucy's Moonlight on `(a, b)`; returns `none` on the halting rule
`(a = 1, b ≡ 1 mod 3)`. -/
def step (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let a := p.1
  let k := p.2 / 3
  let r := p.2 % 3
  match a, r with
  | 0, 0 => some (2 * k, 8)
  | 0, _ => some (0, 8 * k + 5)
  | 1, 0 => some (0, 8 * k + 6)
  | 1, 1 => none
  | 1, _ => some (2 * k + 4, 8)
  | a' + 2, 0 => some (a' + 1, 8 * k + 6)
  | a' + 2, 1 => some (a', 8 * k + 16)
  | a' + 2, _ => some (a', 8 * k + 22)

/-- State after `n` macro-steps starting from `(0, 0)`. -/
def run : ℕ → Option (ℕ × ℕ)
  | 0 => some (0, 0)
  | n + 1 => (run n).bind step

/-- Does Lucy's Moonlight eventually halt? (A proof of either this statement or its negation
resolves the problem.) -/
theorem main : ∃ n : ℕ, run n = none := by
  sorry

end OMA.S_lucys_moonlight_bb6
