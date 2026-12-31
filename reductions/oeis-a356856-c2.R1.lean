import OMAStatements.S_oeis_a356856_c2

/-!
# A356856: the density splits into Artin's constant plus a remainder

`p` qualifies when its least positive primitive root `g(p)` (A001918) divides `p - 1`.
The primes with `g(p) = 2` are exactly the primes above 2 having 2 as a primitive root, and
they all qualify, because `2 ∣ p - 1` for every odd `p`.  So the density under question is

    δ = (density of primes with 2 as a primitive root) + (density of the other qualifying primes),

and this file makes each summand a hypothesis:

* `H1` is the quantitative Artin conjecture for the base 2: the proportion of primes up to `x`
  having 2 as a primitive root converges, to a limit within `0.002` of `0.374`.  The expected
  limit is Artin's constant `A = ∏_q (1 - 1/(q(q-1))) = 0.3739558…`, which is `4.4·10⁻⁵` away
  from `0.374`.  This half is known under GRH (Hooley).
* `H2` is the new content: the qualifying primes for which 2 is *not* a primitive root also have
  a density, within `0.002` of `0.174`.

The glue adds the two limits and checks `|0.374 + 0.174 - 0.548| = 0` with room to spare:
`0.002 + 0.002 = 0.004 < 0.005`.  It also proves the one arithmetic step the split needs, that
2 being a primitive root of `p > 2` makes `2` the *least* one — the only smaller candidate is
`1`, whose order is `1 ≠ p - 1` — and that `2 ∣ p - 1`.

## Numerics

Counting least primitive roots by a smallest-prime-factor sieve up to `2·10⁷` (1270606 odd
primes, 696456 qualifying):

| `x` | `10⁵` | `10⁶` | `5·10⁶` | `10⁷` | `2·10⁷` |
|---|---|---|---|---|---|
| density | 0.550193 | 0.549179 | 0.548483 | 0.548075 | 0.548129 |

so `0.548` is well inside the target's tolerance.  The contribution of each value of `g`:

| `g` | share of primes | of those, `g ∣ p-1` | contribution |
|---|---|---|---|
| 2 | 0.374099 | 1.000000 | 0.374099 |
| 3 | 0.226636 | 0.459372 | 0.104110 |
| 5 | 0.139129 | 0.000000 | 0 |
| 6 | 0.056018 | 0.731037 | 0.040951 |
| 7 | 0.068729 | 0.194499 | 0.013368 |
| 10 | 0.022932 | 0.326080 | 0.007478 |
| 11 | 0.037303 | 0.113781 | 0.004244 |
| 13 | 0.023130 | 0.000000 | 0 |

The `g = 2` share `0.374099` matches Artin's constant, which is why `H1` carries the main term.

## Why whole columns of that table vanish

A primitive root is a quadratic non-residue, and `g ∣ p - 1` forces residue conditions on `p`,
so quadratic reciprocity kills many `g` outright.  Three cases, all elementary:

* `g = q` an odd prime with `q ≡ 1 (mod 4)`.  Then `q ∣ p - 1` gives `p ≡ 1 (mod q)`, so
  `(q|p) = (p|q) = 1` and `q` is a residue.  This empties `g = 5, 13, 17, 29, 37, …`.
* `g` squarefree with `g ≡ 1 (mod 4)`.  For each prime `q ∣ g` we get `p ≡ 1 (mod q)`, and
  `(g|p) = ∏ (q|p)` evaluates to `+1` whether `p ≡ 1` or `3 (mod 4)`, the sign in the `3` case
  being `(-1)^(Σ (q-1)/2)`, which is `+1` exactly because `g ≡ 1 (mod 4)`.
* `4 ∣ g`.  Then `p ≡ 1 (mod 4)`, so `(q|p) = (p|q) = 1` for every odd prime `q ∣ g`, and
  `(2|p) = 1` as well once `8 ∣ g`; either way `(g|p) = +1`.

What survives is `g ≡ 2, 3 (mod 4)`, and for `g ≡ 3 (mod 4)` only with `p ≡ 3 (mod 4)`.  Both
predictions were checked against all 696456 qualifying primes below `2·10⁷`: no exceptions.
-/

namespace OMA.R_oeis_a356856_c2_R1

open OMA.S_oeis_a356856_c2 Filter Topology

/-- `2` is a primitive root of the prime `p > 2`, i.e. `A001918 p = 2`. -/
private def Art (p : ℕ) : Prop := 2 < p ∧ orderOf ((2 : ℕ) : ZMod p) = p - 1

open Classical in
/-- The proportion of primes up to `x` having `2` as a primitive root. -/
private noncomputable def artProp (x : ℕ) : ℝ :=
  let primes := (Finset.range (x + 1)).filter Nat.Prime
  ((primes.filter Art).card : ℝ) / (primes.card : ℝ)

open Classical in
/-- The proportion of primes up to `x` that qualify without having `2` as a primitive root. -/
private noncomputable def restProp (x : ℕ) : ℝ :=
  let primes := (Finset.range (x + 1)).filter Nat.Prime
  ((primes.filter (fun p => qualifies p ∧ ¬ Art p)).card : ℝ) / (primes.card : ℝ)

/-- Quantitative Artin for the base `2`: the density exists and is Artin's constant. -/
def H1 : Prop := ∃ δ : ℝ, |δ - 0.374| < 0.002 ∧ Tendsto artProp atTop (nhds δ)

/-- The remaining qualifying primes have a density too. -/
def H2 : Prop := ∃ δ : ℝ, |δ - 0.174| < 0.002 ∧ Tendsto restProp atTop (nhds δ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356856_c2.main := by
  classical
  rintro ⟨d₁, hd₁, ht₁⟩ ⟨d₂, hd₂, ht₂⟩
  have hart : ∀ p : ℕ, p.Prime → Art p → qualifies p := by
    rintro p hp ⟨hp2, hord⟩
    refine ⟨2, ⟨⟨by norm_num, hord⟩, ?_⟩, ?_⟩
    · rintro h ⟨hh0, hh⟩
      rcases Nat.lt_or_ge h 2 with hlt | hge
      · interval_cases h
        · rw [Nat.cast_one, orderOf_one] at hh
          omega
      · exact hge
    · obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨k, by omega⟩
  have hsplit : ∀ x : ℕ, proportion x = artProp x + restProp x := by
    intro x
    show ((((Finset.range (x + 1)).filter Nat.Prime).filter qualifies).card : ℝ)
        / ((((Finset.range (x + 1)).filter Nat.Prime)).card : ℝ) = _
    rw [artProp, restProp, ← add_div, ← Nat.cast_add]
    congr 1
    have e₁ : (((Finset.range (x + 1)).filter Nat.Prime).filter qualifies).filter Art
        = ((Finset.range (x + 1)).filter Nat.Prime).filter Art := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨fun h => h.2, fun h => ⟨hart p hp.2 h, h⟩⟩
    have e₂ : (((Finset.range (x + 1)).filter Nat.Prime).filter qualifies).filter
          (fun p => ¬ Art p)
        = ((Finset.range (x + 1)).filter Nat.Prime).filter (fun p => qualifies p ∧ ¬ Art p) :=
      Finset.filter_filter _ _ _
    rw [← e₁, ← e₂]
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := ((Finset.range (x + 1)).filter Nat.Prime).filter qualifies) Art).symm
  refine ⟨d₁ + d₂, ?_, (ht₁.add ht₂).congr fun x => (hsplit x).symm⟩
  rw [abs_lt] at hd₁ hd₂ ⊢
  constructor <;> [linarith [hd₁.1, hd₂.1]; linarith [hd₁.2, hd₂.2]]

end OMA.R_oeis_a356856_c2_R1
