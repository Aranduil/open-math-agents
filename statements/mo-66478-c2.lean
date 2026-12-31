-- corrects: mo-66478
import Mathlib

/-!
# Powers of maps on finite sets: idempotent count, bounds, and eventual periodicity

The previous edition `mo-66478` only listed eight small hardcoded counts (`n ≤ 4`, `m ≤ 3`)
for the number of `m`-th powers in the transformation monoid `Fin n → Fin n`.

Here we formalize the general structural and enumerative results for all `n` and `m ≥ 1`
discussed in the question and its MathOverflow answer:
1. Exact idempotent count: the number of idempotent maps `f : Fin n → Fin n` (`f ∘ f = f`)
   equals `∑_{k=0}^n C(n, k) k^{n - k}`.
2. Universal bounds: for every `n` and every `m ≥ 1`, every idempotent map is an `m`-th power,
   so `∑_{k=0}^n C(n, k) k^{n - k} ≤ |Im(f ↦ f^[m])| ≤ n^n`, with equality `|Im| = n^n` at `m = 1`.
3. Divisibility monotonicity: if `m₁ ∣ m₂`, then every `m₂`-th power is an `m₁`-th power.
4. Eventual periodicity: letting `L_n = lcm(1, 2, ..., n)`, for every `m ≥ n` with `1 ≤ m`,
   every map satisfies `f^[m + L_n] = f^[m]`, hence `|Im(f ↦ f^[m + L_n])| = |Im(f ↦ f^[m])|`.
5. Exact attainment of the idempotent lower bound: whenever `m ≥ n`, `1 ≤ m`, and `L_n ∣ m`,
   the `m`-th powers are precisely the idempotent maps, so
   `|Im(f ↦ f^[m])| = ∑_{k=0}^n C(n, k) k^{n - k}`.
6. Permutations as `m`-th powers: whenever `1 ≤ m` and `Nat.Coprime m L_n`, every bijection
   on `Fin n` is an `m`-th power, so `n! ≤ |Im(f ↦ f^[m])|`.

Source: https://mathoverflow.net/questions/66478
-/

namespace OMA.S_mo_66478_c2

/-- The finite set of `m`-th compositional powers in `Fin n → Fin n`. -/
def powerImage (n m : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.image (fun f : Fin n → Fin n => f^[m])

/-- The number of idempotent self-maps on an `n`-element set: `∑_{k=0}^n C(n, k) k^{n - k}`. -/
def idemCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * k ^ (n - k)

/-- The least common multiple `L_n = lcm(1, 2, ..., n)`. -/
def periodLcm (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

theorem main :
    (∀ n : ℕ,
      (Finset.univ.filter (fun f : Fin n → Fin n => f ∘ f = f)).card = idemCount n) ∧
    (∀ n m : ℕ, 1 ≤ m →
      idemCount n ≤ (powerImage n m).card ∧ (powerImage n m).card ≤ n ^ n) ∧
    (∀ n : ℕ, (powerImage n 1).card = n ^ n) ∧
    (∀ n m₁ m₂ : ℕ, m₁ ∣ m₂ → powerImage n m₂ ⊆ powerImage n m₁) ∧
    (∀ n m : ℕ, n ≤ m → 1 ≤ m →
      (∀ f : Fin n → Fin n, f^[m + periodLcm n] = f^[m]) ∧
      (powerImage n (m + periodLcm n)).card = (powerImage n m).card) ∧
    (∀ n m : ℕ, n ≤ m → 1 ≤ m → periodLcm n ∣ m →
      (powerImage n m).card = idemCount n) ∧
    (∀ n m : ℕ, 1 ≤ m → Nat.Coprime m (periodLcm n) →
      n.factorial ≤ (powerImage n m).card) := by
  sorry

end OMA.S_mo_66478_c2
