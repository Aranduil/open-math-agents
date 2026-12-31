import OMAReductions.R_mo_421848_R1
import Mathlib

/-!
# Counting prime ideals from the weighted mean of the permutation character

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
https://mathoverflow.net/questions/421848
For the analytic input we use only degree-one places. Their number over
a rational prime is the fixed point count in a transitive permutation
representation away from ramification. H1 is the weighted mean of this
count, allowing linear combinations with the trivial character. It is
the weight-zero case of the prime mean argument in constantterm/gln.
H2 removes the weights and gives room for the contribution of all
higher residual degrees, bounded separately in H3.
-/

open NumberField IsDedekindDomain Filter Real Finset
open OMA.R_mo_421848_R1 (bounded_lifts norm_fibres)
open scoped Classical Topology
namespace OMA.R_mo_421848_R1_H1_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r b len : ℝ), 0 ≤ len →
    Tendsto (fun P : ℝ =>
      ∑ p ∈ (Nat.primesLE ⌊exp (P+len)⌋₊).filter
        (fun p : ℕ => P ≤ log p ∧ log p < P+len),
        log (p : ℕ) / p * (r * ({v : HeightOneSpectrum (𝓞 K) |
          Ideal.absNorm v.asIdeal = p}.ncard : ℝ) + b)) atTop (𝓝 (len * (r+b)))

def H2 : Prop :=
  ∀ (a : ℕ → ℝ) (m B : ℝ), m < 0 → 0 ≤ B → (∀ p : ℕ, p.Prime → a p ≤ B) →
    (∀ b len : ℝ, 0 ≤ len →
      Tendsto (fun P : ℝ =>
        ∑ p ∈ (Nat.primesLE ⌊exp (P+len)⌋₊).filter
          (fun p : ℕ => P ≤ log p ∧ log p < P+len),
          log (p : ℕ) / p * (a p + b)) atTop (𝓝 (len * (m+b)))) →
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ X.primesLE, a p) + √(X+1) * B ≤ 0

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : ℕ),
    ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ X}.ncard : ℝ) ≤
      (∑ p ∈ X.primesLE, ({v : HeightOneSpectrum (𝓞 K) |
        Ideal.absNorm v.asIdeal = p}.ncard : ℝ)) + √(X+1) * Module.finrank ℚ K

theorem main : H1 → H2 → H3 → OMA.R_mo_421848_R1.H1 := by
  intro weights deweight tail K _ _
  let a := fun p : ℕ => ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = p}.ncard : ℝ)
  let A := fun X : ℕ => ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ X}.ncard : ℝ)
  let d : ℝ := Module.finrank ℚ K
  have dn : 0 ≤ d := Nat.cast_nonneg _
  have nn (p) : 0 ≤ a p := Nat.cast_nonneg _
  have le (p : ℕ) (hp : p.Prime) : a p ≤ d := by
    obtain ⟨f,c⟩ := bounded_lifts K p hp
    apply Nat.cast_le.mpr
    exact (Set.ncard_le_ncard (fun w hw => by
      change Ideal.absNorm w.asIdeal = p at hw
      change (p : 𝓞 K) ∈ w.asIdeal
      rw [← hw]
      exact Ideal.absNorm_mem _) f).trans c
  have lower (X : ℕ) : (∑ p ∈ X.primesLE, a p) ≤ A X := by
    dsimp [a,A]
    exact_mod_cast norm_fibres K X X.primesLE (fun p h => (Nat.mem_primesLE.mp h).1)
  have upper (X : ℕ) : A X ≤ (∑ p ∈ X.primesLE, a p) + √(X+1) * d := tail K X
  have key (r t : ℝ) (neg : r+t < 0) (bound : ∀ p : ℕ, p.Prime → r * a p + t ≤ d+1) :
      ∀ᶠ X : ℕ in atTop, r * (∑ p ∈ X.primesLE, a p) +
        Nat.primeCounting X * t + √(X+1) * (d+1) ≤ 0 := by
    have w (b len : ℝ) (h : 0 ≤ len) := weights K r (t+b) len h
    have k := deweight (fun p => r*a p+t) (r+t) (d+1) neg (by linarith) bound
      (fun b len h => by simpa only [a,add_assoc] using w b len h)
    simpa only [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,
      Nat.primesLE_card_eq_primeCounting] using k
  apply Metric.tendsto_nhds.mpr
  intro ε ε0
  filter_upwards [key 1 (-(1+ε/2)) (by linarith) (fun p h => by linarith [le p h]),
    key (-1) (1-ε/2) (by linarith) (fun p _ => by linarith [nn p]),
    Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with X hi lo p
  have pos : (0 : ℝ) < Nat.primeCounting X := by exact_mod_cast p
  have err := mul_pos pos ε0
  have room : 0 ≤ √(X+1) * (d+1) := by positivity
  change dist (A X / (Nat.primeCounting X : ℝ)) 1 < ε
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor
  · linarith [lower X]
  · linarith [upper X,Real.sqrt_nonneg ((X:ℝ)+1)]

end OMA.R_mo_421848_R1_H1_R1
