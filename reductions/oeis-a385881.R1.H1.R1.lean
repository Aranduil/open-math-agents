import OMAReductions.R_oeis_a385881_R1
import Mathlib

/-!
# Central order from logarithmic moments on the absolute convergence side

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

H1 isolates the analytic continuation supplied by elliptic modularity
(as in constantterm/gln). H2 uses only the Dirichlet coefficients at s=2
and the Mordell-Weil ranks. Take the inner L-series before summing in j.
Interchanging the two sums would put the Dirichlet series at the centre
outside its range of absolute convergence. H3 justifies this order of
summation using Taylor expansion. H4 reads the rank test off the germ.
-/
namespace OMA.R_oeis_a385881_R1_H1_R1
open OMA.S_oeis_a385881 LSeries WeierstrassCurve

def H1 : Prop :=
  ∀ n : ℕ, 43 ≤ n → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (fun k => ((curve n).LFunction k : ℂ)) s (L s)

def H2 : Prop :=
  ∀ n : ℕ, 43 ≤ n →
    IsLeast {m : ℕ | (∑' j : ℕ, LSeries
      (logMul^[j+m] (fun k => ((curve n).LFunction k : ℂ))) 2 / (j.factorial : ℂ)) ≠ 0}
      (algebraicRank n)

def H3 : Prop :=
  ∀ (a : ℕ → ℂ) (L : ℂ → ℂ), Differentiable ℂ L →
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum a s (L s)) →
    ∀ m : ℕ, HasSum
      (fun j : ℕ => LSeries (logMul^[j+m] a) 2 / (j.factorial : ℂ))
      ((-1 : ℂ)^m * iteratedDeriv m L 1)

def H4 : Prop :=
  ∀ (L : ℂ → ℂ) (c : ℕ → ℂ) (r : ℕ), AnalyticAt ℂ L 1 →
    (∀ m : ℕ, c m = (-1 : ℂ)^m * iteratedDeriv m L 1) →
    IsLeast {m : ℕ | c m ≠ 0} r → meromorphicOrderAt L 1 = r

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a385881_R1.H1 := by
  intro continuation moments taylor order n hn
  obtain ⟨L,hL,h⟩ := continuation n hn
  let a : ℕ → ℂ := fun k => ((curve n).LFunction k : ℂ)
  refine ⟨L, fun z => (hL.analyticAt z).meromorphicAt,
    fun s hs => (h s hs).LSeries_eq.symm, ?_⟩
  exact order L (fun m => ∑' j : ℕ, LSeries (logMul^[j+m] a) 2 / (j.factorial : ℂ))
    _ (hL.analyticAt 1) (fun m => (taylor a L hL h m).tsum_eq) (moments n hn)

end OMA.R_oeis_a385881_R1_H1_R1
