import OMAStatements.S_song_golomb_cyclic_hadamard_periods

-- Source: H.-Y. Song and S. W. Golomb, IEEE Trans. Inform. Theory 40 (1994), 1266–1268.
-- Formal problem statement by @cenyejinxi. Reduction by Justin Dehorty with Codex.
/-!
The first step is a necessary arithmetic test on a factorization v = w*m.
A common-power multiplier fixes the rows modulo w and has cycles of length
d off zero modulo the prime m. In Number Rosette terms this separates the
two component orbits. A row with L marked positions has 2L-m = 2d*x ± 1.
The first step bounds the sum B of the squares of these integers x.
When the spacing is large, the nonzero correlations of x must all vanish,
so B is itself a square. For example, (w,m,d) = (1511,12073,503) would
require a square equal to 18. The second step retains the cases passing
this test at every such factorization. The full classification remains open.
-/
namespace OMA.R_song_golomb_cyclic_hadamard_periods_R1
open OMA.S_song_golomb_cyclic_hadamard_periods

def H1 : Prop :=
  ∀ n v : ℕ, 0 < n → v = 4 * n - 1 →
    (∃ D : Finset (ZMod v), IsCyclicDifferenceSet v (2*n-1) (n-1) D) →
    ∀ w m d h t : ℕ, 0 < w → m.Prime → w.Coprime m → v = w*m →
      0 < d → m = 2*d*h+1 → t.Coprime v → t % w = 1 % w →
      orderOf (t : ZMod m) = d →
      (∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, t % v = p^f % v) →
      ∃ B : ℤ, 0 ≤ B ∧
        ((2*(d:ℤ))^2-4*d)*B ≤ ((w:ℤ)-1)*((m:ℤ)-1) ∧
        ((w:ℤ)-1)*((m:ℤ)-1) ≤ ((2*(d:ℤ))^2+4*d)*B ∧
        ((2*(d:ℤ))^2 ≤ 4*d*B+(w:ℤ)+m ∨ ∃ z : ℤ, |2*(d:ℤ)*z+1| ≤ (w:ℤ) ∧ B = z^2)

def H2 : Prop :=
  ∀ n v : ℕ, 0 < n → v = 4 * n - 1 →
    (∃ D : Finset (ZMod v), IsCyclicDifferenceSet v (2*n-1) (n-1) D) →
    (∀ w m d h t : ℕ, 0 < w → m.Prime → w.Coprime m → v = w*m →
      0 < d → m = 2*d*h+1 → t.Coprime v → t % w = 1 % w →
      orderOf (t : ZMod m) = d →
      (∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, t % v = p^f % v) →
      ∃ B : ℤ, 0 ≤ B ∧
        ((2*(d:ℤ))^2-4*d)*B ≤ ((w:ℤ)-1)*((m:ℤ)-1) ∧
        ((w:ℤ)-1)*((m:ℤ)-1) ≤ ((2*(d:ℤ))^2+4*d)*B ∧
        ((2*(d:ℤ))^2 ≤ 4*d*B+(w:ℤ)+m ∨ ∃ z : ℤ, |2*(d:ℤ)*z+1| ≤ (w:ℤ) ∧ B = z^2)) →
    v.Prime ∨ (∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ v = p*(p+2)) ∨
      (∃ t : ℕ, 0 < t ∧ v = 2^t-1)

theorem main : H1 → H2 → type_of% @OMA.S_song_golomb_cyclic_hadamard_periods.main := by
  intro filterStep remaining n v hn hv ex
  exact remaining n v hn hv ex (filterStep n v hn hv ex)

end OMA.R_song_golomb_cyclic_hadamard_periods_R1
