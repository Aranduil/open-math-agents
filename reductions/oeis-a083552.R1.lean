import OMAStatements.S_oeis_a083552

/-!
# A083552: consecutive gaps in ratio `m`

`a(n) = lcm(d_n, d_{n+1}) / gcd(d_n, d_{n+1})`, where `d_n = p_{n+1} - p_n`.  If
`d_{n+1} = m · d_n`, then `lcm = m · d_n` and `gcd = d_n`, so `a(n) = m`.  So it
suffices that, for every `m ≥ 1`, infinitely often the next prime gap is exactly
`m` times the previous one.  The two cases are of a different nature:

* `H1`: `m = 1`.  Infinitely many pairs of equal consecutive gaps, i.e.
  infinitely many runs of three consecutive primes in arithmetic progression
  (CPAP-3).
* `H2`: `m ≥ 2`.  Infinitely many consecutive gaps in ratio exactly `m`.

The glue proves the lcm/gcd computation.  It uses that gaps are positive, since
the primes are strictly increasing.  Both cases are open.  Even a single `m`
needs exact control of two consecutive prime gaps at once.
-/

namespace OMA.R_oeis_a083552_R1

open OMA.S_oeis_a083552

private theorem d_pos (n : ℕ) (hn : 1 ≤ n) : 0 < d n := by
  unfold d
  have := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOf_prime) (show n - 1 < n by omega)
  omega

private theorem a_of_ratio (n m : ℕ) (hn : 1 ≤ n) (h : d (n + 1) = m * d n) :
    a n = m := by
  unfold a
  rw [h]
  have hd := d_pos n hn
  have hl : Nat.lcm (d n) (m * d n) = m * d n :=
    Nat.lcm_eq_right (Dvd.intro_left m rfl)
  have hg : Nat.gcd (d n) (m * d n) = d n :=
    Nat.gcd_eq_left (Dvd.intro_left m rfl)
  rw [hl, hg, Nat.mul_div_cancel _ hd]

/-- Equal consecutive gaps infinitely often (CPAP-3). -/
def H1 : Prop := {n : ℕ | 1 ≤ n ∧ d (n + 1) = d n}.Infinite

/-- Consecutive gaps in ratio `m ≥ 2` infinitely often. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → {n : ℕ | 1 ≤ n ∧ d (n + 1) = m * d n}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083552.main := by
  intro h1 h2 m hm
  have key : ∀ S : Set ℕ, S.Infinite → (∀ n ∈ S, 1 ≤ n ∧ a n = m) →
      {n : ℕ | 1 ≤ n ∧ a n = m}.Infinite :=
    fun S hS hsub => hS.mono fun n hn => hsub n hn
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · have hm1 : m = 1 := by omega
    refine key _ h1 fun n hn => ⟨hn.1, ?_⟩
    apply a_of_ratio n m hn.1
    rw [hm1, one_mul]
    exact hn.2
  · exact key _ (h2 m hge) fun n hn => ⟨hn.1, a_of_ratio n m hn.1 hn.2⟩

end OMA.R_oeis_a083552_R1
