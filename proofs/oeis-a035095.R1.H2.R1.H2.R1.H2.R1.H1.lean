import OMAReductions.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a035095.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a035095.R1.H2.R1.H2.R1.H2.R1
-- H1 := ∀ q : ℕ, 154 < q → q ≤ 454 → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime
namespace OMA.Oa035095x9
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
/-- A sound compositeness test: `n < 2`, or a divisor `d` with `1 < d < n`. -/
def cmp (n : ℕ) : Bool :=
  Nat.blt n 2 || (List.range 23).any fun d => Nat.blt 1 d && Nat.blt d n && Nat.beq (n % d) 0
lemma CP {n : ℕ} (h : cmp n = true) (hn : n.Prime) : False := by
  simp only [cmp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with h | ⟨d, -, ⟨h1, h2⟩, h3⟩
  · have := hn.two_le
    omega
  · rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero h3) with e | e <;> omega
/-- Row test: a bounded search for the witness. -/
def r (q : ℕ) : Bool :=
  cmp q || q % 3 != 2 || (List.range 25).any fun d =>
    Nat.ble (6) ((d + 6)) && Nat.ble ((d + 6)) (q) && pb ((d + 6)*q+1)

lemma T0 : ((List.range 300).all fun k => r (155 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 155 ≤ n) (h2 : n < 455) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa035095x9

open OMA.Oa035095x9 in
theorem OMA.solution : OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q h1 h2 h3 h4 h5
  have hr := T q (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hr
  rcases hr with (h | h) | ⟨d, -, ⟨⟨c0, c1⟩, c2⟩⟩
  · exact (CP h h3).elim
  · exact absurd h4 h
  · exact ⟨d + 6, c0, c1, L c2⟩
