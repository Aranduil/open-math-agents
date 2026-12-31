import OMAReductions.R_mse_4571438_R1_H2_R1_H2_R1

-- Step mse-4571438.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-4571438.R1.H2.R1.H2.R1
-- H1 := ∀ q : ℕ, 30150 < q → q ≤ 30450 → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂
namespace OMA.mse4571438x47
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
  Nat.blt n 2 || (List.range 176).any fun d => Nat.blt 1 d && Nat.blt d n && Nat.beq (n % d) 0
lemma CP {n : ℕ} (h : cmp n = true) (hn : n.Prime) : False := by
  simp only [cmp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with h | ⟨d, -, ⟨h1, h2⟩, h3⟩
  · have := hn.two_le
    omega
  · rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero h3) with e | e <;> omega
/-- Row test: a bounded search for the witness. -/
def r (q : ℕ) : Bool :=
  cmp q || (List.range 29).any fun d =>
    pb (d + 3) && ((d + 3)) != (2) && pb (q - 3 * (d + 2)) && ((q - 3 * (d + 2))) != (2) && Nat.beq (q) (3 * ((d + 3) - 1) + (q - 3 * (d + 2)))

lemma T0 : ((List.range 300).all fun k => r (30151 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 30151 ≤ n) (h2 : n < 30451) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.mse4571438x47

open OMA.mse4571438x47 in
theorem OMA.solution : OMA.R_mse_4571438_R1_H2_R1_H2_R1.H1 := by
  intro q h1 h2 h3
  have hr := T q (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hr
  rcases hr with h | ⟨d, -, ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩⟩
  · exact (CP h h3).elim
  · exact ⟨d + 3, q - 3 * (d + 2), L c0, c1, L c2, c3, c4⟩
