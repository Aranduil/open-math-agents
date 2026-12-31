import OMAReductions.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a078611.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a078611.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- H1 := ∀ p : ℕ, 900 < p → p ≤ 1200 → p % 4 = 3 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime
namespace OMA.Oa078611x21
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
  Nat.blt n 2 || (List.range 36).any fun d => Nat.blt 1 d && Nat.blt d n && Nat.beq (n % d) 0
lemma CP {n : ℕ} (h : cmp n = true) (hn : n.Prime) : False := by
  simp only [cmp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with h | ⟨d, -, ⟨h1, h2⟩, h3⟩
  · have := hn.two_le
    omega
  · rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero h3) with e | e <;> omega
/-- Row test: a bounded search for the witness. -/
def r (p : ℕ) : Bool :=
  p % 4 != 3 || cmp p || (List.range 90).any fun d =>
    Nat.blt (0) ((d + 1)) && Nat.blt ((d + 1)) (p) && pb (p - (d + 1)) && pb (p + (d + 1))

lemma T0 : ((List.range 300).all fun k => r (901 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 901 ≤ n) (h2 : n < 1201) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa078611x21

open OMA.Oa078611x21 in
theorem OMA.solution : OMA.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 h3 h4 h5
  have hr := T p (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hr
  rcases hr with (h | h) | ⟨d, -, ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩⟩
  · exact absurd h3 h
  · exact (CP h h4).elim
  · exact ⟨d + 1, c0, c1, L c2, L c3⟩
