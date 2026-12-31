import OMAReductions.R_oeis_a069003_R2_H1_R1_H4_R1_H2_R1

-- Step oeis-a069003.R2.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a069003.R2.H1.R1.H4.R1.H2.R1
-- H1 := ∀ n : ℕ, 1750 < n → n ≤ 2050 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)
namespace OMA.Oa069003s28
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
/-- A sound primality test; it finds the primes below 4210704. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 2051 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Row test: a bounded search for the witness. -/
def r (n : ℕ) : Bool :=
  (List.range 72).any fun j =>
    pb (n ^ 2 + (j) ^ 2)

lemma T0 : ((List.range 300).all fun k => r (1751 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 1751 ≤ n) (h2 : n < 2051) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa069003s28

open OMA.Oa069003s28 in
theorem OMA.solution : OMA.R_oeis_a069003_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n h1 h2
  have hr := T n (by omega) (by omega)
  simp only [r, List.any_eq_true] at hr
  obtain ⟨j, -, c0⟩ := hr
  exact ⟨j, L c0⟩
