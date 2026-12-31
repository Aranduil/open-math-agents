import OMAStatements.S_oeis_a380414

/-!
At level 1500 the finite transition on inputs from zero through one million
coalesces at level 86. The remaining infinite obligation is a bound on the
suffix before any of the first 1500 terms are applied. The bound is a
sufficient condition; finite computations alone do not establish it.
-/
namespace OMA.R_oeis_a380414_R2
open OMA.S_oeis_a380414

/-- Propagate the shared checkpoint through the 86 outermost totients. -/
def H1 : Prop :=
  (List.range' 0 86).foldr (fun k t => (q k + t).totient) 2400 = 4

/-- The finite depths below the cut, including the claimed stabilization window. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n < 1500 →
  a n ∈ ({1, 2, 4, 6, 8} : Finset ℕ) ∧ (1110 ≤ n → a n = 4)

/-- All bounded inputs arrive at the same checkpoint after 1414 transitions. -/
def H3 : Prop := ∀ t : ℕ, t ≤ 1000000 →
  (List.range' 86 1414).foldr (fun k x => (q k + x).totient) t = 2400

/-- A uniform estimate on the inner tail, independent of the terminal depth. -/
def H4 : Prop := ∀ n : ℕ, 1500 ≤ n → inner n (n-1500) ≤ 1000000

theorem peel (n b len : ℕ) (h : b + len ≤ n) :
    inner n (n-b) = (List.range' b len).foldr (fun k t => (q k + t).totient)
      (inner n (n-(b+len))) := by
  induction len generalizing b with
  | zero => simp
  | succ k ih =>
    have hstep : n-b = (n-(b+1))+1 := by omega
    have hindex : n-((n-(b+1))+1) = b := by omega
    have hsum : b + (k+1) = (b+1)+k := by omega
    conv_lhs => rw [hstep, OMA.S_oeis_a380414.inner, hindex]
    rw [List.range'_succ, List.foldr_cons, hsum, ← ih (b+1) (by omega)]


/-- The extra factor of two is needed only for even arguments. -/
theorem inverse_bound (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    by_cases hpa : p ∣ a
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpa, mul_pow]
      have hp' : p ≤ p ^ 2 := by nlinarith [hp.two_le]
      refine ⟨?_, fun h => ?_⟩
      · calc
          p * a ≤ p ^ 2 * (2 * a.totient ^ 2) := Nat.mul_le_mul hp' ih.1
          _ = _ := by ring
      · exact Nat.mul_le_mul hp' (ih.2 (fun ha => h (dvd_mul_of_dvd_right ha p)))
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpa, mul_pow]
      by_cases hp2 : p = 2
      · subst p
        have h := ih.2 hpa
        simp_all
      · have h3 : 3 ≤ p := by have := hp.two_le; omega
        have h1 : p - 1 + 1 = p := by omega
        have h2 : 2 ≤ p - 1 := by omega
        have hp' : p ≤ (p - 1) ^ 2 := by nlinarith [Nat.mul_le_mul h2 h2, Nat.mul_self_le_mul_self h2]
        refine ⟨?_, fun h => ?_⟩
        · calc
            p * a ≤ (p-1) ^ 2 * (2 * a.totient ^ 2) := Nat.mul_le_mul hp' ih.1
            _ = _ := by ring
        · exact Nat.mul_le_mul hp' (ih.2 (fun ha => h (dvd_mul_of_dvd_right ha p)))

/-- For any fixed prefix, only finitely many terminal tails can give an output ≤ b. -/
theorem prefix_bound (qs : List ℕ) (tail b : ℕ)
    (h : qs.foldr (fun q t => (q+t).totient) tail ≤ b) :
    tail ≤ qs.foldl (fun cap q => 2 * cap ^ 2 - q) b := by
  induction qs generalizing b with
  | nil => exact h
  | cons q qs ih =>
    apply ih
    have hx := (inverse_bound (q + qs.foldr (fun q t => (q+t).totient) tail)).1
    change (q + qs.foldr (fun q t => (q+t).totient) tail).totient ≤ b at h
    change qs.foldr (fun q t => (q+t).totient) tail ≤ 2 * b ^ 2 - q
    have hsq := Nat.pow_le_pow_left h 2
    omega

/-- Uniform boundedness of every fixed suffix follows from bounded outputs.
This gives a way to disprove the conjecture if a fixed suffix is unbounded. -/
theorem bounded_suffix_necessary (j cap : ℕ) (hb : ∀ n ≥ j, a n ≤ cap) :
    ∃ B : ℕ, ∀ n ≥ j, inner n (n-j) ≤ B := by
  let qs := (List.range' 0 j).map q
  refine ⟨qs.foldl (fun b x => 2*b^2-x) cap, ?_⟩
  intro n hn
  apply prefix_bound
  dsimp only [qs]
  rw [List.foldr_map]
  have e := peel n 0 j (by omega)
  simp only [Nat.sub_zero, Nat.zero_add] at e
  exact (show ((List.range' 0 j).foldr (fun k t => (q k+t).totient) (inner n (n-j))) ≤ cap from e ▸ (show inner n n ≤ cap from hb n hn))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a380414.main := by
  intro finish small coalesce bound
  have large (n : ℕ) (hn : 1500 ≤ n) : a n = 4 := by
    have outer := peel n 0 86 (by omega)
    have mid := peel n 86 1414 hn
    change inner n (n-86) = _ at mid
    rw [coalesce _ (bound n hn)] at mid
    change a n = (List.range' 0 86).foldr (fun k t => (q k+t).totient) (inner n (n-86)) at outer
    exact outer.trans ((congrArg (fun z => (List.range' 0 86).foldr
      (fun k t => (q k+t).totient) z) mid).trans finish)
  constructor
  · intro n hn
    by_cases h : n < 1500
    · exact (small n hn h).1
    · rw [large n (by omega)]
      decide
  · intro n hn
    by_cases h : n < 1500
    · exact (small n (by omega) h).2 hn
    · exact large n (by omega)

end OMA.R_oeis_a380414_R2
