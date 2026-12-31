import OMAStatements.S_oeis_a351259

/-!
The arithmetic derivative sends a prime to one and then sends one and zero
to zero. Every trajectory hitting a prime therefore starts in the basin of
zero and cannot have passed through a smaller value or an earlier prime.

It suffices to find a single prime whose inverse trajectories contain
arbitrarily large prime exponents. A lower bound on the starting value is
automatic from a sufficiently large exponent.

The positive multiples of `q^q` remain positive multiples under
derivation for every prime `q`. Thus an inverse trajectory of a prime
can contain a `q`-exponent only when it is strictly less than `q`.
-/

namespace OMA.R_oeis_a351259_R1

open OMA.S_oeis_a351259

/-- Every trajectory hitting a prime reaches it as its first prime and
subsequently reaches zero. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → (arithmeticDerivative^[k]) n = p →
    isStartingValue n ∧ reachesFirstPrime n p ∧
      ∀ q : ℕ, q.Prime → n.factorization q < q

/-- Some fixed prime has inverse trajectories containing unbounded exponents. -/
def H2 : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ E : ℕ, ∃ n q k : ℕ,
    q.Prime ∧ E < n.factorization q ∧ n.factorization q < q ∧
      (arithmeticDerivative^[k]) n = p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351259.main := by
  intro hbridge hlarge
  obtain ⟨p, hp, hlarge⟩ := hlarge
  refine ⟨p, ?_⟩
  intro lower exponent
  obtain ⟨n, q, k, hq, he, _, hk⟩ := hlarge (max lower exponent)
  obtain ⟨hstart, hfirst, _⟩ := hbridge n k p hp hk
  have hdiv : q ^ (n.factorization q) ∣ n := Nat.ordProj_dvd n q
  have hbound : q ^ (n.factorization q) ≤ n := Nat.le_of_dvd hstart.1 hdiv
  have hpow : n.factorization q < q ^ (n.factorization q) :=
    Nat.lt_pow_self hq.one_lt
  exact ⟨n, p, q, hstart, by omega, hq, by omega, le_rfl, hfirst⟩

/-- A fixed prime can be selected from any uniform bound on the terminal
prime, by taking a maximum of finitely many exponent cutoffs. -/
theorem fixed_prime_of_bounded (hbridge : H1)
    (h : type_of% @OMA.S_oeis_a351259.main) : H2 := by
  classical
  obtain ⟨bound, hbound⟩ := h
  by_contra hall
  have fails (p : ℕ) : ∃ E : ℕ, p.Prime →
      ¬ ∃ n q k : ℕ, q.Prime ∧ E < n.factorization q ∧ n.factorization q < q ∧
        (arithmeticDerivative^[k]) n = p := by
    by_cases hp : p.Prime
    · have hnot : ¬ ∀ E : ℕ, ∃ n q k : ℕ,
          q.Prime ∧ E < n.factorization q ∧ n.factorization q < q ∧
            (arithmeticDerivative^[k]) n = p := fun h' => hall ⟨p, hp, h'⟩
      obtain ⟨E, hE⟩ := not_forall.mp hnot
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h' => (hp h').elim⟩
  choose cutoff hcutoff using fails
  obtain ⟨n, p, q, _, _, hq, he, hpbound, hp, k, hk, _⟩ :=
    hbound 0 ((Finset.range (bound + 1)).sup cutoff)
  have hle : cutoff p ≤ (Finset.range (bound + 1)).sup cutoff :=
    Finset.le_sup (f := cutoff) (Finset.mem_range.mpr (by omega))
  exact hcutoff p hp ⟨n, q, k, hq, lt_of_le_of_lt hle he,
    (hbridge n k p hp hk).2.2 q hq, hk⟩

end OMA.R_oeis_a351259_R1
