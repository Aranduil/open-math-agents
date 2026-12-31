import OMAReductions.R_oeis_a152484_R1

-- Credit: @TNU
/-!
An even semiprime is twice a prime. We remove the family n = t (u + 2)
with t and u prime: it has the explicit representation 2t + tu. For the
remaining odd inputs, fix the multiplier r to the least odd prime not
dividing n. This leaves a binary prime equation n = 2p + rq with no
choice of r to make. The two sufficient hypotheses concern r = 3 and
r > 3 respectively. The local condition r ∤ n avoids forcing p = r.
-/
namespace OMA.R_oeis_a152484_R1_H2_R1

open OMA.S_oeis_a152484

/-- The fixed-coefficient binary prime equation away from multiples of three. -/
def H1 : Prop :=
  ∀ n : ℕ, 33 < n → Odd n → ¬ 3 ∣ n →
    (∀ t u : ℕ, t.Prime → u.Prime → n ≠ t * (u + 2)) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = 2 * p + 3 * q

/-- The binary prime equation for the first missing odd prime above three. -/
def H2 : Prop :=
  ∀ n r : ℕ, 33 < n → Odd n → r.Prime → 3 < r → ¬ r ∣ n →
    (∀ s : ℕ, s.Prime → 2 < s → s < r → s ∣ n) →
    (∀ t u : ℕ, t.Prime → u.Prime → n ≠ t * (u + 2)) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = 2 * p + r * q

private theorem product_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    IsSemiprime (p * q) := by
  unfold IsSemiprime
  simpa [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
    using (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq

private theorem from_primes {n p r q : ℕ} (ho : Odd n) (hp : p.Prime) (hr : r.Prime)
    (hq : q.Prime) (eqn : n = 2 * p + r * q) :
    ∃ a b : ℕ, Even a ∧ IsSemiprime a ∧ Odd b ∧ IsSemiprime b ∧ n = a + b := by
  refine ⟨2*p, r*q, ⟨p, by omega⟩, product_semiprime Nat.prime_two hp, ?_,
    product_semiprime hr hq, eqn⟩
  rcases ho with ⟨k, hk⟩
  exact ⟨k - p, by omega⟩

private theorem small : ∀ i : Fin 34, i.val % 2 = 1 →
    i.val ∉ ([1,3,5,7,9,11,17,33] : List ℕ) →
    ∃ p r q : Fin 10, p.val.Prime ∧ r.val.Prime ∧ q.val.Prime ∧
      i.val = 2*p.val + r.val*q.val := by decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a152484_R1.H2 := by
  intro hthree hlarger n ho hex
  by_cases hsmall : n ≤ 33
  · have hlist : n ∉ ([1,3,5,7,9,11,17,33] : List ℕ) := by simpa using hex
    obtain ⟨p, r, q, hp, hr, hq, he⟩ := small ⟨n, by omega⟩ (Nat.odd_iff.mp ho) hlist
    exact from_primes ho hp hr hq he
  by_cases shared : ∃ t u : ℕ, t.Prime ∧ u.Prime ∧ n = t * (u + 2)
  · obtain ⟨t, u, ht, hu, he⟩ := shared
    apply from_primes ho ht ht hu
    rw [he]
    ring
  have excl (t u : ℕ) (ht : t.Prime) (hu : u.Prime) : n ≠ t * (u + 2) :=
    fun he => shared ⟨t, u, ht, hu, he⟩
  by_cases h3 : 3 ∣ n
  · let P := fun r : ℕ => r.Prime ∧ 2 < r ∧ ¬ r ∣ n
    have existsP : ∃ r, P r := by
      obtain ⟨r, hlarge, hr⟩ := Nat.exists_infinite_primes (n+1)
      exact ⟨r, hr, by omega, fun hd => by have := Nat.le_of_dvd (by omega : 0 < n) hd; omega⟩
    let r := Nat.find existsP
    obtain ⟨hr, hodd, hmiss⟩ : P r := Nat.find_spec existsP
    have minimal (s : ℕ) (hs : s.Prime) (hs2 : 2 < s) (hsr : s < r) : s ∣ n := by
      by_contra hn
      exact Nat.find_min existsP hsr ⟨hs, hs2, hn⟩
    have hr3 : 3 < r := by
      have hne : r ≠ 3 := fun he => hmiss (he ▸ h3)
      omega
    obtain ⟨p, q, hp, hq, he⟩ := hlarger n r (by omega) ho hr hr3 hmiss minimal excl
    exact from_primes ho hp hr hq he
  · obtain ⟨p, q, hp, hq, he⟩ := hthree n (by omega) ho h3 excl
    exact from_primes ho hp Nat.prime_three hq he

end OMA.R_oeis_a152484_R1_H2_R1

