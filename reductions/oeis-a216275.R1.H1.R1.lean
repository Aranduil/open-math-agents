import OMAReductions.R_oeis_a216275_R1

/-!
# The Goldbach recurrence cannot stop except at a prime with a unique split

Every term from the initial pair onward comes with a Goldbach representation.
Consequently the sequence of larger summands is nondecreasing. If bounded,
it reaches its greatest prime, which must be the only larger summand for
twice that prime. A finite check and six small summands remove simple ways
this could happen.
-/

namespace OMA.R_oeis_a216275_R1_H1_R1

open OMA.S_oeis_a216275

private def factors (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ p < n ∧ (n - p).Prime}

private theorem bounded (n : ℕ) : BddAbove (factors n) :=
  ⟨n, fun _ hp => hp.2.1.le⟩

private theorem left_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p ∈ factors (p + q) :=
  ⟨hp, Nat.lt_add_of_pos_right hq.pos, by simpa using hq⟩

private theorem max_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (g (p + q)).Prime :=
  (Nat.sSup_mem ⟨p, left_factor hp hq⟩ (bounded (p + q))).1

private theorem left_le_max {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p ≤ g (p + q) :=
  le_csSup (bounded (p + q)) (left_factor hp hq)

private noncomputable def orbit (i : ℕ) : ℕ := g (a (i + 2))

private theorem first_prime : (orbit 0).Prime := by
  exact max_prime (by decide : Nat.Prime 5) (by decide : Nat.Prime 3)

private theorem first_lower : 5 ≤ orbit 0 :=
  left_le_max (by decide : Nat.Prime 5) (by decide : Nat.Prime 3)

private theorem orbit_rec (i : ℕ) :
    orbit (i + 2) = g (orbit (i + 1) + orbit i) := rfl

private theorem orbit_prime (i : ℕ) : (orbit i).Prime := by
  have first6 : (g 6).Prime :=
    max_prime (by decide : Nat.Prime 3) (by decide : Nat.Prime 3)
  suffices t : (orbit i).Prime ∧ (orbit (i + 1)).Prime from t.1
  induction i with
  | zero => exact ⟨first_prime, max_prime first_prime first6⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    rw [orbit_rec]
    exact max_prime ih.2 ih.1

private theorem orbit_mono : Monotone orbit := by
  apply monotone_nat_of_le_succ
  rintro (_ | i)
  · exact left_le_max first_prime
      (max_prime (by decide : Nat.Prime 3) (by decide : Nat.Prime 3) : (g 6).Prime)
  · rw [orbit_rec]
    exact left_le_max (orbit_prime (i + 1)) (orbit_prime i)

private def HasSplit (p : ℕ) : Prop :=
  ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p < u ∧ p + p = u + v

private def smallFactors : List ℕ := [3, 5, 7, 11, 13, 17]

private theorem small_factor_prime (q : ℕ) (h : q ∈ smallFactors) : q.Prime := by
  simp [smallFactors] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem small_split : ∀ p : Fin 31, 5 ≤ p.val → p.val.Prime →
    ∃ u : Fin 62, p.val < u.val ∧ u.val.Prime ∧ u.val < p.val + p.val ∧
      (p.val + p.val - u.val).Prime := by
  decide +kernel

/-- Remaining prime centers congruent to one modulo three. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 31 ≤ p → p % 3 = 1 →
    (∀ q ∈ smallFactors, ¬ (p + p - q).Prime) → HasSplit p

/-- Remaining prime centers congruent to two modulo three. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 31 ≤ p → p % 3 = 2 →
    (∀ q ∈ smallFactors, ¬ (p + p - q).Prime) → HasSplit p

theorem main : H1 → H2 → OMA.R_oeis_a216275_R1.H1 := by
  intro one two B N
  by_contra failure
  have boundedOrbit : BddAbove (Set.range orbit) := by
    refine ⟨max B (orbit N), ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : N ≤ i + 2
    · have small : a (i + 2) < B := by
        by_contra! large
        exact failure ⟨i + 2, hi, large⟩
      have h : orbit i ≤ a (i + 2) := OMA.R_oeis_a216275_R1.gle (a (i + 2))
      exact (h.trans small.le).trans (le_max_left _ _)
    · exact (orbit_mono (by omega : i ≤ N)).trans (le_max_right _ _)
  let p := sSup (Set.range orbit)
  have upper (i : ℕ) : orbit i ≤ p := le_csSup boundedOrbit ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := show p ∈ Set.range orbit from
    Nat.sSup_mem (Set.range_nonempty orbit) boundedOrbit
  have prime : p.Prime := hi ▸ orbit_prime i
  have hp5 : 5 ≤ p := first_lower.trans (upper 0)
  have hnext : orbit (i + 1) = p :=
    (upper (i + 1)).antisymm (hi ▸ orbit_mono (Nat.le_succ i))
  have hnext2 : orbit (i + 2) = p :=
    (upper (i + 2)).antisymm (hi ▸ orbit_mono (Nat.le_add_right i 2))
  have fixed : g (p + p) = p := by
    simpa only [orbit_rec, hi, hnext] using hnext2
  have impossible : ¬ HasSplit p := by
    rintro ⟨u, v, hu, hv, hlt, eq⟩
    have h := left_le_max hu hv
    rw [← eq, fixed] at h
    exact (not_le_of_gt hlt) h
  by_cases low : p < 31
  · obtain ⟨u, hu, primeU, sumU, primeV⟩ := small_split ⟨p, low⟩ hp5 prime
    change u.val < p + p at sumU
    exact impossible ⟨u.val, p + p - u.val, primeU, primeV, hu, by omega⟩
  have large : 31 ≤ p := by omega
  have noSmall (q : ℕ) (hq : q ∈ smallFactors) : ¬ (p + p - q).Prime := by
    intro h
    have less : q < p := by simp [smallFactors] at hq; omega
    exact impossible ⟨p + p - q, q, h, small_factor_prime q hq, by omega, by omega⟩
  have notZero : p % 3 ≠ 0 := by
    intro h
    have equal := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  by_cases residue : p % 3 = 1
  · exact impossible (one p prime large residue noSmall)
  · exact impossible (two p prime large (by omega) noSmall)

end OMA.R_oeis_a216275_R1_H1_R1

