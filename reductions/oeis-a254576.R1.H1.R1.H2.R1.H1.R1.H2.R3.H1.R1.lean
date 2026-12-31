import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Reduction #1 of step oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R3.H1:
# CASE A residue parallelization with the m = 1 (mod 9) branch KERNEL-KILLED

Credit: @El-Mallakh.

This step (H1 of reduction R3) is CASE A of the 3-adic case split: the
m-world equation 12*phi(m) = 5*m+1 with m odd squarefree, 3,5 not dividing
m, omega(m) >= 96, m = 19 mod 96, the no-factor-1-mod-5 gate and the
pairwise L1 independence gate, plus m % 9 = 1 OR m % 9 = 4.

What this reduction PROVES outright (kernel, zero sorry), formalizing the
"m % 9 = 1 kill" hand-note of 2026-12-27 (@RodimusGPT, "DONE note"):

* v_3(5*m+1) = 1 in CASE A (m = 1: 5m+1 = 6 mod 9; m = 4: 5m+1 = 3 mod 9),
  hence v_3(phi(m)) = 0 (v_3(12) = 1): 3 NEVER divides phi(m)
  (not_three_dvd_phi, l5-pattern mod-9 key).
* phi(m) = prod (p-1) over prime factors (squarefree Euler product,
  phi_eq_prod_pred copy), so no factor p can be 1 mod 3 (else 3 | p-1 |
  phi); with 3 never dividing m, EVERY prime factor is 2 mod 3
  (factors_two_mod_three).
* Each p - 1 = 1 mod 3, so phi(m) = 1 mod 3 (prod_mod_three_of_all_one);
  but m = 1 mod 9 forces phi(m) = 2 mod 3 (twelve_phi_mod9). CONTRADICTION:
  caseA1_kill. The m % 9 = 1 branch of this step is CLOSED.

What remains is the m % 9 = 4 core, parallelized into FOUR exhaustive
residue worlds by m % 15. The equation forces m = 1 mod 3 (equation mod 3)
and 5 never divides m (hypothesis), so m % 15 in {1, 4, 7, 13} - the wire
does the CRT case split by omega. Each hypothesis carries the FULL parent
hypothesis set PLUS the two derived structure facts that the kernel chain
above makes available in CASE A:
    (a) every prime factor of m is 2 mod 3,
    (b) phi(m) = 3 mod 5 (l5_mod5_m copy, itself forced by the equation).
So each hypothesis is the smallest true statement the wall is known to
reduce to in its world; the wire H1..H4 -> parent H1 is kernel-proven.

Status context: the wall is the GLOBAL product identity phi(m)/m =
5/12 + 1/(12m) at omega >= 96 (R2 docstring stall map; census 482k+
structured corners, zero equation survivors). CASE A's factor world is now
sharply pinned: factors in {11, 17, 23, 29, 47, 53, 59, 83, 89, ...} -
primes that are 2 mod 3, not 1 mod 5, not 3. The four m % 15 worlds are
pairwise CRT-compatible with every local gate found so far, so this
reduction PARALLELIZES the wall; it does not dissolve it. The m % 9 = 4
core is the single open mathematical problem left on this branch.

The wire H1 -> H2 -> H3 -> H4 -> parent H1 below is kernel-proven; the
four hypotheses are the new open steps.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1).
    -- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (phi_eq_prod_pred, @El-Mallakh, kernel-proven). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- L5 (mod-5 profile): under 12*phi(m) = 5*m+1, phi(m) ≡ 3 (mod 5).
    -- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (l5_mod5_m, @El-Mallakh, kernel-proven). -/
theorem l5_mod5_m (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m.totient % 5 = 3 := by
  have h2 : (12 * (m.totient % 5)) % 5 = 1 := by
    have e1 : 12 * m.totient = 5 * (12 * (m.totient / 5)) + 12 * (m.totient % 5) := by
      have e2 : m.totient = 5 * (m.totient / 5) + m.totient % 5 := by omega
      omega
    have h1 : (12 * m.totient) % 5 = 1 := by
      rw [heq]
      omega
    rw [e1] at h1
    have hz : (5 * (12 * (m.totient / 5))) % 5 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨12 * (m.totient / 5), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have key (r : ℕ) (hr : r < 5) (h : (12 * r) % 5 = 1) : r = 3 := by omega
  exact key (m.totient % 5) (Nat.mod_lt _ (by decide)) h2

/-- A product of naturals each ≡ 1 (mod 3) is ≡ 1 (mod 3). -/
lemma prod_mod_three_of_all_one {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (h : ∀ x ∈ s, g x % 3 = 1) : (s.prod g) % 3 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha1 : g a % 3 = 1 := h a (Finset.mem_insert_self a s)
    have hs1 : ∀ x ∈ s, g x % 3 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have his : (s.prod g) % 3 = 1 := ih hs1
    rw [Finset.prod_insert ha, Nat.mul_mod, ha1, his]

/-- equation mod 3: m ≡ 1 (mod 3) (l6_m_mod_12 pattern). -/
lemma m_mod_three (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m % 3 = 1 := by
  have h2 : (5 * (m % 3) + 1) % 3 = 0 := by
    have e1 : 5 * m + 1 = 3 * (5 * (m / 3)) + (5 * (m % 3) + 1) := by
      have e2 : m = 3 * (m / 3) + m % 3 := by omega
      omega
    have h1 : (5 * m + 1) % 3 = 0 := by
      rw [← heq]
      omega
    rw [e1] at h1
    have hz : (3 * (5 * (m / 3))) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨5 * (m / 3), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have key (r : ℕ) (hr : r < 3) (h : (5 * r + 1) % 3 = 0) : r = 1 := by omega
  exact key (m % 3) (Nat.mod_lt _ (by decide)) h2

/-- helper: (12 * phi(m)) % 9 pinned by the equation and the CASE A branch. -/
lemma twelve_phi_mod9 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (h9 : m % 9 = 1 ∨ m % 9 = 4) : (12 * m.totient) % 9 = 6 ∨ (12 * m.totient) % 9 = 3 := by
  rcases h9 with h | h
  · left
    rw [heq]
    omega
  · right
    rw [heq]
    omega

/-- CASE A (l5 pattern): 3 never divides phi(m) - v_3(5m+1) = 1 = v_3(12). -/
lemma not_three_dvd_phi (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (h9 : m % 9 = 1 ∨ m % 9 = 4) : ¬ 3 ∣ m.totient := by
  have h1 : (12 * (m.totient % 3)) % 9 = 6 ∨ (12 * (m.totient % 3)) % 9 = 3 := by
    have e1 : 12 * m.totient = 9 * (4 * (m.totient / 3)) + 12 * (m.totient % 3) := by
      have e2 : m.totient = 3 * (m.totient / 3) + m.totient % 3 := by omega
      omega
    rcases twelve_phi_mod9 m heq h9 with h | h
    · left
      rw [e1] at h
      have hz : (9 * (4 * (m.totient / 3))) % 9 = 0 :=
        Nat.mod_eq_zero_of_dvd ⟨4 * (m.totient / 3), by ring⟩
      rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h
      exact h
    · right
      rw [e1] at h
      have hz : (9 * (4 * (m.totient / 3))) % 9 = 0 :=
        Nat.mod_eq_zero_of_dvd ⟨4 * (m.totient / 3), by ring⟩
      rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h
      exact h
  intro hd
  obtain ⟨k, hk⟩ := hd
  rcases h1 with h1 | h1
  · omega
  · omega

/-- CASE A factor structure: every prime factor is 2 mod 3. -/
lemma factors_two_mod_three (m : ℕ) (hsq : Squarefree m) (h3 : ¬ 3 ∣ m)
    (heq : 12 * m.totient = 5 * m + 1) (h9 : m % 9 = 1 ∨ m % 9 = 4)
    (p : ℕ) (hp : p ∈ m.primeFactors) : p % 3 = 2 := by
  have hm0 : m ≠ 0 := by
    rcases h9 with h9 | h9
    · intro hz; rw [hz] at h9; omega
    · intro hz; rw [hz] at h9; omega
  have hnd := not_three_dvd_phi m heq h9
  have hqp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have hlt : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have hor := hqp.eq_one_or_self_of_dvd 3 h3p
    have hp3' : p = 3 := by omega
    have h3m : 3 ∣ m := by rw [← hp3']; exact hpm
    exact h3 h3m
  rcases show p % 3 = 1 ∨ p % 3 = 2 by omega with h1 | h2
  · exfalso
    have h5 : 3 ∣ p - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have h1p : (p - 1) ∣ ∏ p' ∈ m.primeFactors, (p' - 1) :=
      Finset.dvd_prod_of_mem (fun p' => p' - 1) hp
    have h6 : 3 ∣ ∏ p' ∈ m.primeFactors, (p' - 1) := Nat.dvd_trans h5 h1p
    rw [← phi_eq_prod_pred m hm0 hsq] at h6
    exact hnd h6
  · exact h2

/-- CASE A: phi ≡ 1 (mod 3) from the factor structure (both branches). -/
lemma phi_mod_three_eq_one_caseA (m : ℕ) (hsq : Squarefree m) (h3 : ¬ 3 ∣ m)
    (heq : 12 * m.totient = 5 * m + 1) (h9 : m % 9 = 1 ∨ m % 9 = 4) :
    m.totient % 3 = 1 := by
  have hm0 : m ≠ 0 := by
    rcases h9 with h9 | h9
    · intro hz; rw [hz] at h9; omega
    · intro hz; rw [hz] at h9; omega
  rw [phi_eq_prod_pred m hm0 hsq]
  refine prod_mod_three_of_all_one m.primeFactors (fun p => p - 1) ?_
  intro p hp
  have := factors_two_mod_three m hsq h3 heq h9 p hp
  omega

/-- THE CASE A-1 KILL: m ≡ 1 (mod 9) is arithmetically impossible under the
    equation + squarefree + 3 never dividing m. Formalizes the 2026-12-27
    hand-note ("the only mod-9 closure I found is the m%9=1 mod-9 kill"). -/
theorem caseA1_kill (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (hsq : Squarefree m) (h3 : ¬ 3 ∣ m) (h91 : m % 9 = 1) : False := by
  have h2 : m.totient % 3 = 2 := by
    have e1 : 12 * m.totient = 9 * (4 * (m.totient / 3)) + 12 * (m.totient % 3) := by
      have e2 : m.totient = 3 * (m.totient / 3) + m.totient % 3 := by omega
      omega
    have h1 : (12 * m.totient) % 9 = 6 := by
      rw [heq]
      omega
    rw [e1] at h1
    have hz : (9 * (4 * (m.totient / 3))) % 9 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨4 * (m.totient / 3), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    have key (r : ℕ) (hr : r < 3) (h : (12 * r) % 9 = 6) : r = 2 := by omega
    exact key (m.totient % 3) (Nat.mod_lt _ (by decide)) h1
  have h1 := phi_mod_three_eq_one_caseA m hsq h3 heq (Or.inl h91)
  omega

/-- m ≡ 1 (mod 3) and 5 never dividing m force m % 15 ∈ {1, 4, 7, 13}. -/
lemma m_mod_fifteen (m : ℕ) (hm3 : m % 3 = 1) (hm5 : m % 5 ≠ 0) :
    m % 15 = 1 ∨ m % 15 = 4 ∨ m % 15 = 7 ∨ m % 15 = 13 := by
  omega

/-- H1: CASE A world m ≡ 4 (mod 9), m ≡ 1 (mod 15): no solution of
    12*phi(m) = 5*m+1 under the rigid-core package plus the CASE A
    derived structure (factors 2 mod 3, phi 3 mod 5). -/
def H1 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∀ p ∈ m.primeFactors, p % 3 = 2) →
    m.totient % 5 = 3 →
    m % 9 = 4 → m % 15 = 1 → False

/-- H2: CASE A world m ≡ 4 (mod 9), m ≡ 4 (mod 15): same kill. -/
def H2 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∀ p ∈ m.primeFactors, p % 3 = 2) →
    m.totient % 5 = 3 →
    m % 9 = 4 → m % 15 = 4 → False

/-- H3: CASE A world m ≡ 4 (mod 9), m ≡ 7 (mod 15): same kill. -/
def H3 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∀ p ∈ m.primeFactors, p % 3 = 2) →
    m.totient % 5 = 3 →
    m % 9 = 4 → m % 15 = 7 → False

/-- H4: CASE A world m ≡ 4 (mod 9), m ≡ 13 (mod 15): same kill. -/
def H4 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∀ p ∈ m.primeFactors, p % 3 = 2) →
    m.totient % 5 = 3 →
    m % 9 = 4 → m % 15 = 13 → False

/-- The wire: the four CASE A residue worlds close the parent step.
    m % 9 = 1 is killed outright (caseA1_kill); m % 9 = 4 splits by the
    forced residue set m % 15 ∈ {1, 4, 7, 13} (omega CRT). -/
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3.H1
  intro m heq hsq hodd h3n h5n hcard h96 g5 g9 h9
  have hm3 : m % 3 = 1 := m_mod_three m heq
  rcases h9 with h91 | h94
  · exact caseA1_kill m heq hsq h3n h91
  · have hf2 : ∀ p ∈ m.primeFactors, p % 3 = 2 :=
      fun p hp => factors_two_mod_three m hsq h3n heq (Or.inr h94) p hp
    have hp5 : m.totient % 5 = 3 := l5_mod5_m m heq
    have hm5 : m % 5 ≠ 0 := fun h => h5n (Nat.dvd_of_mod_eq_zero h)
    have h15 : m % 15 = 1 ∨ m % 15 = 4 ∨ m % 15 = 7 ∨ m % 15 = 13 :=
      m_mod_fifteen m hm3 hm5
    rcases h15 with h | h | h | h
    · exact h1 m heq hsq hodd h3n h5n hcard h96 g5 g9 hf2 hp5 h94 h
    · exact h2 m heq hsq hodd h3n h5n hcard h96 g5 g9 hf2 hp5 h94 h
    · exact h3 m heq hsq hodd h3n h5n hcard h96 g5 g9 hf2 hp5 h94 h
    · exact h4 m heq hsq hodd h3n h5n hcard h96 g5 g9 hf2 hp5 h94 h

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1
