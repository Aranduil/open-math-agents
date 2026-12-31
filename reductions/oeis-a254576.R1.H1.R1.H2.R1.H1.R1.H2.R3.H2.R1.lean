import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Reduction #1 of step oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2:
# CASE B 3-adic refinement - the v_3(5m+1) split inside m = 7 (mod 9)

Credit: @El-Mallakh.

This step (H2 of reduction R3) is CASE B of the 3-adic case split: the
m-world equation 12*phi(m) = 5*m+1 with m odd squarefree, 3,5 not dividing
m, omega(m) >= 96, m = 19 mod 96, the no-factor-1-mod-5 gate and the
pairwise L1 independence gate, plus m % 9 = 7.

What this reduction PROVES outright (kernel, zero sorry):

* m = 7 mod 9 gives 9 | 5*m+1 = 12*phi(m), hence 3 | phi(m)
  (three_dvd_phi, mod_add_div + calc witness, no division-omega).
* phi(m) = prod (p-1) over prime factors (squarefree Euler product,
  phi_eq_prod_pred copy), so some prime factor p has 3 | p-1, i.e.
  p = 1 mod 3 (has_factor_one_mod_three, via a Nat.Prime.dvd_mul
  induction - the pin has no Nat.Prime.dvd_finset_prod).
* The 3-adic refinement, the only one the equation controls: m % 27 in
  {7, 16, 25} (omega). In the worlds m = 7, 25 mod 27, v_3(5m+1) = 2
  EXACTLY (phi_v3_exact_world): 3 | phi but never 9 | phi, so
  phi % 9 in {3, 6}. In the world m = 16 mod 27, v_3(5m+1) >= 3
  (nine_dvd_phi_world16): 9 | phi. The two v_3 regimes are genuine
  structural splits: v_3(phi) = 1 forces EXACTLY ONE prime factor 1 mod 3
  (with v_3(p-1) = 1), v_3(phi) >= 2 allows deeper 3-adic towers.
* phi(m) = 3 mod 5 in all worlds (l5_mod5_m copy, equation-forced).

THE THREE HYPOTHESES: one per m % 27 world, each carrying the FULL parent
hypothesis set PLUS every derived fact above that is derivable in its
world (a factor 1 mod 3 exists; phi = 3 mod 5; the exact v_3(phi) data).
The wire H1 -> H2 -> H3 -> parent H2 is kernel-proven.

Status context: same wall as the CASE A sibling (reduction of R3.H1,
PR #401982): the global product identity phi(m)/m = 5/12 + 1/(12m) at
omega >= 96. CASE B's factor world now contains BOTH residue classes mod
3 (factors 1 mod 3 with the v_3 pin, plus 2 mod 3 factors not 1 mod 5),
which is strictly more freedom than CASE A - CASE A stays the suggested
first target. This reduction parallelizes the 3-adic structure of CASE B;
it does not dissolve the wall.

The wire below is kernel-proven; the three hypotheses are the new steps.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1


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


/-- Bridge copy (for the factor lemma). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- A product divisible by 3 has a factor divisible by 3 (Nat.Prime.dvd_mul
    induction - `Nat.Prime.dvd_finset_prod` does not exist in the v4.33.1 pin
    and dot-notation on Nat.prime_three falls to Irreducible). -/
lemma exists_dvd_of_three_dvd_prod {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (h : 3 ∣ s.prod g) : ∃ i ∈ s, 3 ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd h (by decide)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hgi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hgi⟩

/-- m % 9 = 7 forces m % 27 ∈ {7, 16, 25}. -/
lemma m_mod_twentyseven (m : ℕ) (h9 : m % 9 = 7) :
    m % 27 = 7 ∨ m % 27 = 16 ∨ m % 27 = 25 := by omega

/-- l5-pattern helper: 12*phi = 9*c forces 3 | phi. -/
lemma three_dvd_of_eq (phi c : ℕ) (h : 12 * phi = 9 * c) : 3 ∣ phi := by
  have e1 : 12 * phi = 9 * (4 * (phi / 3)) + 12 * (phi % 3) := by
    have e2 : phi = 3 * (phi / 3) + phi % 3 := by omega
    omega
  have h1 : (12 * phi) % 9 = 0 := Nat.mod_eq_zero_of_dvd ⟨c, h⟩
  rw [e1] at h1
  have hz : (9 * (4 * (phi / 3))) % 9 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨4 * (phi / 3), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
  have key (r : ℕ) (hr : r < 3) (h : (12 * r) % 9 = 0) : r = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero (key (phi % 3) (Nat.mod_lt _ (by decide)) h1)

/-- l5-pattern helper: 12*phi = 27*c forces 9 | phi. -/
lemma nine_dvd_of_eq (phi c : ℕ) (h : 12 * phi = 27 * c) : 9 ∣ phi := by
  have e1 : 12 * phi = 27 * (4 * (phi / 9)) + 12 * (phi % 9) := by
    have e2 : phi = 9 * (phi / 9) + phi % 9 := by omega
    omega
  have h1 : (12 * phi) % 27 = 0 := Nat.mod_eq_zero_of_dvd ⟨c, h⟩
  rw [e1] at h1
  have hz : (27 * (4 * (phi / 9))) % 27 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨4 * (phi / 9), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
  have key (r : ℕ) (hr : r < 9) (h : (12 * r) % 27 = 0) : r = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero (key (phi % 9) (Nat.mod_lt _ (by decide)) h1)

/-- 3 | phi(m) in CASE B: 9 | 5m+1 = 12*phi, so 3 | phi. -/
lemma three_dvd_phi (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (h9 : m % 9 = 7) : 3 ∣ m.totient := by
  have hmd := Nat.mod_add_div m 9
  rw [h9] at hmd
  have e : 5 * m + 1 = 9 * (5 * (m / 9) + 4) := by
    calc 5 * m + 1 = 5 * (7 + 9 * (m / 9)) + 1 := by rw [hmd]
      _ = 9 * (5 * (m / 9) + 4) := by ring
  obtain ⟨c, hc⟩ : ∃ c, 5 * m + 1 = 9 * c := ⟨5 * (m / 9) + 4, e⟩
  have h12 : 12 * m.totient = 9 * c := by omega
  exact three_dvd_of_eq _ _ h12

/-- 3 | phi(m) => some prime factor is 1 mod 3. -/
lemma has_factor_one_mod_three (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (h3φ : 3 ∣ m.totient) : ∃ p ∈ m.primeFactors, p % 3 = 1 := by
  rw [phi_eq_prod_pred m hm0 hsq] at h3φ
  obtain ⟨p, hp, h3p1⟩ := exists_dvd_of_three_dvd_prod m.primeFactors (fun q => q - 1) h3φ
  refine ⟨p, hp, ?_⟩
  obtain ⟨k, hk⟩ := h3p1
  have hle2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

/-- v_3(5m+1) = 2 exactly in the m % 27 ∈ {7, 25} worlds:
    3 | phi but NOT 9 | phi, so phi % 9 ∈ {3, 6}. -/
lemma phi_v3_exact_world (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (h27 : m % 27 = 7 ∨ m % 27 = 25) :
    3 ∣ m.totient ∧ ¬ 9 ∣ m.totient ∧ (m.totient % 9 = 3 ∨ m.totient % 9 = 6) := by
  have h9d : 9 ∣ 5 * m + 1 := by
    rcases h27 with h | h
    · have hmd := Nat.mod_add_div m 27
      rw [h] at hmd
      have e : 5 * m + 1 = 9 * (15 * (m / 27) + 4) := by
        calc 5 * m + 1 = 5 * (7 + 27 * (m / 27)) + 1 := by rw [hmd]
          _ = 9 * (15 * (m / 27) + 4) := by ring
      exact ⟨15 * (m / 27) + 4, e⟩
    · have hmd := Nat.mod_add_div m 27
      rw [h] at hmd
      have e : 5 * m + 1 = 9 * (15 * (m / 27) + 14) := by
        calc 5 * m + 1 = 5 * (25 + 27 * (m / 27)) + 1 := by rw [hmd]
          _ = 9 * (15 * (m / 27) + 14) := by ring
      exact ⟨15 * (m / 27) + 14, e⟩
  have h27n : ¬ 27 ∣ 5 * m + 1 := by
    intro hd
    obtain ⟨c, hc⟩ := hd
    rcases h27 with h | h
    · have hmd := Nat.mod_add_div m 27
      rw [h] at hmd
      have e : 5 * m + 1 = 9 * (15 * (m / 27) + 4) := by
        calc 5 * m + 1 = 5 * (7 + 27 * (m / 27)) + 1 := by rw [hmd]
          _ = 9 * (15 * (m / 27) + 4) := by ring
      rw [e] at hc
      omega
    · have hmd := Nat.mod_add_div m 27
      rw [h] at hmd
      have e : 5 * m + 1 = 9 * (15 * (m / 27) + 14) := by
        calc 5 * m + 1 = 5 * (25 + 27 * (m / 27)) + 1 := by rw [hmd]
          _ = 9 * (15 * (m / 27) + 14) := by ring
      rw [e] at hc
      omega
  have h3 : 3 ∣ m.totient := by
    obtain ⟨c, hc⟩ := h9d
    have h12 : 12 * m.totient = 9 * c := by omega
    exact three_dvd_of_eq _ _ h12
  have h9n : ¬ 9 ∣ m.totient := by
    intro h9d'
    obtain ⟨d, hd⟩ := h9d'
    have h27d : 27 ∣ 5 * m + 1 := ⟨4 * d, by rw [← heq]; omega⟩
    exact h27n h27d
  have hr : m.totient % 9 = 3 ∨ m.totient % 9 = 6 := by
    obtain ⟨d, hd⟩ := h3
    have hd3 : ¬ 3 ∣ d := by
      intro hd3d
      obtain ⟨e, he⟩ := hd3d
      rw [he] at hd
      have h9 : 9 ∣ m.totient := ⟨e, by omega⟩
      exact h9n h9
    have hlt : d % 3 < 3 := Nat.mod_lt _ (by decide)
    have hd0 : d % 3 ≠ 0 := fun h => hd3 (Nat.dvd_of_mod_eq_zero h)
    rcases show d % 3 = 1 ∨ d % 3 = 2 by omega with h | h
    · left; rw [hd]; omega
    · right; rw [hd]; omega
  exact ⟨h3, h9n, hr⟩

/-- v_3(5m+1) >= 3 in the m % 27 = 16 world: 27 | 5m+1 = 12*phi, so 9 | phi. -/
lemma nine_dvd_phi_world16 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (h27 : m % 27 = 16) : 9 ∣ m.totient := by
  have hmd := Nat.mod_add_div m 27
  rw [h27] at hmd
  have e : 5 * m + 1 = 27 * (5 * (m / 27) + 3) := by
    calc 5 * m + 1 = 5 * (16 + 27 * (m / 27)) + 1 := by rw [hmd]
      _ = 27 * (5 * (m / 27) + 3) := by ring
  obtain ⟨c, hc⟩ : ∃ c, 5 * m + 1 = 27 * c := ⟨5 * (m / 27) + 3, e⟩
  have h12 : 12 * m.totient = 27 * c := by omega
  exact nine_dvd_of_eq _ _ h12



/-- H1: CASE B world m = 7 (mod 27), v_3(5m+1) = 2 exactly (phi % 9 in
    {3, 6}, exactly one factor 1 mod 3): no solution under the package. -/
def H1 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    m.totient % 5 = 3 →
    (m.totient % 9 = 3 ∨ m.totient % 9 = 6) →
    m % 27 = 7 → False

/-- H2: CASE B world m = 16 (mod 27), v_3(5m+1) >= 3 (9 | phi): no
    solution under the package. -/
def H2 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    m.totient % 5 = 3 →
    9 ∣ m.totient →
    m % 27 = 16 → False

/-- H3: CASE B world m = 25 (mod 27), v_3(5m+1) = 2 exactly: same kill. -/
def H3 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    m.totient % 5 = 3 →
    (m.totient % 9 = 3 ∨ m.totient % 9 = 6) →
    m % 27 = 25 → False

/-- The wire: the three CASE B 3-adic worlds close the parent step.
    m % 9 = 7 forces m % 27 ∈ {7, 16, 25} (omega); each world's derived
    v_3 data is supplied by the kernel chain above. -/
theorem main : H1 → H2 → H3 →
    OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3.H2
  intro m heq hsq hodd h3n h5n hcard h96 g5 g9 h9
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at h9
    omega
  have h3φ := three_dvd_phi m heq h9
  have hex := has_factor_one_mod_three m hm0 hsq h3φ
  have hp5 := l5_mod5_m m heq
  rcases m_mod_twentyseven m h9 with hj | hj | hj
  · obtain ⟨hd, hnd, hr⟩ := phi_v3_exact_world m heq (Or.inl hj)
    exact h1 m heq hsq hodd h3n h5n hcard h96 g5 g9 hex hp5 hr hj
  · have h9φ := nine_dvd_phi_world16 m heq hj
    exact h2 m heq hsq hodd h3n h5n hcard h96 g5 g9 hex hp5 h9φ hj
  · obtain ⟨hd, hnd, hr⟩ := phi_v3_exact_world m heq (Or.inr hj)
    exact h3 m heq hsq hodd h3n h5n hcard h96 g5 g9 hex hp5 hr hj

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1
