import OMAStatements.S_oeis_a000079

/-!
# Collatz via cycle minima and escape to infinity

A positive orbit either escapes to infinity or visits a finite interval
infinitely often. In the latter case a repeated value gives a periodic tail.
A nontrivial cycle has a minimum congruent to 3 modulo 4 and nonzero modulo 3.
The escape question can be restricted to starting values congruent to 10 modulo 12.
-/

namespace OMA.R_oeis_a000079_R3

open Function OMA.S_oeis_a000079

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < hailstoneStep n := by
  unfold hailstoneStep
  split <;> omega

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < hailstoneStep^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [iterate_succ_apply']; exact step_pos ih

private theorem step_mod_three_ne_zero {n : ℕ} (hn : n % 3 ≠ 0) :
    hailstoneStep n % 3 ≠ 0 := by
  unfold hailstoneStep
  split <;> omega

private theorem iterate_mod_three_ne_zero {n : ℕ} (hn : n % 3 ≠ 0) (k : ℕ) :
    hailstoneStep^[k] n % 3 ≠ 0 := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [iterate_succ_apply']; exact step_mod_three_ne_zero ih

private theorem least_orbit_hit (f : ℕ → ℕ) (n : ℕ) :
    ∃ j : ℕ, ∀ k : ℕ, f^[j] n ≤ f^[k] n := by
  classical
  have h : ∃ m : ℕ, ∃ j : ℕ, f^[j] n = m := ⟨n, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec h
  refine ⟨j, fun k => ?_⟩
  rw [hj]
  exact Nat.find_min' h ⟨k, rfl⟩

private theorem odd_of_orbit_minimum {n : ℕ} (hn : 0 < n)
    (hmin : ∀ k : ℕ, n ≤ hailstoneStep^[k] n) : n % 2 = 1 := by
  have h := hmin 1
  change n ≤ hailstoneStep n at h
  unfold hailstoneStep at h
  split at h <;> omega

private theorem three_steps_four_mul_add_one (k : ℕ) :
    hailstoneStep^[3] (4 * k + 1) = 3 * k + 1 := by
  have h₁ : hailstoneStep (4 * k + 1) = 4 * (3 * k + 1) := by
    unfold hailstoneStep
    rw [if_neg (by omega)]
    omega
  have h₂ : hailstoneStep (4 * (3 * k + 1)) = 2 * (3 * k + 1) := by
    unfold hailstoneStep
    rw [if_pos (by omega)]
    omega
  have h₃ : hailstoneStep (2 * (3 * k + 1)) = 3 * k + 1 := by
    unfold hailstoneStep
    rw [if_pos (by omega)]
    omega
  change hailstoneStep (hailstoneStep (hailstoneStep (4 * k + 1))) = 3 * k + 1
  rw [h₁, h₂, h₃]

private theorem mod_four_of_orbit_minimum {n : ℕ} (hn : 1 < n)
    (hmin : ∀ k : ℕ, n ≤ hailstoneStep^[k] n) : n % 4 = 3 := by
  have hodd := odd_of_orbit_minimum (by omega : 0 < n) hmin
  by_contra h
  have heq : n = 4 * (n / 4) + 1 := by omega
  have ht : hailstoneStep^[3] n = 3 * (n / 4) + 1 := by
    calc
      hailstoneStep^[3] n = hailstoneStep^[3] (4 * (n / 4) + 1) :=
        congrArg (hailstoneStep^[3]) heq
      _ = 3 * (n / 4) + 1 := three_steps_four_mul_add_one _
  have := hmin 3
  omega

private theorem periodic_mod_three_ne_zero {n p : ℕ} (hodd : n % 2 = 1) (hp : 0 < p)
    (hperiod : hailstoneStep^[p] n = n) : n % 3 ≠ 0 := by
  have hs : hailstoneStep n % 3 ≠ 0 := by
    unfold hailstoneStep
    rw [if_neg (by omega)]
    omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [iterate_succ_apply] at hperiod
  rw [← hperiod]
  exact iterate_mod_three_ne_zero hs q

private theorem periodic_of_recurrent_bound (f : ℕ → ℕ) (n B : ℕ)
    (hr : ∀ N : ℕ, ∃ k ≥ N, f^[k] n ≤ B) :
    ∃ j p : ℕ, 0 < p ∧ f^[p] (f^[j] n) = f^[j] n := by
  let times : Set ℕ := {k | f^[k] n ≤ B}
  have hinf : times.Infinite := Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨k, hk, hb⟩ := hr (N + 1)
    exact ⟨k, hb, by omega⟩
  obtain ⟨j, -, l, -, hjl, heq⟩ := hinf.exists_lt_map_eq_of_mapsTo
    (f := fun k => f^[k] n) (t := Set.Iic B) (fun _ hk => hk) (Set.finite_Iic B)
  refine ⟨j, l - j, by omega, ?_⟩
  rw [← iterate_add_apply, show l - j + j = l by omega, ← heq]

private theorem iterate_preserves_period (f : ℕ → ℕ) {n p : ℕ}
    (hp : f^[p] n = n) (j : ℕ) : f^[p] (f^[j] n) = f^[j] n := by
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hp]

/-- A cycle whose minimum exceeds 1 is ruled out by studying only these minima. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 4 = 3 → n % 3 ≠ 0 →
    (∀ k : ℕ, n ≤ hailstoneStep^[k] n) →
    ∀ p : ℕ, 0 < p → hailstoneStep^[p] n ≠ n

/-- An orbit starting at the successor of a minimum above 1 cannot escape. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 12 = 10 → ∃ B : ℕ, ∀ N : ℕ, ∃ k ≥ N, hailstoneStep^[k] n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000079.main := by
  intro noCycle recurrent n hn
  obtain ⟨a, ha⟩ := least_orbit_hit hailstoneStep n
  let x := hailstoneStep^[a] n
  have hx : 0 < x := iterate_pos hn a
  have hxmin (k : ℕ) : x ≤ hailstoneStep^[k] x := by
    rw [← iterate_add_apply]
    exact ha (k + a)
  by_cases hx1 : x = 1
  · exact ⟨a, 0, by simpa using hx1⟩
  have hx4 := mod_four_of_orbit_minimum (by omega : 1 < x) hxmin
  have hseed : hailstoneStep x % 12 = 10 := by
    unfold hailstoneStep
    rw [if_neg (by omega)]
    omega
  obtain ⟨B, hB⟩ := recurrent _ hseed
  obtain ⟨j, p, hp, hperiod⟩ := periodic_of_recurrent_bound hailstoneStep (hailstoneStep x) B hB
  let y := hailstoneStep^[j] (hailstoneStep x)
  obtain ⟨b, hb⟩ := least_orbit_hit hailstoneStep y
  let m := hailstoneStep^[b] y
  have hmp : hailstoneStep^[p] m = m := iterate_preserves_period hailstoneStep hperiod b
  have hmmin (k : ℕ) : m ≤ hailstoneStep^[k] m := by
    rw [← iterate_add_apply]
    exact hb (k + b)
  have hmpos : 0 < m := iterate_pos (iterate_pos (step_pos hx) j) b
  have hm : m = 1 := by
    by_contra h
    have hmgt : 1 < m := by omega
    have h4 := mod_four_of_orbit_minimum hmgt hmmin
    have h3 := periodic_mod_three_ne_zero (odd_of_orbit_minimum hmpos hmmin) hp hmp
    exact noCycle m hmgt h4 h3 hmmin p hp hmp
  have hhit : hailstoneStep^[b + (j + (1 + a))] n = 1 := by
    simpa only [iterate_add_apply, iterate_one] using hm
  exact ⟨b + (j + (1 + a)), 0, by simpa using hhit⟩

end OMA.R_oeis_a000079_R3
