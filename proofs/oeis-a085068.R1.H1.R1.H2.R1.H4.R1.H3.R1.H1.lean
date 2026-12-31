import OMAReductions.R_oeis_a085068_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @Interne52105110 for the original detection proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/216391
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8a97295af0e1099a2c6766362edda744dd1ec5/proofs/oeis-a085068.R1.H1.R1.H2.R1.H4.R1.H3.R1.H1.lean
-- Credit: @mushfique-dgist for the congruence-lifting lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181357

namespace A085068Detection3

/- Congruence-lifting lemmas from the parent reduction. -/
private lemma ceil_four_thirds (c : ℕ) :
    ⌈(4 / 3 : ℚ) * (c : ℚ)⌉ = (((4 * c + 2) / 3 : ℕ) : ℤ) := by
  let q := (4 * c + 2) / 3
  have h : 4 * c ≤ 3 * q ∧ 3 * q < 4 * c + 3 := by
    unfold q
    omega
  have bounds : 4 * (c : ℚ) ≤ 3 * (q : ℚ) ∧ 3 * (q : ℚ) < 4 * (c : ℚ) + 3 := by
    exact_mod_cast h
  change ⌈(4 / 3 : ℚ) * (c : ℚ)⌉ = (q : ℤ)
  apply Int.ceil_eq_iff.mpr
  rw [Int.cast_natCast]
  constructor <;> linarith [bounds.1, bounds.2]

private lemma iter_step (n : ℕ) : ∀ j : ℕ,
    (OMA.S_oeis_a085068.step^[j + 1]) (n : ℚ) =
      (4 / 3 : ℚ) * (((fun x : ℕ => (4 * x + 2) / 3)^[j] n : ℕ) : ℚ) := by
  intro j
  induction j with
  | zero =>
    rw [Function.iterate_one, Function.iterate_zero_apply]
    exact OMA.R_oeis_a085068_R1.step_natCast n
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    unfold OMA.S_oeis_a085068.step
    rw [ceil_four_thirds, Int.cast_natCast]

private lemma iter_periodic_gen (k q r : ℕ) : ∀ j : ℕ, j ≤ k →
    (fun x : ℕ => (4 * x + 2) / 3)^[j] (3 ^ k * q + r) =
      4 ^ j * 3 ^ (k - j) * q + (fun x : ℕ => (4 * x + 2) / 3)^[j] r := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have key1 : 4 ^ j * 3 ^ (k - j) * q = 3 * (4 ^ j * 3 ^ (k - (j + 1)) * q) := by
      have e : k - j = (k - (j + 1)) + 1 := by omega
      rw [e, pow_succ]
      ring
    have key2 : 4 ^ (j + 1) * 3 ^ (k - (j + 1)) * q = 4 * (4 ^ j * 3 ^ (k - (j + 1)) * q) := by
      ring
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply', key1, key2]
    generalize 4 ^ j * 3 ^ (k - (j + 1)) * q = A
    generalize (fun x : ℕ => (4 * x + 2) / 3)^[j] r = B
    omega

private lemma settle_gen (k n j : ℕ) (hj : j < k)
    (hdiv : (fun x : ℕ => (4 * x + 2) / 3)^[j] (n % 3 ^ k) % 3 = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ z : ℤ, (OMA.S_oeis_a085068.step^[m]) (n : ℚ) = (z : ℚ) := by
  have hn' : n = 3 ^ k * (n / 3 ^ k) + n % 3 ^ k := (Nat.div_add_mod n (3 ^ k)).symm
  have hp := iter_periodic_gen k (n / 3 ^ k) (n % 3 ^ k) j (by omega)
  rw [← hn'] at hp
  have h3 : 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n := by
    rw [hp]
    have : 3 ∣ 3 ^ (k - j) := dvd_pow_self 3 (by omega)
    exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _) (Nat.dvd_of_mod_eq_zero hdiv)
  obtain ⟨t, ht⟩ := h3
  refine ⟨j + 1, Nat.succ_pos j, ((4 * t : ℕ) : ℤ), ?_⟩
  rw [iter_step, ht]
  push_cast
  ring

end A085068Detection3

open A085068Detection3 in
theorem OMA.solution : OMA.R_oeis_a085068_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro n _ h
  obtain ⟨j, hj, hz⟩ := h
  exact settle_gen 64 n j hj hz
