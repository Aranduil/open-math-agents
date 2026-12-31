import OMAStatements.S_oeis_a266661
import Mathlib

namespace A266661
open OMA.S_oeis_a266661 PowerSeries

lemma rule_iff (l c r : Bool) : rule l c r = true ↔ (¬ l = true ∨ (¬ c = true ∧ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma s0 (i : ℤ) : row 0 i = true ↔ i = 0 := by simp [row]

lemma s1 (i : ℤ) : row 1 i = true ↔ i ≠ 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, row, rule_iff]; simp only [s0]; omega

lemma s2 (i : ℤ) : row 2 i = true ↔ i = 1 ∨ i = 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, row, rule_iff]; simp only [s1]; omega

lemma state (t : ℕ) (ht : 2 ≤ t) : ∀ i : ℤ,
    row t i = true ↔ ((t % 2 = 0) ↔ (i = (t : ℤ) - 1 ∨ i = t)) := by
  induction t, ht using Nat.le_induction with
  | base => intro i; rw [s2]; omega
  | succ t ht ih =>
    intro i; rw [row, rule_iff]; simp only [ih]; push_cast; omega

lemma geom2 (m : ℕ) : ∑ e ∈ Finset.range m, (2 : ℤ) ^ e = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

lemma a_even (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) : ((a n : ℕ) : ℤ) = 3 := by
  unfold a; push_cast
  have val : ∀ e : ℕ, (if row n ((n : ℤ) - e) = true then (2 : ℤ) ^ e else 0) =
      (if e = 0 then (1 : ℤ) else 0) + (if e = 1 then 2 else 0) := by
    intro e; rcases e with _ | _ | e <;> simp [state n hn, he] <;> omega
  simp [val, Finset.sum_add_distrib, show 1 < 2 * n + 1 by omega]

lemma a_odd (n : ℕ) (hn : 2 ≤ n) (ho : n % 2 = 1) : ((a n : ℕ) : ℤ) = 2 ^ (2 * n + 1) - 4 := by
  unfold a; push_cast
  have val : ∀ e : ℕ, (if row n ((n : ℤ) - e) = true then (2 : ℤ) ^ e else 0) =
      2 ^ e - (if e = 0 then (1 : ℤ) else 0) - (if e = 1 then 2 else 0) := by
    intro e; rcases e with _ | _ | e <;> simp [state n hn, ho] <;> omega
  simp [val, Finset.sum_sub_distrib, geom2, show 1 < 2 * n + 1 by omega]; ring

lemma a_rec (m : ℕ) : ((a (m + 6) : ℕ) : ℤ) = 17 * a (m + 4) - 16 * a (m + 2) := by
  rcases Nat.even_or_odd m with h | h
  · have := Nat.even_iff.mp h
    rw [a_even (m + 6) (by omega) (by omega), a_even (m + 4) (by omega) (by omega),
      a_even (m + 2) (by omega) (by omega)]; norm_num
  · have := Nat.odd_iff.mp h
    rw [a_odd (m + 6) (by omega) (by omega), a_odd (m + 4) (by omega) (by omega),
      a_odd (m + 2) (by omega) (by omega)]; ring

end A266661

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a266661 A266661 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266661.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd n with h | h
    · have h' : ((a n : ℕ) : ℚ) = 3 := by exact_mod_cast a_even n (by omega) (Nat.even_iff.mp h)
      rw [h', h.neg_one_pow]; ring
    · have h' : ((a n : ℕ) : ℚ) = 2 ^ (2 * n + 1) - 4 := by
        exact_mod_cast a_odd n (by omega) (Nat.odd_iff.mp h)
      rw [h', h.neg_one_pow]; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simpa [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega] using a_rec m
  · ring_nf
    ext (_|_|_|_|_|_|n) <;>
      simp (disch := omega) [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc,
        a_even,a_odd,show a 0 = 1 by decide,show a 1 = 6 by decide] <;> try norm_num
    have := a_rec n
    omega
  · intro n hn ho
    rw [a_odd n (by omega) (Nat.odd_iff.mp ho), pow_succ, pow_mul]; norm_num; ring
  · intro n hn he
    exact_mod_cast a_even n (by omega) (Nat.even_iff.mp he)
