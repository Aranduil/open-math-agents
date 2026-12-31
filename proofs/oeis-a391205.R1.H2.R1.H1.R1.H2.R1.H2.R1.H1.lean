import OMAReductions.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Extend a suffix one digit at a time. When a power has a seven in
the newly exposed place, every extension has the same witness.
Only surviving full numbers need a search in the higher places. -/

namespace SevenSuffix

private def everyDigit (p : ℕ → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8 && p 9

private def test (r v : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => (r^(k+1) / v % 10 == 7) || test r v k

private def checkPlace (r v : ℕ) : Bool :=
  (r^14 / v % 10 == 7) ||
  (r^13 / v % 10 == 7) ||
  (r^12 / v % 10 == 7) ||
  (r^11 / v % 10 == 7) ||
  (r^10 / v % 10 == 7) ||
  (r^9 / v % 10 == 7) ||
  (r^8 / v % 10 == 7) ||
  (r^7 / v % 10 == 7) ||
  (r^6 / v % 10 == 7) ||
  (r^5 / v % 10 == 7) ||
  (r^4 / v % 10 == 7) ||
  (r^3 / v % 10 == 7) ||
  (r^2 / v % 10 == 7) ||
  (r^1 / v % 10 == 7) || false

private lemma unfoldPlace (r v : ℕ) : checkPlace r v = test r v 14 := by
  simp only [checkPlace, test, Bool.or_assoc]

private def rest (r : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => checkPlace r (10^(k+1+8)) || rest r k

private def finish (r : ℕ) : Bool :=
  decide (r ≤ 1000001000) || decide (2000002000 < r) ||
    (r % 1000000 == 2) || rest r 8

private def run (v r : ℕ) : ℕ → Bool
  | 0 => finish (r + 1000000000) && finish (r + 2000000000)
  | n+1 => everyDigit fun a =>
    let y := r + v*a
    checkPlace y v || run (v*10) y n

private lemma atDigit {x i : ℕ} (h : x / 10^i % 10 = 7) :
    7 ∈ Nat.digits 10 x := by
  induction i generalizing x with
  | zero =>
    have hx : x ≠ 0 := by rintro rfl; simp at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons.mpr (.inl (by simpa using h.symm))
  | succ i ih =>
    have hx : x ≠ 0 := by rintro rfl; simp at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons.mpr (.inr (ih (by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h)))

private lemma test_ok {r i x : ℕ} (hr : x ≡ r [MOD 10^i * 10])
    (k : ℕ) (h : test r (10^i) k = true) :
    ∃ j, j ≤ k ∧ 7 ∈ Nat.digits 10 (x^j) := by
  induction k with
  | zero => simp [test] at h
  | succ k ih =>
    rw [test, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨k+1, le_rfl, atDigit (i := i) ?_⟩
      have he : x^(k+1) % (10^i*10) = r^(k+1) % (10^i*10) := hr.pow (k+1)
      rw [← Nat.mod_mul_right_div_self, he, Nat.mod_mul_right_div_self]
      exact eq_of_beq h
    · obtain ⟨j, hj, h7⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, h7⟩

private lemma rest_ok {r : ℕ} (k : ℕ) (h : rest r k = true) :
    ∃ j, j ≤ 14 ∧ 7 ∈ Nat.digits 10 (r^j) := by
  induction k with
  | zero => simp [rest] at h
  | succ k ih =>
    rw [rest, unfoldPlace, Bool.or_eq_true] at h
    exact h.elim (test_ok (x := r) (i := k+1+8) (Nat.ModEq.refl _) 14) ih

private lemma chooseDigit {p : ℕ → Bool} (h : everyDigit p = true) (a : ℕ)
    (ha : a < 10) : p a = true := by
  simp only [everyDigit, Bool.and_eq_true] at h
  interval_cases a <;> tauto

private lemma run_ok (x : ℕ) (lo : 1000001000 < x) (hi : x ≤ 2000002000)
    (hx : x % 1000000 ≠ 2) (n d : ℕ) (hn : n + d = 9)
    (h : run (10^d) (x % 10^d) n = true) :
    ∃ j, j ≤ 14 ∧ 7 ∈ Nat.digits 10 (x^j) := by
  induction n generalizing d with
  | zero =>
    have : d = 9 := by omega
    subst d
    change run 1000000000 (x % 1000000000) 0 = true at h
    rw [run, Bool.and_eq_true] at h
    have hf : finish x = true := by
      rcases (show x = x % 1000000000 + 1000000000 ∨
          x = x % 1000000000 + 2000000000 by omega) with h1|h2
      · exact h1.symm ▸ h.1
      · exact h2.symm ▸ h.2
    simp only [finish, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    rcases hf with ((h|h)|h)|h
    · omega
    · omega
    · exact (hx h).elim
    · exact rest_ok _ h
  | succ n ih =>
    rw [run] at h
    have hh := chooseDigit h (x / 10^d % 10) (Nat.mod_lt _ (by decide))
    have hs : x % 10^d + 10^d * (x / 10^d % 10) = x % (10^d * 10) := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod x (10^d) 10]
      exact Nat.mod_add_div _ _
    dsimp only at hh
    rw [hs, unfoldPlace, Bool.or_eq_true] at hh
    rcases hh with h7 | he
    · exact test_ok (x := x) (i := d) (show x ≡ x % (10^d * 10) [MOD 10^d * 10]
        from (Nat.mod_mod _ _).symm) 14 h7
    · apply ih (d+1) (by omega)
      rw [pow_succ]
      exact he

private lemma extendAll (r : ℕ)
    (h : ∀ a : ℕ, a < 10 →
      (checkPlace (r + 1000*a) 1000 || run 10000 (r + 1000*a) 5) = true) :
    run 1000 r 6 = true := by
  rw [run, everyDigit]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩,
    h 2 (by decide)⟩, h 3 (by decide)⟩, h 4 (by decide)⟩, h 5 (by decide)⟩,
    h 6 (by decide)⟩, h 7 (by decide)⟩, h 8 (by decide)⟩, h 9 (by decide)⟩

end SevenSuffix

open SevenSuffix

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hlast htwo _
  apply run_ok m hlo hhi htwo 6 3 rfl
  change run 1000 (m % 1000) 6 = true
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
  rcases hlast with h|h|h|h|h
  all_goals
    rw [h]
    apply extendAll
    intro a ha
    interval_cases a <;> decide +kernel
