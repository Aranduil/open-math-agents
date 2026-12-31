import OMAReductions.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1

/-!
The sharp common window in this interval is the last 327 decimal places.
At k = 10119, the last digit matched by the units-first scan is the
leading 1 of 102394161, at position 327. The proof includes a negative
test at 326 and uses nesting of suffixes to rule out every smaller bound.

The greedy matching step adapts koganei's proof for the preceding block
(oeis-a362018.R1.H2.R1.H2.R1.H1, PR #397610).
-/

namespace SquareWindow
open OMA.S_oeis_a362018

-- Taking a remainder can also strip zeroes at the outer edge. It never
-- creates a new digit, even in the case where the whole remainder is zero.
private lemma trunc (x r : ℕ) :
    (Nat.digits 10 (x % 10^r)).Sublist (Nat.digits 10 x) := by
  induction r generalizing x with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    rw [pow_succ]
    by_cases h : x % (10^r*10) = 0
    · simp [h]
    have nx : x ≠ 0 := by rintro rfl; simp at h
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h),
      Nat.digits_def' (n := x) (by decide : 1 < 10) (Nat.pos_of_ne_zero nx),
      Nat.mod_mod_of_dvd x (dvd_mul_left 10 (10^r)),Nat.mod_mul_left_div_self]
    exact (ih (x/10)).cons_cons _

private lemma nested (x : ℕ) {a b : ℕ} (h : a ≤ b) :
    (Nat.digits 10 (x % 10^a)).Sublist (Nat.digits 10 (x % 10^b)) := by
  have s := trunc (x % 10^b) a
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 h)] at s

private def matchDigits : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => a == 0
  | f+1, a, b => a == 0 || (b != 0 &&
      matchDigits f (if a % 10 = b % 10 then a/10 else a) (b/10))

private lemma sound {f a b : ℕ} (h : matchDigits f a b = true) :
    (Nat.digits 10 a).Sublist (Nat.digits 10 b) := by
  induction f generalizing a b with
  | zero =>
    simp only [matchDigits,beq_iff_eq] at h
    simp [h]
  | succ f ih =>
    simp only [matchDigits,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨nz,go⟩ := h.resolve_left ha
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero nz)]
    split at go
    · rename_i e
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero ha),e]
      exact (ih go).cons_cons _
    · exact (ih go).cons _

private def check (k : ℕ) := matchDigits 327 (k^2) (2^k % 10^327)

def covers (r : ℕ) : Prop :=
  ∀ k : ℕ, 5815 < k → k ≤ 11630 →
    (Nat.digits 10 (k^2)).Sublist (Nat.digits 10 (2^k % 10^r))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem all : covers 327 := by
  have blocks : ∀ i : Fin 59, ∀ j : Fin 100,
      let x := 5816+i.val*100+j.val
      x ≤ 11630 → check x = true := by
    intro i
    fin_cases i <;> decide +kernel
  intro k lo hi
  have e := blocks ⟨(k-5816)/100,by omega⟩ ⟨(k-5816)%100,by omega⟩
  dsimp only at e
  rw [show 5816+(k-5816)/100*100+(k-5816)%100 = k by omega] at e
  exact sound (f := 327) (e hi)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem sharp : IsLeast {r | covers r} 327 := by
  refine ⟨all,?_⟩
  intro r h
  by_contra! bad
  have m := (h 10119 (by decide) (by decide)).trans
    (nested (2^10119) (show r ≤ 326 by omega))
  exact absurd m (by decide +kernel)

end SquareWindow

theorem OMA.solution : OMA.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi ht
  exact ht ((SquareWindow.all k lo hi).trans (SquareWindow.trunc _ 327))
