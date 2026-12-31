import OMAReductions.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Source: https://oeis.org/A362018 and https://oeis.org/A362001.
The truncation and greedy scan lemmas below are adapted from @jdehorty's
preceding interval (PR #407527), which credits @koganei (PR #397610).

For 11630 < k ≤ 23260, the sharp common bound is 245 decimal places.
We also compute the optimum after any two exponents are omitted. In
particular, omitting 15707 reduces the bound to 237, and omitting both
15707 and 22211 reduces it to 230. Omissions may coincide or lie outside
the interval, so the same result handles zero or one omission.
-/

namespace SquareSuffix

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

def fits (k r : ℕ) : Prop :=
  (Nat.digits 10 (k^2)).Sublist (Nat.digits 10 (2^k % 10^r))

private lemma widen {k a b : ℕ} (ha : fits k a) (h : a ≤ b) : fits k b :=
  List.Sublist.trans ha (nested _ h)

-- A single certificate for the two exceptional exponents and the rest.
private def width (k : ℕ) : ℕ :=
  if k = 15707 then 245 else if k = 22211 then 237 else 230

private def check (k : ℕ) :=
  matchDigits (width k) (k^2) (2^k % 10^(width k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem certificate (k : ℕ) (lo : 11630 < k) (hi : k ≤ 23260) :
    fits k (width k) := by
  have blocks : ∀ i : Fin 117, ∀ j : Fin 100,
      let x := 11631+i.val*100+j.val
      x ≤ 23260 → check x = true := by
    intro i
    fin_cases i <;> decide +kernel
  have e := blocks ⟨(k-11631)/100,by omega⟩ ⟨(k-11631)%100,by omega⟩
  dsimp only at e
  rw [show 11631+(k-11631)/100*100+(k-11631)%100 = k by omega] at e
  exact sound (f := width k) (e hi)

-- Use the actual Sublist decision procedure for lower bounds: this
-- direction needs no completeness assumption about the greedy scan.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem failures :
    ¬ fits 15707 244 ∧ ¬ fits 22211 236 ∧ ¬ fits 13981 229 := by
  unfold fits
  decide +kernel

def coversExcept (i j r : ℕ) : Prop :=
  ∀ k : ℕ, 11630 < k → k ≤ 23260 → k ≠ i → k ≠ j → fits k r

def optimum (i j : ℕ) : ℕ :=
  if i ≠ 15707 ∧ j ≠ 15707 then 245
  else if i ≠ 22211 ∧ j ≠ 22211 then 237
  else 230

theorem sharp (i j : ℕ) : IsLeast {r | coversExcept i j r} (optimum i j) := by
  constructor
  · intro k lo hi ni nj
    apply widen (certificate k lo hi)
    unfold width optimum
    split_ifs <;> omega
  · intro r h
    have lower {k q : ℕ} (bad : ¬ fits k q) (lo : 11630 < k) (hi : k ≤ 23260)
        (a : i ≠ k ∧ j ≠ k) : q+1 ≤ r := by
      by_contra small
      exact bad (widen (h k lo hi a.1.symm a.2.symm) (by omega))
    unfold optimum
    split
    · exact lower failures.1 (by decide) (by decide) (by assumption)
    split
    · exact lower failures.2.1 (by decide) (by decide) (by assumption)
    · exact lower failures.2.2 (by decide) (by decide) (by omega)

theorem all : IsLeast {r | ∀ k : ℕ, 11630 < k → k ≤ 23260 → fits k r} 245 := by
  have hs := sharp 0 0
  constructor
  · intro k lo hi
    exact hs.1 k lo hi (by omega) (by omega)
  · intro r h
    exact hs.2 (show coversExcept 0 0 r from fun k lo hi _ _ => h k lo hi)

end SquareSuffix

theorem OMA.solution : OMA.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi ht
  exact ht (List.Sublist.trans (SquareSuffix.all.1 k lo hi) (SquareSuffix.trunc _ 245))
