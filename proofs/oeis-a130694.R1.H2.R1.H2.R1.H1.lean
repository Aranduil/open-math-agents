import OMAReductions.R_oeis_a130694_R1_H2_R1_H2_R1

/-!
The sharp common suffix length for 11001 ≤ k ≤ 22000 is 131.
Each successful suffix also certifies an entire arithmetic progression
of exponents. All indices and the sharpness example are checked below.
-/

namespace AllDigits
open OMA.S_oeis_a130694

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

-- Accumulate one bit per digit, stopping as soon as all ten have appeared.
private def collect : ℕ → ℕ → ℕ → Bool
  | 0, _, seen => seen == 1023
  | f+1, x, seen => seen == 1023 ||
      (x != 0 && collect f (x/10) (seen ||| 2^(x%10)))

private lemma sound {f x seen d : ℕ} (h : collect f x seen = true)
    (hd : d < 10) (miss : seen.testBit d = false) : d ∈ Nat.digits 10 x := by
  have full : seen ≠ 1023 := by
    rintro rfl
    have yes : (1023 : ℕ).testBit d = true := by
      change Nat.testBit (2^10-1) d = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true hd]
    exact Bool.false_ne_true (miss.symm.trans yes)
  induction f generalizing x seen with
  | zero => simp [collect,full] at h
  | succ f ih =>
    simp only [collect,Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨nz,go⟩ := h.resolve_left full
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero nz),List.mem_cons]
    by_cases eq : x % 10 = d
    · exact Or.inl eq.symm
    right
    have no : (seen ||| 2^(x%10)).testBit d = false := by
      rw [Nat.testBit_or,miss,Nat.testBit_two_pow_of_ne eq]
      rfl
    exact ih go no (fun e => by
      rw [e] at no
      change Nat.testBit (2^10-1) d = false at no
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hd] at no
      contradiction)

private def check (k : ℕ) := collect 131 (2^k % 10^131) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private lemma checked {k : ℕ} (lo : 11000 < k) (hi : k ≤ 22000) :
    check k = true := by
  have blocks : ∀ i : Fin 55, ∀ j : Fin 200,
      check (11001+i.val*200+j.val) = true := by
    intro i
    fin_cases i <;> decide +kernel
  have e := blocks ⟨(k-11001)/200,by omega⟩ ⟨(k-11001)%200,by omega⟩
  dsimp only at e
  rwa [show 11001+(k-11001)/200*200+(k-11001)%200 = k by omega] at e

def covers (r : ℕ) : Prop :=
  ∀ k : ℕ, 11000 < k → k ≤ 22000 → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (2^k % 10^r)

theorem all : covers 131 := by
  intro k lo hi d hd
  exact sound (f := 131) (seen := 0) (checked lo hi) hd (by simp)

set_option maxRecDepth 10000 in
theorem sharp : IsLeast {r | covers r} 131 := by
  refine ⟨all,?_⟩
  intro r h
  by_contra! bad
  have m := (nested (2^13211) (show r ≤ 130 by omega)).subset
    (h 13211 (by decide) (by decide) 7 (by decide))
  exact absurd m (by decide +kernel)

-- Exponent shifts preserve the entire suffix. Modulo 2^(r+1) both
-- powers vanish. Modulo 5^(r+1) the base is a unit, so Euler applies.
theorem repeat_suffix (k j r : ℕ) (h : r+1 ≤ k) :
    2^(k + (5^r*4)*j) % 10^(r+1) = 2^k % 10^(r+1) := by
  change 2^(k + (5^r*4)*j) ≡ 2^k [MOD 10^(r+1)]
  rw [show (10:ℕ) = 2*5 by decide, mul_pow]
  have co : Nat.Coprime 2 5 := by decide
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((co.pow_left _).pow_right _)).mp
  constructor
  · exact (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (h.trans (Nat.le_add_right _ _)))).trans
      (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h)).symm
  · have v := Nat.ModEq.pow_totient (co.pow_right (r+1))
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)] at v
    have y := (v.pow j).mul_left (2^k)
    rw [one_pow,mul_one] at y
    rw [pow_add 2 k ((5^r*4)*j),pow_mul 2 (5^r*4) j]
    exact y

theorem progression {k : ℕ} (lo : 11000 < k) (hi : k ≤ 22000) (j : ℕ) :
    P (k + (5^130*4)*j) := by
  intro d hd
  apply (trunc _ 131).subset
  rw [repeat_suffix k j 130 (by omega)]
  exact all k lo hi d hd

end AllDigits

theorem OMA.solution : OMA.R_oeis_a130694_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  simpa only [Nat.mul_zero,Nat.add_zero] using AllDigits.progression lo hi 0
