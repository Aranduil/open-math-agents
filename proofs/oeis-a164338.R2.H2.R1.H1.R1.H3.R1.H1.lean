import OMAReductions.R_oeis_a164338_R2_H2_R1_H1_R1_H3_R1

-- Credit: @BAIPIAOKER
-- Source: https://oeis.org/A164338
-- Uses: @hafidh561 for the finite orbit classification in R2.
-- Uses: @teamwong111 for the decimal identities in R2.H2.R1.

/-!
For any trajectory meeting the creeper there are arbitrarily late starting
times for the alternating median test. At such a time let L be the digit
length and let d be the integer logarithm of L to base four. The first
successful number of pairs is either d + 6 or d + 7.

The proof also gives the test for every diverging trajectory starting in
[1, 300], without any sorting or congruence assumptions on the seed.
-/

namespace RatsMedian

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R1

def median (a x : ℕ) : Prop :=
  let D := Nat.digits 10 x
  2 * D.countP (fun b => decide (b < a)) ≤ D.length ∧
  2 * D.countP (fun b => decide (a < b)) ≤ D.length

def window (n s k : ℕ) : Prop :=
  let y := fun i => (rats^[s + 2 * i]) n
  let L := fun i => (Nat.digits 10 (y i)).length
  (∀ i, i ≤ k → median 3 (y i)) ∧ (∀ i, i < k → median 6 (rats (y i))) ∧
    4 ^ (L 0 + 4) * (6 * L k) < 4 ^ L k

/-- At every even phase, two digits lie below the median and four above.
The same counts hold after the intervening odd step. -/
lemma phase (m : ℕ) :
    let x := (rats^[2 * m]) 12334444
    (Nat.digits 10 x).length = m + 8 ∧ median 3 x ∧ median 6 (rats x) := by
  have h₃ := digits_middle [4,4,4,4] [2,1] (m+2) 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₆ := digits_middle [7,7,7,7] [5,5] (m+2) 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only
  rw [creeper_term, creeper_even]
  simp only [median, h₃, h₆, List.length_append, List.length_replicate,
    List.countP_append, List.countP_replicate]
  norm_num [List.countP_cons]
  omega

lemma window_iff {n s m : ℕ} (h : (rats^[s]) n = (rats^[2 * m]) 12334444)
    (k : ℕ) : window n s k ↔ 4 ^ 4 * (6 * (m + 8 + k)) < 4 ^ k := by
  have hp (i : ℕ) :
      let x := (rats^[s + 2 * i]) n
      (Nat.digits 10 x).length = m + 8 + i ∧ median 3 x ∧ median 6 (rats x) := by
    rw [Nat.add_comm s, Function.iterate_add_apply, h, ← Function.iterate_add_apply,
      ← Nat.mul_add, show m + 8 + i = i + m + 8 by omega]
    exact phase (i + m)
  unfold window
  dsimp only
  rw [and_iff_right (fun i _ => (hp i).2.1), and_iff_right (fun i _ => (hp i).2.2),
    (hp 0).1, (hp k).1, Nat.add_zero, pow_add 4 (m+8) 4, pow_add 4 (m+8) k,
    Nat.mul_assoc, Nat.mul_lt_mul_left (by positivity : 0 < (4:ℕ)^(m+8))]

/-- The bracket has width one even at the initial length eight. -/
lemma bracket {n s m : ℕ} (h : (rats^[s]) n = (rats^[2 * m]) 12334444) :
    let d := Nat.log 4 (m + 8)
    (∀ k, window n s k → d + 6 ≤ k) ∧ window n s (d + 7) := by
  let d := Nat.log 4 (m + 8)
  have hl : 4 ^ d ≤ m + 8 := Nat.pow_log_le_self 4 (by omega)
  have hu : m + 8 < 4 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hd : d < 4 ^ d := Nat.lt_pow_self (by decide)
  rw [pow_succ] at hu
  constructor
  · intro k hk
    rw [window_iff h] at hk
    change d + 6 ≤ k
    by_contra! hsmall
    have hb : 4 ^ k ≤ (4:ℕ) ^ (d + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hb
    norm_num at hk hb
    omega
  · change window n s (d + 7)
    rw [window_iff h, pow_add]
    norm_num
    omega

/-- A meeting in either phase yields a window after any prescribed time. -/
theorem after_meeting {n r j : ℕ} (h : (rats^[r]) n = (rats^[j]) 12334444)
    (T : ℕ) : ∃ s k : ℕ, T ≤ s ∧ IsLeast {i | window n s i} k ∧
      let d := Nat.log 4 (Nat.digits 10 ((rats^[s]) n)).length
      k = d + 6 ∨ k = d + 7 := by
  let m := j + T
  let s := 2 * m - j + r
  have hs : (rats^[s]) n = (rats^[2 * m]) 12334444 := by
    unfold s
    rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (show j ≤ 2*m by unfold m; omega)]
  have ht : T ≤ s := by unfold s m; omega
  have hl : (Nat.digits 10 ((rats^[s]) n)).length = m + 8 := by
    rw [hs]
    exact (phase m).1
  let d := Nat.log 4 (m + 8)
  obtain ⟨lo, hi⟩ := bracket hs
  by_cases h₆ : window n s (d + 6)
  · refine ⟨s, d + 6, ht, ⟨h₆, fun i hi' => lo i hi'⟩, ?_⟩
    rw [hl]
    exact Or.inl rfl
  · refine ⟨s, d + 7, ht, ⟨hi, ?_⟩, ?_⟩
    · intro i hi'
      have hle : d + 6 ≤ i := lo i hi'
      have hne : i ≠ d + 6 := fun e => h₆ (e ▸ (show window n s i from hi'))
      omega
    · rw [hl]
      exact Or.inr rfl

theorem finite_seeds (n : ℕ) (hn : 0 < n) (hb : n ≤ 300)
    (growth : ∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length) :
    ∃ s k : ℕ, window n s k := by
  have h : (∃ r p : ℕ, 0 < p ∧ (rats^[r + p]) n = (rats^[r]) n) ∨
      (∃ r j : ℕ, (rats^[r]) n = (rats^[j]) 12334444) :=
    OMA.R_oeis_a164338_R2.H1_proof n hn hb
  rcases h with ⟨r,p,hp,he⟩ | ⟨r,j,hj⟩
  · have rep (k : ℕ) : (rats^[r + k * p]) n = (rats^[r]) n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, show r + (k*p + p) = k*p + (r+p) by omega,
          Function.iterate_add_apply, he, ← Function.iterate_add_apply, Nat.add_comm, ih]
    obtain ⟨J,hJ⟩ := growth ((Nat.digits 10 ((rats^[r]) n)).length + 1)
    have hle := Nat.mul_le_mul_left J hp
    have hc := hJ (r + J*p) (by omega)
    rw [rep] at hc
    omega
  · obtain ⟨s,k,_,least,_⟩ := after_meeting hj 0
    exact ⟨s,k,least.1⟩

end RatsMedian

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro n hn h10 _ _ _ growth
  exact RatsMedian.finite_seeds n hn (by omega) growth
