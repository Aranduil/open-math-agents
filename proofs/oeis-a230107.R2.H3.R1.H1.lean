import OMAReductions.R_oeis_a230107_R2_H3_R1

-- Step oeis-a230107.R2.H3.R1.H1
-- Credit: @charlesbreeze
-- Credit: @walterreade for the C ≤ 300 split.
-- Source: https://lefttosolve.com/r/141128
-- Credit: @treybeathard-jpg for the R2 crossing formulation, digit bounds and congruence.
-- Source: reductions/oeis-a230107.R2.lean, citing reductions/oeis-a230107.R1.H2.R1.lean
-- and desk notes 2409876, 2462106 and 2462231.
-- Credit: Sudharsan Rajendiran for the statement, conjecture by N. J. A. Sloane and Reinhard Zumkeller.
-- Source: https://oeis.org/A230107

open OMA.S_oeis_a230107
open private OMA.R_oeis_a230107_R2.dpeel OMA.R_oeis_a230107_R2.dcap
  OMA.R_oeis_a230107_R2.step_mod_nine from OMAReductions.R_oeis_a230107_R2
open OMA.R_oeis_a230107_R2

namespace Crossing503

private def digitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x % 10 + digitSum k (x / 10)

private def jump (x : ℕ) := x + digitSum 7 x

-- Keep one copy of each run. The sentinel exceeds every successor.
private def thin (last : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x == last then thin x xs else x :: thin x xs

private def frontier (es : List ℕ) : List ℕ :=
  thin 10000000 ((es.filter (fun e => decide (5030 ≤ e))).map (fun e => e - 5030))

private def check : ℕ → List ℕ → Bool
  | 0, xs => xs.isEmpty
  | k+1, xs =>
    let es := xs.map jump
    es.all (fun e => decide (5030 ≤ e) || e == 5002) && check k (frontier es)

private def starts := (List.range 559).map (fun j => 8770256 - 9*j)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem certificate : check 1755 starts = true := by
  decide +kernel

private theorem digits (k x : ℕ) (hx : x < 10^k) :
    digitSum k x = (Nat.digits 10 x).sum := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [digitSum, show x = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx
    rw [digitSum, OMA.R_oeis_a230107_R2.dpeel x, ih (x / 10) (by omega)]

private theorem jump_eq (x : ℕ) (hx : x ≤ 8770256) : jump x = step x := by
  unfold jump step
  rw [digits 7 x (by norm_num; omega)]

private theorem small (x : ℕ) (hx : x ≤ 8770256) : step x ≤ x + 63 := by
  exact Nat.add_le_add_left (OMA.R_oeis_a230107_R2.dcap 7 x (by norm_num; omega)) x

private theorem keep (x last : ℕ) (xs : List ℕ) (h : x ∈ xs) :
    x = last ∨ x ∈ thin last xs := by
  induction xs generalizing last with
  | nil => simp at h
  | cons a as ih =>
    rw [thin]
    have ha : x = a ∨ x ∈ thin a as := by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact ih a h
    split
    · rename_i he
      rw [beq_iff_eq.mp he] at ha ⊢
      exact ha
    · exact Or.inr (List.mem_cons.mpr ha)

private theorem sound (p : ℕ → ℕ) (u h : ℕ)
    (move : ∀ i < h, step (p i) = p (i+1) + 5030)
    (term : step (p h) + u + 1 = 5030)
    (k i : ℕ) (xs : List ℕ) (hi : i ≤ h) (hb : p i ≤ 8770256)
    (hm : p i ∈ xs) (hc : check k xs = true) : u = 27 := by
  induction k generalizing i xs with
  | zero =>
    simp [check] at hc
    simp [hc] at hm
  | succ k ih =>
    rw [check] at hc
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp hc
    have he : step (p i) ∈ xs.map jump :=
      List.mem_map.mpr ⟨p i, hm, jump_eq _ hb⟩
    by_cases eq : i = h
    · subst i
      have hl := List.all_eq_true.mp ha _ he
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
      omega
    have hs := move i (by omega)
    have hd := small _ hb
    apply ih (i+1) (frontier (xs.map jump)) (by omega) (by omega) _ ht
    apply (keep _ 10000000 _ _).resolve_left (by omega)
    exact List.mem_map.mpr ⟨step (p i), List.mem_filter.mpr
      ⟨he, decide_eq_true (by omega)⟩, by omega⟩

-- Any sufficiently long admissible history enters the strip from above.
private theorem enter (p : ℕ → ℕ) (u h : ℕ) (hh : 8770256 < h)
    (move : ∀ i < h, step (p i) = p (i+1) + 5030)
    (term : step (p h) + u + 1 = 5030) :
    ∃ i ≤ h, p i ≤ 8770256 ∧ 8770256 < p i + 5030 := by
  have above : 8770256 < p 0 := by
    by_contra! hp
    have dec : ∀ j ≤ h, p j + j ≤ 8770256 := by
      intro j
      induction j with
      | zero => simp [hp]
      | succ j ih =>
        intro hj
        have ha := ih (by omega)
        have hs := move j (by omega)
        have hb := small (p j) (by omega)
        omega
    have := dec h le_rfl
    omega
  have cross : ∀ j ≤ h, p j ≤ 8770256 →
      ∃ i ≤ h, p i ≤ 8770256 ∧ 8770256 < p i + 5030 := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj hp
      by_cases ha : p j ≤ 8770256
      · exact ih (by omega) ha
      · have hs := move j (by omega)
        unfold step at hs
        exact ⟨j+1, hj, hp, by omega⟩
  unfold step at term
  exact cross h le_rfl (by omega)

private theorem residue (p : ℕ → ℕ) (u h : ℕ)
    (move : ∀ i < h, step (p i) = p (i+1) + 5030)
    (term : step (p h) + u + 1 = 5030) (dvd : 9 ∣ 504 + u) (i : ℕ) (hi : i ≤ h) :
    p i % 9 = 8 := by
  have back : ∀ j ≤ h, p (h-j) % 9 = 8 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have := OMA.R_oeis_a230107_R2.step_mod_nine (p h)
      omega
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := move (h-(j+1)) (by omega)
      rw [show h-(j+1)+1 = h-j by omega] at b
      have := OMA.R_oeis_a230107_R2.step_mod_nine (p (h-(j+1)))
      omega
  simpa only [Nat.sub_sub_self hi] using back (h-i) (by omega)

private theorem large (c : ℕ) (hc : 11 ≤ c) :
    10*503*(9000000+1)+9 ≤ (10:ℕ)^c :=
  le_trans (show 10*503*(9000000+1)+9 ≤ (10:ℕ)^11 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) hc)

end Crossing503

open Crossing503

theorem OMA.solution : OMA.R_oeis_a230107_R2_H3_R1.H1 := by
  intro C hC
  refine ⟨503, 9000000, 27, by omega, by decide, large 503 (by decide), ?_⟩
  intro p u move term hg
  have hd := Nat.gcd_dvd_left (503+1+u) 9
  rw [hg] at hd
  obtain ⟨i, hi, hb, hl⟩ := enter p u 9000000 (by decide) move term
  have hr := residue p u 9000000 move term hd i hi
  apply sound p u 9000000 move term 1755 i starts hi hb _ certificate
  exact List.mem_map.mpr ⟨(8770256 - p i) / 9, List.mem_range.mpr (by omega), by omega⟩
