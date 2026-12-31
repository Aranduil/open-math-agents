import OMAReductions.R_oeis_a290815_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Rat.Lemmas

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A290815
-- Credit: @YevhenDiachenko0 for sum_split_pair in R1. Earlier checks by
-- @vavo and @para1lel (PR #371297) use a modular sum over all totatives.
-- Here the kernel checks paired terms only and excludes fourth powers
-- without any congruence restriction on m. This extends the check in
-- PR #413250 to 2402, applying it here to the exceptional branch at 3.

open OMA.S_oeis_a290815 OMA.R_oeis_a290815_R1

-- The two summands at k and m-k give m / (k*(m-k)).
-- Retain the fraction without cancellation. If its numerator is
-- nonzero modulo m^4, reducing the fraction cannot change that.
private def paired (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | j+1 =>
    let q := paired m j
    let d := (j+1) * (m-(j+1))
    if Nat.gcd (j+1) m == 1 then (q.1*d + m*q.2,q.2*d) else q

private lemma paired_spec (m j : ℕ) (hj : 2*j < m) :
    0 < (paired m j).2 ∧
    (∑ k ∈ (Finset.Icc 1 j).filter (fun k => Nat.Coprime k m),
      ((1:ℚ)/k + 1/(m-k : ℕ))) = ((paired m j).1 : ℚ) / (paired m j).2 := by
  induction j with
  | zero => simp [paired]
  | succ j ih =>
    obtain ⟨hp,he⟩ := ih (by omega)
    have hpos : 0 < m-(j+1) := by omega
    have old : (j+1) ∉ (Finset.Icc 1 j).filter (fun k => Nat.Coprime k m) := by simp
    have inc : Finset.Icc 1 (j+1) = insert (j+1) (Finset.Icc 1 j) := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [inc, Finset.filter_insert, paired]
    by_cases h : Nat.Coprime (j+1) m
    · rw [if_pos h]
      simp only [h.gcd_eq_one, beq_self_eq_true, ↓reduceIte]
      refine ⟨Nat.mul_pos hp (Nat.mul_pos (Nat.succ_pos _) hpos),?_⟩
      rw [Finset.sum_insert old,he]
      have hd : ((paired m j).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hj' : ((j+1:ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm' : ((m-(j+1):ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have hm : (m:ℚ) = ((j+1:ℕ):ℚ) + ((m-(j+1):ℕ):ℚ) := by
        exact_mod_cast (show m = j+1+(m-(j+1)) by omega)
      simp only [Nat.cast_mul, Nat.cast_add]
      push_cast at hj' hm
      field_simp
      linear_combination - ((paired m j).2 : ℚ) * hm
    · have h' : (Nat.gcd (j+1) m == 1) = false := beq_false_of_ne h
      rw [if_neg h]
      simpa only [h',Bool.false_eq_true,↓reduceIte] using And.intro hp he

private def scan (m M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1 % M)
  | j+1 =>
    let q := scan m M j
    let d := (j+1) * (m-(j+1))
    if Nat.gcd (j+1) m == 1 then ((q.1*d + m*q.2) % M, q.2*d % M) else q

private lemma scan_eq (m M j : ℕ) :
    (scan m M j).1 = (paired m j).1 % M ∧ (scan m M j).2 = (paired m j).2 % M := by
  induction j with
  | zero => simp [scan,paired]
  | succ j ih =>
    simp only [scan,paired]
    split
    · simp only [ih.1,ih.2]
      constructor
      · rw [Nat.add_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.add_mod]
      · rw [Nat.mod_mul_mod]
    · exact ih

private def test (m : ℕ) : Bool :=
  (scan m (m*m*m*m) ((m-1)/2)).1 != 0

private def chunk (i : ℕ) : Bool :=
  (List.range 20).all fun j => test (3+20*i+j)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma kernelCheck (i : ℕ) (hi : i < 120) : chunk i = true := by
  interval_cases i <;> decide +kernel

/-- Uniform nondivisibility at exponent four, including multiples of three. -/
theorem fourth_power_excluded (m : ℕ) (lo : 3 ≤ m) (hi : m ≤ 2402) :
    ¬ (m:ℤ)^4 ∣ (H 1 m).num := by
  have check := List.all_eq_true.mp (kernelCheck ((m-3)/20) (by omega))
    ((m-3)%20) (List.mem_range.mpr (by omega))
  change test (3+20*((m-3)/20)+(m-3)%20) = true at check
  rw [show 3+20*((m-3)/20)+(m-3)%20=m by omega] at check
  let j := (m-1)/2
  obtain ⟨hd,hq⟩ := paired_spec m j (by dsimp [j]; omega)
  have cut : ((Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)).filter
      (fun k => 2*k < m) = (Finset.Icc 1 j).filter (fun k => Nat.Coprime k m) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_Icc]
    dsimp [j]
    omega
  have hfrac : H 1 m = Rat.divInt (paired m j).1 (paired m j).2 := by
    unfold H
    rw [sum_split_pair lo,cut,Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast]
    simpa only [pow_one] using hq
  intro dvd
  rw [hfrac] at dvd
  have raw : m*m*m*m ∣ (paired m j).1 := by
    have hz : ((paired m j).2:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hd.ne'
    have h := dvd.trans (Rat.num_dvd _ hz)
    rw [show m*m*m*m=m^4 by ring]
    exact_mod_cast h
  have hval : (scan m (m*m*m*m) j).1 ≠ 0 := by
    simpa only [test,bne_iff_ne] using check
  exact hval ((scan_eq _ _ _).1.trans (Nat.mod_eq_zero_of_dvd raw))

theorem OMA.solution : OMA.R_oeis_a290815_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m e _ hi lo _ _ he hd
  exact False.elim (fourth_power_excluded m lo (by omega)
    ((pow_dvd_pow (m:ℤ) (by omega : 4 ≤ e)).trans hd))

