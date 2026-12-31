import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420261
-- H1 := ∀ l r B p : ℕ, Nat.Prime p → (2*B+1)^(2^r) < p →   ∀ (A : Fin l → Fin r → ℤ) (b : Fin l → ℤ),     (∀ i j, (A i j).natAbs ≤ B) →     (∃ x : Fin r → ℚ, ∀ i, (∑ j, (A i j : ℚ) * x j) = (b i : ℚ)) →     ∃ x : Fin r → ZMod p, ∀ i, (∑ j, (A i j : ZMod p) * x j) = (b i : ZMod p)

/- Eliminate a pivot over the integers without touching denominators.
The new bound B′ = 2B² satisfies 2B′+1 ≤ (2B+1)².
Each pivot therefore stays nonzero modulo p. -/
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro l r B p hp
  let _ : Fact p.Prime := ⟨hp⟩
  induction r generalizing B with
  | zero =>
    intro _ A b _ hx
    obtain ⟨x,hx⟩ := hx
    refine ⟨0,fun i => ?_⟩
    have h : b i = 0 := by simpa using (hx i).symm
    simp [h]
  | succ r ih =>
    rintro bound A b hA ⟨x,hx⟩
    have big : ((2*B+1)^2)^(2^r) < p := by
      rw [← pow_mul, mul_comm 2 (2^r), ← pow_succ]
      exact bound
    simp only [Fin.sum_univ_succ] at hx
    by_cases z : ∀ i, A i 0 = 0
    · have hB : (2*B+1)^(2^r) < p :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_self_pow (by decide : 2 ≠ 0) _) _) big
      obtain ⟨y,hy⟩ := ih B hB (fun i j => A i j.succ) b (fun i j => hA i j.succ)
        ⟨fun j => x j.succ,fun i => by simpa [z] using hx i⟩
      exact ⟨Fin.cons 0 y,fun i => by simpa [Fin.sum_univ_succ] using hy i⟩
    obtain ⟨k,hk⟩ := not_forall.mp z
    have nz : (A k 0 : ZMod p) ≠ 0 := by
      intro h
      have le := Int.natAbs_le_of_dvd_ne_zero
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) hk
      have lt := lt_of_le_of_lt (Nat.le_self_pow (by positivity : 2^(r+1) ≠ 0) _) bound
      have := hA k 0
      omega
    let D := fun (i : Fin l) (j : Fin r) => A k 0 * A i j.succ - A i 0 * A k j.succ
    let c := fun i => A k 0 * b i - A i 0 * b k
    have hD (i j) : (D i j).natAbs ≤ 2*B^2 := by
      apply le_trans (Int.natAbs_sub_le _ _)
      rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,pow_two]
      exact Nat.add_le_add (Nat.mul_le_mul (hA k 0) (hA i j.succ))
        (Nat.mul_le_mul (hA i 0) (hA k j.succ))
    have hB : (2*(2*B^2)+1)^(2^r) < p :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by
        rw [show (2*B+1)^2 = 2*(2*B^2)+1 + 4*B by ring]
        exact Nat.le_add_right _ _) _) big
    have sol (i : Fin l) : (∑ j, (D i j : ℚ) * x j.succ) = (c i : ℚ) := by
      simp only [D,c,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      linear_combination (A k 0 : ℚ) * hx i - (A i 0 : ℚ) * hx k
    obtain ⟨y,hy⟩ := ih (2*B^2) hB D c hD ⟨fun j => x j.succ,sol⟩
    let a : ZMod p := (b k - ∑ j, (A k j.succ : ZMod p) * y j) / (A k 0 : ZMod p)
    have ha : (A k 0 : ZMod p) * a = b k - ∑ j, (A k j.succ : ZMod p) * y j :=
      mul_div_cancel₀ _ nz
    refine ⟨Fin.cons a y,fun i => ?_⟩
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    apply mul_left_cancel₀ nz
    have h := hy i
    simp only [D,c,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h
    linear_combination h + (A i 0 : ZMod p) * ha
