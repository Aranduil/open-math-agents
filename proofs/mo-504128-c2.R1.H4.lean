import OMAReductions.R_mo_504128_c2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open Finset Filter OMA.S_mo_504128_c2
open scoped ArithmeticFunction Topology

open OMA.R_mo_504128_c2_R1

namespace GreenConvolution

private theorem split {m x k d : ℕ} {R : Finset ℕ} :
    k*d ∈ greenIntegers m R x ↔
      k ∈ greenIntegers m R x ∧ d ∈ greenIntegers m R (x/k) := by
  simp only [greenIntegers, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h,hx⟩,hp⟩
    have hk : 0 < k := Nat.pos_of_mul_pos_right h
    have hd : 0 < d := Nat.pos_of_mul_pos_left h
    rw [Nat.primeFactors_mul hk.ne' hd.ne'] at hp
    exact ⟨⟨⟨hk,(Nat.le_mul_of_pos_right _ hd).trans hx⟩,
        fun p h => hp p (mem_union_left _ h)⟩,
      ⟨⟨hd,(Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])⟩,
        fun p h => hp p (mem_union_right _ h)⟩⟩
  · rintro ⟨⟨⟨hk,_⟩,hkp⟩,⟨⟨hd,hx⟩,hdp⟩⟩
    change 0 < k at hk
    change 0 < d at hd
    rw [Nat.primeFactors_mul hk.ne' hd.ne']
    refine ⟨⟨Nat.mul_pos hk hd, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hx⟩, ?_⟩
    intro p h
    exact (mem_union.mp h).elim (hkp p) (hdp p)

/-- Write the logarithm as a sum over factorizations before changing order. -/
theorem convolution (m : ℕ) (R : Finset ℕ) (χ : ℕ → ℝ) (hmul : ∀ k d, χ (k*d) = χ k * χ d)
    (x : ℕ) :
    (∑ n ∈ greenIntegers m R x, χ n * Real.log n) =
    ∑ k ∈ greenIntegers m R x, χ k * ∑ d ∈ greenIntegers m R (x / k), χ d * Λ d := by
  let G := greenIntegers m R
  let A := (G x).sigma Nat.divisorsAntidiagonal
  let B := (G x).sigma fun k => G (x/k)
  let F : (Σ _ : ℕ, ℕ × ℕ) → ℝ := fun z => χ z.1 * Λ z.2.2
  let L : (Σ _ : ℕ, ℕ) → ℝ := fun z => χ z.1 * (χ z.2 * Λ z.2)
  calc
    _ = ∑ z ∈ A, F z := by
      unfold A; rw [sum_sigma]
      refine sum_congr rfl fun n _ => ?_
      change χ n * Real.log n = ∑ z ∈ n.divisorsAntidiagonal, χ n * Λ z.2
      rw [← mul_sum, Nat.sum_divisorsAntidiagonal' (fun _ d => Λ d),
        ArithmeticFunction.vonMangoldt_sum]
    _ = ∑ z ∈ B, L z := by
      apply sum_nbij' (fun z => ⟨z.2.1,z.2.2⟩) (fun z => ⟨z.1*z.2,(z.1,z.2)⟩)
      · rintro ⟨n,k,d⟩ h
        obtain ⟨hg,ha⟩ := mem_sigma.mp h
        have e : k*d = n := (Nat.mem_divisorsAntidiagonal.mp ha).1
        apply mem_sigma.mpr
        apply split.mp
        exact e.symm ▸ (show n ∈ greenIntegers m R x from hg)
      · rintro ⟨k,d⟩ h
        have hg : k*d ∈ G x := split.mpr (mem_sigma.mp h)
        refine mem_sigma.mpr ⟨hg,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, ?_⟩⟩
        exact Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hg).1).1
      · rintro ⟨n,k,d⟩ h
        have e : k*d = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
        subst n
        rfl
      · intro z _
        rfl
      · rintro ⟨n,k,d⟩ h
        have e : k*d = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
        subst n
        exact (congrArg (· * Λ d) (hmul k d)).trans (mul_assoc _ _ _)
    _ = _ := by
      unfold B; rw [sum_sigma]
      exact sum_congr rfl fun k _ => (mul_sum (G (x/k)) (fun d => χ d * Λ d) (χ k)).symm

end GreenConvolution

theorem OMA.solution : OMA.R_mo_504128_c2_R1.H4 := by
  intro m R q x
  apply GreenConvolution.convolution m R (fun n => (jacobiSym (n : ℤ) q : ℝ)) _ x
  intro k d
  simp only [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
