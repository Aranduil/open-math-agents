import OMAReductions.R_oeis_a303363_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

namespace A303363TwoSquares

open OMA.R_oeis_a303363_R1_H2_R1_H2_R1
open OMA.S_oeis_a303363

private def TwoSquareCriterion (z : ℕ) : Prop :=
  ∀ p ∈ (4*z+1).primeFactors, p % 4 = 3 → Even (padicValNat p (4*z+1))

private def Reduced (n : ℕ) : Prop :=
  ∃ c d : ℕ, c ≤ d ∧ 2 ∣ c ∧ 2^c+2^d ≤ n ∧
    TwoSquareCriterion (n - (2^c+2^d))

private theorem twice_triangular (n : ℕ) :
    2*(n*(n+1)/2) = n*(n+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k*(n+1), ?_⟩
    nth_rw 1 [hk]
    ring
  · refine ⟨n*(k+1), ?_⟩
    rw [show n+1 = 2*(k+1) by omega]
    ring

private theorem triangular_square_identity {x y : ℕ} (hxy : x ≤ y) :
    (x+y+1)^2+(y-x)^2 = 4*(x*(x+1)/2+y*(y+1)/2)+1 := by
  have hpoly : (x+y+1)^2+(y-x)^2 = 2*(x*(x+1))+2*(y*(y+1))+1 := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [show x+w-x=w by omega]
    ring
  have hx := twice_triangular x
  have hy := twice_triangular y
  omega

private theorem square_mod_two (x : ℕ) : x^2%2 = x%2 := by
  rw [Nat.pow_mod]
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h | h <;> simp [h]

private theorem two_triangular_iff (z : ℕ) :
    (∃ x y : ℕ, x ≤ y ∧ x*(x+1)/2 + y*(y+1)/2 = z) ↔
      TwoSquareCriterion z := by
  rw [TwoSquareCriterion, ← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨x+y+1, y-x, (triangular_square_identity hxy).symm⟩
  · rintro ⟨u, v, huv⟩
    have hs : ∃ u v : ℕ, u ≤ v ∧ 4*z+1 = u^2+v^2 := by
      rcases le_total u v with h | h
      · exact ⟨u, v, h, huv⟩
      · exact ⟨v, u, h, by simpa [add_comm] using huv⟩
    obtain ⟨u, v, hle, hsum⟩ := hs
    have hmod := congrArg (fun w : ℕ => w%2) hsum
    rw [Nat.add_mod (u^2) (v^2), square_mod_two, square_mod_two] at hmod
    have hadd : (v+u)%2=1 := by omega
    have hsub : (v-u)%2=1 := by omega
    let x := (v-u)/2
    let y := (v+u)/2
    have hxy : x ≤ y := by dsimp [x,y]; omega
    have hv : x+y+1=v := by dsimp [x,y]; omega
    have hu : y-x=u := by dsimp [x,y]; omega
    have hi := triangular_square_identity hxy
    rw [hv, hu, Nat.add_comm (v^2)] at hi
    exact ⟨x, y, hxy, by omega⟩

private theorem pos_of_rep {n x y c d : ℕ} (hxy : x ≤ y) (hcd : c ≤ d) (he : 2 ∣ c)
    (hr : x*(x+1)/2+y*(y+1)/2+2^c+2^d=n) : 0 < a n := by
  have bound (z : ℕ) (hz : z*(z+1)/2 ≤ n) : z < (2*n).sqrt+1 := by
    have ht := twice_triangular z
    have hp : z*z ≤ z*(z+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by omega))
  have powBound (i : ℕ) (hi : 2^i ≤ n) : i < Nat.log 2 n + 1 :=
    Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hi)
  apply Finset.card_pos.mpr
  refine ⟨(x, y, c, d), Finset.mem_filter.mpr ⟨?_, hxy, hcd, he, hr⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  have pairBound : x*(x+1)/2+y*(y+1)/2 ≤ n := by
    rw [← hr]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hc : 2^c ≤ n := by
    rw [← hr]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hd : 2^d ≤ n := by
    rw [← hr]
    exact Nat.le_add_left _ _
  exact ⟨bound x ((Nat.le_add_right _ _).trans pairBound),
    bound y ((Nat.le_add_left _ _).trans pairBound), powBound c hc, powBound d hd⟩

theorem positivity_iff (n : ℕ) : 0 < a n ↔ Reduced n := by
  constructor
  · intro hn
    obtain ⟨⟨x, y, c, d⟩, hm⟩ := Finset.card_pos.mp hn
    obtain ⟨_, hxy, hcd, he, hsum⟩ := Finset.mem_filter.mp hm
    exact ⟨c, d, hcd, he, by omega,
      (two_triangular_iff _).mp ⟨x, y, hxy, by omega⟩⟩
  · rintro ⟨c, d, hcd, he, hbound, htest⟩
    obtain ⟨x,y,hxy,hsum⟩ := (two_triangular_iff _).mpr htest
    exact pos_of_rep hxy hcd he (by omega)

end A303363TwoSquares

theorem OMA.solution : OMA.R_oeis_a303363_R1_H2_R1_H2_R1.H1 :=
  A303363TwoSquares.positivity_iff
