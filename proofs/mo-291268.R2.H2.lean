import OMAReductions.R_mo_291268_R2
import Mathlib

/-!
# A nonzero quadratic coefficient obstructs a third lift
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

Eliminate the constant and linear terms simultaneously. Global
reciprocity kills the chosen quotient on the resulting kernel,
but the local expressions leave the Vandermonde determinant.
-/
open scoped Classical

namespace LiftObstruction

theorem two {K : Type} [Field K] {A B : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (D : A →ₗ[K] B) (q : A →ₗ[K] K) (u v : B) (r : K)
    (hr : r ≠ 0) (hq : LinearMap.ker D ≤ LinearMap.ker q)
    (X : Finset K) (sol : ∀ x ∈ X, ∃ z y, D z = u + x • v ∧ y + x*r = 0 ∧ q z = x*y) :
    X.card ≤ 2 := by
  by_cases small : X.card ≤ 1
  · omega
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨A₁,y₁,d₁,e₁,f₁⟩ := sol a ha
  obtain ⟨A₂,y₂,d₂,e₂,f₂⟩ := sol b hb
  suffices X ⊆ {a,b} from (Finset.card_le_card this).trans Finset.card_le_two
  intro c hc
  obtain ⟨A₃,y₃,d₃,e₃,f₃⟩ := sol c hc
  have h : (b-c) • A₁ + (c-a) • A₂ + (a-b) • A₃ ∈ LinearMap.ker D := by
    simp only [LinearMap.mem_ker,map_smul,map_add,d₁,d₂,d₃]
    module
  have j := LinearMap.mem_ker.mp (hq h)
  simp only [map_add,map_smul,smul_eq_mul,f₁,f₂,f₃,eq_neg_of_add_eq_zero_left e₁,
    eq_neg_of_add_eq_zero_left e₂,eq_neg_of_add_eq_zero_left e₃] at j
  have hzero : (a-b)*(c-a)*(c-b)*r = 0 := by
    linear_combination -j
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hr) with h₁|h₂
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr ab)))
  · exact Or.inr (sub_eq_zero.mp h₂)

end LiftObstruction

theorem OMA.solution : OMA.R_mo_291268_R2.H2 := by
  intro p hp n k D q u v r hr hq X sol
  have : Fact p.Prime := ⟨hp⟩
  exact LiftObstruction.two D q u v r hr hq X sol
