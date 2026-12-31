import OMAReductions.R_arxiv_2403_17783_R3

/- Search for a single central vector instead of testing a convolution
matrix. Its right translates supply the columns of a Gram factor. -/
namespace OMA.R_arxiv_2403_17783_R3_H1_R1
open Subgroup Finset

/-- Negative translation correlations for abelian stabilizers. -/
def H1 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card H ^ 2 ≤ Nat.card T → (∀ x y : H, x * y = y * x) →
    ∃ f : T → ℝ, (∀ x y, f (x * y) = f (y * x)) ∧
      (∀ x ∈ H, x ≠ 1 → (∑ t, f t * f (t * x)) ≤ -1) ∧
      ((∑ t, f t ^ 2) + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

/-- Negative translation correlations for nonabelian stabilizers. -/
def H2 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card H ^ 2 ≤ Nat.card T → ¬ (∀ x y : H, x * y = y * x) →
    ∃ f : T → ℝ, (∀ x y, f (x * y) = f (y * x)) ∧
      (∀ x ∈ H, x ≠ 1 → (∑ t, f t * f (t * x)) ≤ -1) ∧
      ((∑ t, f t ^ 2) + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

lemma gram_nonneg {T : Type} [Fintype T] (a : T → ℝ) (u : T → T → ℝ) :
    0 ≤ ∑ x, a x * ∑ y, (∑ t, u t x * u t y) * a y := by
  suffices (∑ x, a x * ∑ y, (∑ t, u t x * u t y) * a y) =
      ∑ t, (∑ x, a x * u t x) ^ 2 by
    rw [this]
    exact sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ x, ∑ t, ∑ y, (a x * u t x) * (a y * u t y) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => by rw [sq, Fintype.sum_mul_sum]

theorem main : H1 → H2 → OMA.R_arxiv_2403_17783_R3.H1 := by
  intro h₁ h₂ T _ _ _ hn H ht hi hp hs
  obtain ⟨f,hf,hneg,hsize⟩ := Classical.byCases
    (h₁ T hn H ht hi hp hs) (h₂ T hn H ht hi hp hs)
  let k := fun x : T => ∑ t, f t * f (t * x)
  have rep (x y : T) : k (x⁻¹ * y) = ∑ t, f (t * x) * f (t * y) := by
    symm
    unfold k
    refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t => ?_
    change _ = f (t * x) * f (t * x * (x⁻¹ * y))
    rw [mul_assoc t, mul_inv_cancel_left]
  refine ⟨k,?_,?_,?_,hneg,?_⟩
  · intro x y
    unfold k
    refine Fintype.sum_equiv (MulAut.conj y).toEquiv _ _ fun t => ?_
    change _ = f (y * t * y⁻¹) * f (y * t * y⁻¹ * (y * x))
    rw [hf (y * t) y⁻¹, inv_mul_cancel_left,
      show y * t * y⁻¹ * (y * x) = y * (t * x) by group,
      hf y (t * x), mul_assoc t]
  · intro x
    calc
      k x⁻¹ = k (x⁻¹ * 1) := by rw [mul_one]
      _ = k ((1 : T)⁻¹ * x) := by
        rw [rep,rep]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      _ = k x := by rw [inv_one,one_mul]
  · intro a _ _
    simp_rw [rep]
    exact gram_nonneg a (fun t x => f (t * x))
  · simpa only [k, mul_one, sq] using hsize

end OMA.R_arxiv_2403_17783_R3_H1_R1
