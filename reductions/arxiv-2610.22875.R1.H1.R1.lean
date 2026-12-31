import OMAReductions.R_arxiv_2610_22875_R1

/-!
A rank certificate for full configurations with a single missing extremal edge.
Use independent cell variables first. Adding a linear combination of rectangle
minors changes the quadratic form on these variables but preserves its value
on every matrix of products. A low rank positive semidefinite representative
then gives a shorter bilinear decomposition.
-/

namespace OMA.R_arxiv_2610_22875_R1_H1_R1

open OMA.S_arxiv_2610_22875

/-- Find a low rank positive semidefinite completion modulo rectangle minors. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → limitedHoleCount m n = 5 →
    ∀ G : Configuration m n,
      (occupied G).card = G.single.card + 2 * G.double.card →
      NoFourCycle G.single → G.single.card + 1 = zarankiewicz m n →
      (occupied G).card = m * n →
    ∃ Q : Matrix (Cell m n) (Cell m n) ℝ, Q.PosSemidef ∧ Q.rank < length G ∧
    ∃ w : Cell m n → Cell m n → ℝ, ∀ z : Cell m n → ℝ,
      (∑ a, ∑ b, Q a b * z a * z b) =
        ((∑ a ∈ G.single, (z a)^2) + ∑ e ∈ G.double, (z e.1 + z e.2)^2) +
        ∑ a, ∑ b, w a b * (z a * z b - z (a.1,b.2) * z (b.1,a.2))

/-- Use exactly the rank many linear forms in a real Gram factorization. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (Q : Matrix ι ι ℝ), Q.PosSemidef →
    ∃ U : Fin Q.rank → ι → ℝ, ∀ z : ι → ℝ,
      (∑ a, ∑ b, Q a b * z a * z b) = ∑ r, (∑ a, U r a * z a)^2

theorem main : H1 → H2 → OMA.R_arxiv_2610_22875_R1.H1 := by
  intro completion factor m n hm hn holes G hG deficit full
  obtain ⟨Q,hQ,hr,w,hw⟩ := completion m n hm hn holes G hG.1 hG.2.1 deficit full
  obtain ⟨U,hU⟩ := factor (Cell m n) Q hQ
  exfalso
  apply hG.2.2 Q.rank hr
  refine ⟨fun r => Matrix.of (fun i j => U r (i,j)), ?_⟩
  intro x y
  let z (a : Cell m n) := x a.1 * y a.2
  have vanish : (∑ a, ∑ b, w a b * (z a * z b - z (a.1,b.2) * z (b.1,a.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    dsimp [z]
    ring
  have eval := hw z
  rw [vanish, add_zero, hU z] at eval
  unfold displayedForm
  refine eval.symm.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  simp only [z, Matrix.of_apply, mul_assoc]

end OMA.R_arxiv_2610_22875_R1_H1_R1
