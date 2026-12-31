import OMAReductions.R_oeis_a385881_R1
import Mathlib

/-!
# A385881, upper bounds by rational roots of quartics

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

H1 is finite generation, the classical Mordell-Weil input. H2 is a
covering problem in rational coordinates. Only the nonzero differences
need a root test. H3 counts residue classes in the free quotient, and
H4 recovers a rational half from the root. In the last step a rational
abscissa suffices because our cubics have no rational root.
-/
namespace OMA.R_oeis_a385881_R1_H2_R1
open OMA.S_oeis_a385881 WeierstrassCurve

def H1 : Prop :=
  ∀ i : Fin publishedTail.length, Module.Finite ℤ (curve (43+i.val)).Point

def H2 : Prop :=
  ∀ i : Fin publishedTail.length,
    let n := 43+i.val
    ∃ R : Fin (2^(publishedTail.get i)) → (curve n).Point,
      ∀ P : (curve n).Point, ∃ j, ∀ (u v : ℚ) (h : (curve n).Nonsingular u v),
        P - R j = Affine.Point.some u v h →
        ∃ x : ℚ, x^4 + 2*n*x^2 + 8*n*x + (n:ℚ)^2 = 4*u*(x^3-n*x-n)

def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G], Module.Finite ℤ G →
    ∀ (t : ℕ) (R : Fin (2^t) → G), (∀ P : G, ∃ j Q, P - R j = Q + Q) →
      Module.rank ℤ G ≤ (t : Cardinal)

def H4 : Prop :=
  ∀ n : ℕ, 43 ≤ n → ∀ (u v : ℚ) (h : (curve n).Nonsingular u v),
    (∃ x : ℚ, x^4 + 2*n*x^2 + 8*n*x + (n:ℚ)^2 = 4*u*(x^3-n*x-n)) →
    ∃ Q : (curve n).Point, Affine.Point.some u v h = Q + Q

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a385881_R1.H2 := by
  intro finite roots count half i
  obtain ⟨R,cover⟩ := roots i
  apply count _ (finite i) _ R
  intro P
  obtain ⟨j,hj⟩ := cover P
  use j
  cases e : P - R j with
  | zero => exact ⟨0,(zero_add _).symm⟩
  | some u v h => exact half _ (by omega) u v h (hj u v h e)

end OMA.R_oeis_a385881_R1_H2_R1
