import Mathlib

/-!
# An upper asymptotic in the pinched Cheeger problem

Source: https://mathoverflow.net/questions/463561 (macbeth)
Credit: @asternberg

For fixed even n ≥ 2 this gives log(number of diffeomorphism types)
= O_n(δ^(-n/2)). We give the metric entropy theorem in a form applying
also beyond the pinched class. The geometric inputs for its application
are the following classical results.

* Hopf–Rinow gives geodesics. Bonnet–Myers gives diameter ≤ π/√δ.
* Bishop–Gromov gives the local packing bound. The disjoint balls of
  radius r/2 lie in B(x,(m+1/2)r). The latter lies in every ball about
  a selected center of radius (2m+1/2)r, so each small ball accounts
  for at least (4m+1)^(-n) of its volume.
* By Klingenberg the injectivity radius is at least π (positive
  curvature, even dimension and orientability). Thus Proposition 1.7 of
  Fefferman–Ivanov–Kurylev–Lassas–Narayanan, arXiv:1508.00674, gives
  fixed thresholds for quasi-isometry implying diffeomorphism. Choose
  R large, then s small, so that the multiplicative and additive errors
  below are strictly within the two thresholds, independently of δ.

Take one representative per type. The theorem bounds any family
separated at these thresholds. It includes the packing-to-entropy
argument, the quasi-isometries in both directions and the dependence
on δ. Comparison geometry and smooth stability are used externally.
-/

namespace OMA.S_mo_463561
open Real
noncomputable section

def comparison (n : ℕ) (δ : ℝ) (X : Type) [MetricSpace X] : Prop :=
  Nonempty X ∧
  (∀ x y : X, dist x y ≤ π / √δ) ∧
  (∀ x y : X, ∀ a : ℝ, 0 < a → a < dist x y →
    ∃ z : X, dist x z = a ∧ dist z y = dist x y - a) ∧
  ∀ (r : ℝ), 0 < r → ∀ (S : Finset X),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y) →
    ∀ (x : X) (m : ℕ), (∀ y ∈ S, dist x y ≤ (m:ℝ)*r) → S.card ≤ (4*m+1)^n

def near (R : ℕ) (s : ℝ) (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∃ f : X → Y,
    (∀ y, ∃ x, dist (f x) y ≤ (R+3:ℝ)*s) ∧
    (∀ x z, dist (f x) (f z) ≤ (1 + 2/((R:ℝ)-2))*dist x z + (R+3:ℝ)*s) ∧
    (∀ x z, dist x z ≤ (1 + 2/((R:ℝ)-2))*dist (f x) (f z) + (R+3:ℝ)*s)

theorem main :
    ∀ n R : ℕ, 1 ≤ n → 4 ≤ R → ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ (I : Type) (X : I → Type) [∀ i, MetricSpace (X i)],
    (∀ i, comparison n δ (X i)) →
    (∀ i j, near R s (X i) (X j) → near R s (X j) (X i) → i = j) →
    Finite I ∧ (Nat.card I : ℝ) ≤ exp (C * (1 / √δ)^n) := by
  sorry

end
end OMA.S_mo_463561
