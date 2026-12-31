import OMAStatements.S_mse_1726236_c2

namespace OMA.R_mse_1726236_c2_R1

open Filter OMA.S_mse_1726236_c2

def H1 : Prop :=
  ∀ x : ℝ, 1 ≤ mertensProduct x

def H2 : Prop :=
  ∀ x y : ℝ, x ≤ y → mertensProduct x ≤ mertensProduct y

def H3 : Prop :=
  (∀ x : ℝ, 1 ≤ mertensProduct x) →
  (∀ x y : ℝ, x ≤ y → mertensProduct x ≤ mertensProduct y) →
  (⊥ : EReal) < liminf (fun x : ℝ => (scaledError x : EReal)) atTop ∧
    liminf (fun x : ℝ => (scaledError x : EReal)) atTop < 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_1726236_c2.main := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_mse_1726236_c2_R1
