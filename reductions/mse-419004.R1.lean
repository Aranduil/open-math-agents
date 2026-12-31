import OMAStatements.S_mse_419004

namespace OMA.R_mse_419004_R1

open OMA.S_mse_419004

def H1 : Prop :=
  ∀ x : ℕ, x.Prime → (x + 2).Prime →
    0 < (x : ℤ) ^ 2 + 2 * (x : ℤ) ∧ IsSemiprime ((x : ℤ) ^ 2 + 2 * (x : ℤ)).toNat

def H2 : Prop :=
  ∀ x : ℤ, 0 < x ^ 2 + 2 * x →
    0 < (-(x + 2)) ^ 2 + 2 * (-(x + 2)) ∧
      (-(x + 2)) ^ 2 + 2 * (-(x + 2)) = x ^ 2 + 2 * x

def H3 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_419004.main := by
  intro h1 _h2 h3
  have hinj : Function.Injective (fun p : ℕ => (p : ℤ)) := Int.ofNat_injective
  have himg : ((fun p : ℕ => (p : ℤ)) '' {p : ℕ | p.Prime ∧ (p + 2).Prime}).Infinite :=
    h3.image (hinj.injOn)
  refine himg.mono ?_
  rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
  exact h1 p hp hp2

end OMA.R_mse_419004_R1
