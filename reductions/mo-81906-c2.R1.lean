import OMAStatements.S_mo_81906_c2

/-!
# Reduction of decidability of polynomial zeros in finitely generated subgroups of C*

Separates the constant-polynomial case (k = 0) and the trivial-subgroup
case (r = 0) from the general decidability problem.
-/

namespace OMA.R_mo_81906_c2_R1

open OMA.S_mo_81906_c2

def H1 : Prop :=
  ∀ (r : ℕ) (γ : Fin r → ℂˣ) (p : PolyCode 0),
    HasZero γ p ↔ evalCode p (fun _ => (1 : ℂ)) = 0

def H2 : Prop :=
  ∀ (γ : Fin 0 → ℂˣ) (k : ℕ) (p : PolyCode k),
    HasZero γ p ↔ evalCode p (fun _ => (1 : ℂ)) = 0

def H3 : Prop :=
  ∀ (r : ℕ) (γ : Fin r → ℂˣ),
    (∀ p : PolyCode 0, HasZero γ p ↔ evalCode p (fun _ => (1 : ℂ)) = 0) →
    (∀ (γ0 : Fin 0 → ℂˣ) (k : ℕ) (p : PolyCode k),
      HasZero γ0 p ↔ evalCode p (fun _ => (1 : ℂ)) = 0) →
    ∃ program : Nat.Partrec.Code, ∀ (k : ℕ) (p : PolyCode k),
      ∃ b : Bool, b.toNat ∈ program.eval (inputCode p) ∧
        (b = true ↔ HasZero γ p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_81906_c2.main := by
  intro h1 h2 h3 r γ
  exact h3 r γ (h1 r γ) h2

end OMA.R_mo_81906_c2_R1
