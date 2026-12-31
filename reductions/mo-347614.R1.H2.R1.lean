import OMAReductions.R_mo_347614_R1
import Mathlib

/-!
# Quadratic twists of a constant irreducible cubic
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

The simultaneous residue tests giving H1 are described in
https://github.com/mjkang-estrella/open-math-agents/blob/df25f899327a9b29f846d4be6dd5146697ab75b6/research/gln-applications/global/Odd.md
-/
namespace OMA.R_mo_347614_R1_H2_R1
open IntermediateField

/-- Arithmetic input in Weierstrass coordinates. In the construction M is
the constant cubic extension, F is its full constant subfield, and a,b,c
are the three constant roots scaled by the chosen squareclass. The
square assertion comes from the residue tests and Weil reciprocity. -/
def H1 : Prop :=
  ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra (RatFunc k) K],
    FunctionField k K → (2:K) ≠ 0 →
    ∃ A B C : K, (⟨0,A,0,B,C⟩ : WeierstrassCurve K).Δ ≠ 0 ∧
    ∃ (M : Type) (_ : Field M) (ι : K →+* M) (σ : M ≃+* M) (F : Subfield M) (a b c : M),
      (∀ z : M, σ (σ (σ z)) = z) ∧ (∀ z : M, σ z = z ↔ ∃ u : K, ι u = z) ∧
      σ a = b ∧ σ b = c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (c-a)/(b-a) ∈ F ∧
      (∀ x : K, ι (x^3+A*x^2+B*x+C) = (ι x-a)*(ι x-b)*(ι x-c)) ∧
      ∀ x y : K, y^2 = x^3+A*x^2+B*x+C →
        ι x ≠ b ∧ (∃ r : M, r^2 = ι x-a) ∧
        Transcendental F ((ι x-a)/(ι x-b)) ∧
        FiniteDimensional F⟮(ι x-a)/(ι x-b)⟯ M

/-- Cyclic descent of the symmetric formulas for a half point. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] (ι : K →+* M) (σ : M ≃+* M)
    (a b c r : M) (x : K), (∀ z : M, σ (σ (σ z)) = z) →
    (∀ z : M, σ z = z ↔ ∃ u : K, ι u = z) →
    σ a = b → σ b = c → r^2 = ι x-a →
    ∃ (s t : M) (x' y' : K), s^2 = ι x-b ∧ t^2 = ι x-c ∧
      ι x' = ι x + r*s+s*t+t*r ∧
      ι (y'^2) = (ι x'-a)*(ι x'-b)*(ι x'-c)

/-- A square in the smaller-degree rational subfield. Only the cross
ratio of the three roots has to be constant. -/
def H3 : Prop :=
  ∀ (M : Type) [Field M] (F : Subfield M) (a b c x y r s t : M),
    (2:M) ≠ 0 → a ≠ b → b ≠ c → a ≠ c → (c-a)/(b-a) ∈ F → x ≠ b →
    r^2 = x-a → s^2 = x-b → t^2 = x-c → y = x+r*s+s*t+t*r →
    ∃ w ∈ F⟮(y-a)/(y-b)⟯, w^2 = (x-a)/(x-b)

/-- An element transcendental over F has no square root in the rational
function field it generates. An extension containing one has smaller index. -/
def H4 : Prop :=
  ∀ (M : Type) [Field M] (F : Subfield M) (U V : M),
    Transcendental F U → FiniteDimensional F⟮U⟯ M →
    (∃ w ∈ F⟮V⟯, w^2 = U) → Module.finrank F⟮V⟯ M < Module.finrank F⟮U⟯ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_347614_R1.H2 := by
  intro sel half square decrease k K _ _ _ _ hK h2
  obtain ⟨A,B,C,hd,M,inst,ι,σ,F,a,b,c,hσ,fix,hb,hc,hab,hbc,hac,hl,f,test⟩ :=
    sel k K hK h2
  refine ⟨A,B,C,hd,?_⟩
  intro x y he
  let I := fun X : K => Module.finrank F⟮(ι X-a)/(ι X-b)⟯ M
  let goal (n : ℕ) : Prop := ∃ X Y : K, Y^2 = X^3+A*X^2+B*X+C ∧ n = I X
  have hex : ∃ n, goal n := ⟨_,x,y,he,rfl⟩
  classical
  obtain ⟨X,Y,h,e⟩ := Nat.find_spec hex
  obtain ⟨hne,⟨r,hr⟩,hu,hfin⟩ := test X Y h
  obtain ⟨s,t,X',Y',hs,ht,hX',hY'⟩ := half K M ι σ a b c r X hσ fix hb hc hr
  have h' : Y'^2 = X'^3+A*X'^2+B*X'+C := ι.injective (hY'.trans (f X').symm)
  have hmin : Nat.find hex ≤ I X' := Nat.find_min' hex ⟨X',Y',h',rfl⟩
  rw [e] at hmin
  have hM : (2:M) ≠ 0 := by
    intro h₀
    apply h2
    apply ι.injective
    simpa only [map_ofNat,map_zero] using h₀
  exact (not_lt_of_ge hmin) (decrease M F _ _ hu hfin
    (square M F a b c (ι X) (ι X') r s t hM hab hbc hac hl hne hr hs ht hX'))

end OMA.R_mo_347614_R1_H2_R1
