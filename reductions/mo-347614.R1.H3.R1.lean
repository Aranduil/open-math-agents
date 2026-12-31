import OMAReductions.R_mo_347614_R1
import Mathlib

/-!
# The characteristic-two question via paired cubic twists

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
Derivation of the cubic residue test by Weil reciprocity:
https://github.com/mjkang-estrella/open-math-agents/blob/29b9039e26670f6190372c76d765d349d255dfcf/research/gln-applications/global/README.md

The same parameter works for the Artin-Schreier classes D and D+1.
The auxiliary prime has valuation 1 modulo 3, so every U=a*x^3
arising from a solution is transcendental over the constants.
-/
namespace OMA.R_mo_347614_R1_H3_R1
open IntermediateField

/-- The arithmetic input. If t^2+t=U, the two equations on r,s say
U*(r+s*t)^3=U+t in that quadratic algebra. Equivalently the ratio
t/(t+1) is a cube. The residue tests apply simultaneously to both twists. -/
def H1 : Prop :=
  ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra (RatFunc k) K]
    [CharP K 2] [Algebra k K] [IsScalarTower k (RatFunc k) K], FunctionField k K →
    ∃ a D : K, a ≠ 0 ∧ ∀ c x z : K, (c = D ∨ c = D+1) →
      z^2+z+c = a*x^3 →
      let U := a*x^3
      Transcendental k U ∧ ∃ r s : K,
        U*(r^3 + r*s^2*U + s^3*U) = U ∧
        U*(r^2*s + r*s^2 + s^3*(1+U)) = 1

/-- Passing from a cubic residue test to a cubic trace equation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (U r s : K),
    U*(r^3 + r*s^2*U + s^3*U) = U →
    U*(r^2*s + r*s^2 + s^3*(1+U)) = 1 →
    ∃ v : K, U*(v^3+v) = 1

/-- The trace gives a solution in the other twist with a prescribed
rational map relating the two arguments. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (a c x z v : K),
    z^2+z+c = a*x^3 → a*x^3*(v^3+v) = 1 →
    ∃ x' z' : K, (z')^2+z'+(c+1) = a*x'^3 ∧ a*x'^3 ≠ 0 ∧
      (a*x^3)*(a*x'^3)^2 = (a*x'^3+1)^3

/-- The degree strictly decreases on the inverse correspondence. -/
def H4 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra (RatFunc k) K]
    [Algebra k K] [IsScalarTower k (RatFunc k) K], FunctionField k K →
    ∀ U V : K, Transcendental k U → V ≠ 0 → U*V^2 = (V+1)^3 →
      Module.finrank k⟮V⟯ K < Module.finrank k⟮U⟯ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_347614_R1.H3 := by
  intro sel trace step decrease k K _ _ _ _ _ hK
  let : Algebra k K := Algebra.compHom K (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a,D,ha,h⟩ := sel k K hK
  right
  refine ⟨a,0,D*a^2,ha,?_⟩
  intro X z hz
  let goal (n : ℕ) : Prop := ∃ c x z : K, (c = D ∨ c = D+1) ∧
    z^2+z+c = a*x^3 ∧ n = Module.finrank k⟮a*x^3⟯ K
  have h₀ : ∃ n, goal n := by
    refine ⟨_,D,X/a,z,Or.inl rfl,?_,rfl⟩
    rw [hz]
    have e : (2:K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
    field_simp
    linear_combination D*a^2*e
  classical
  obtain ⟨c,x,w,hc,hw,hm⟩ := Nat.find_spec h₀
  obtain ⟨hu,r,s,hr,hs⟩ := h c x w hc hw
  obtain ⟨v,hv⟩ := trace K _ r s hr hs
  obtain ⟨y,t,he,hy,rel⟩ := step K a c x w v hw hv
  have hc' : c+1 = D ∨ c+1 = D+1 := by
    rcases hc with rfl | rfl
    · exact Or.inr rfl
    · left
      have e : (2:K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
      linear_combination e
  have hle : Nat.find h₀ ≤ Module.finrank k⟮a*y^3⟯ K :=
    Nat.find_min' h₀ ⟨c+1,y,t,hc',he,rfl⟩
  rw [hm] at hle
  exact (not_lt_of_ge hle) (decrease k K hK _ _ hu hy rel)

end OMA.R_mo_347614_R1_H3_R1
