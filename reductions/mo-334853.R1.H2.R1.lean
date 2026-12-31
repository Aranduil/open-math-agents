import OMAReductions.R_mo_334853_R1
import Mathlib

/-!
# A fixed elliptic curve and quadratic growth by one

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
The earlier finite reserve approach in the problem's attempts uses a different
curve for each target rank. Here the six primes can split at every stage.
For the proposed arithmetic argument see
https://github.com/mjkang-estrella/open-math-agents/blob/5988eea01dde5e9e323868b4e5e91bc5d25d6186/research/gln-applications/tower/README.md
H1 and H2 are the two arithmetic inputs, H3 rationalizes the integral
trace and H4 constructs a basis after adjoining a single direction.
-/

namespace OMA.R_mo_334853_R1_H2_R1
open scoped TensorProduct nonZeroDivisors

/-- Base descent on y² = x(x+119884)(x+270027). -/
def H1 : Prop :=
  letI : DecidableEq ℚ := Classical.decEq ℚ
  let E : WeierstrassCurve ℚ := ⟨0,119884+270027,0,119884*270027,0⟩
  ∀ x : E.toAffine.Point, ∃ a : ℤ, a ≠ 0 ∧ a • x = 0

/-- Arithmetic step. The curves in both point groups have the same
integer coefficients. In a quadratic extension the maps are inclusion
and trace. The new point lies in the trace kernel and generates it up to
division and torsion. Equality of the number of p-adic embeddings and
the degree expresses complete splitting at the six designated primes. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    letI : DecidableEq K := Classical.decEq K
    let E : WeierstrassCurve K := ⟨0,119884+270027,0,119884*270027,0⟩
    (∀ (p : ℕ) [Fact p.Prime], p ∈ ([17,41,73,137,89,241] : List ℕ) →
      ∃ e : Fin (Module.finrank ℚ K) → (K →+* ℚ_[p]), Function.Injective e) →
    ∃ (L : Type) (l : Field L),
      letI : Field L := l
      letI : DecidableEq L := Classical.decEq L
      let F : WeierstrassCurve L := ⟨0,119884+270027,0,119884*270027,0⟩
      ∃ _ : NumberField L,
        (∀ (p : ℕ) [Fact p.Prime], p ∈ ([17,41,73,137,89,241] : List ℕ) →
          ∃ e : Fin (Module.finrank ℚ L) → (L →+* ℚ_[p]), Function.Injective e) ∧
        ∃ (i : E.toAffine.Point →+ F.toAffine.Point)
          (t : F.toAffine.Point →+ E.toAffine.Point) (P : F.toAffine.Point),
          (∀ x, t (i x) = (2:ℤ) • x) ∧ t P = 0 ∧
          (∀ a : ℤ, a ≠ 0 → a • P ≠ 0) ∧
          ∀ y, t y = 0 → ∃ a b : ℤ, a ≠ 0 ∧ a • y = b • P

/-- The trace identities pass through rationalization even if the
point groups have torsion. No finite generation hypothesis is needed. -/
def H3 : Prop :=
  ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] (i : M →+ N) (t : N →+ M) (P : N),
    (∀ x, t (i x) = (2:ℤ) • x) → t P = 0 →
    (∀ a : ℤ, a ≠ 0 → a • P ≠ 0) →
    (∀ y, t y = 0 → ∃ a b : ℤ, a ≠ 0 ∧ a • y = b • P) →
    let I := i.toIntLinearMap.baseChange ℚ
    let T := t.toIntLinearMap.baseChange ℚ
    let w := (1:ℚ) ⊗ₜ[ℤ] P
    (∀ x, T (I x) = (2:ℚ) • x) ∧ T w = 0 ∧ w ≠ 0 ∧
      ∀ y, T y = 0 → ∃ a : ℚ, y = a • w

/-- A trace kernel with one generator increases the basis size by one. -/
def H4 : Prop :=
  ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (I : V →ₗ[ℚ] W) (T : W →ₗ[ℚ] V) (w : W),
    (∀ x, T (I x) = (2:ℚ) • x) → T w = 0 → w ≠ 0 →
    (∀ y, T y = 0 → ∃ a : ℚ, y = a • w) →
    ∀ n : ℕ, Nonempty (Module.Basis (Fin n) ℚ V) →
      Nonempty (Module.Basis (Fin (n+1)) ℚ W)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_334853_R1.H2 := by
  intro start step rat grow
  classical
  have tower : ∀ n : ℕ, ∃ (K : Type) (k : Field K),
      letI : Field K := k
      letI : DecidableEq K := Classical.decEq K
      let E : WeierstrassCurve K := ⟨0,119884+270027,0,119884*270027,0⟩
      ∃ _ : NumberField K,
        (∀ (p : ℕ) [Fact p.Prime], p ∈ ([17,41,73,137,89,241] : List ℕ) →
          ∃ e : Fin (Module.finrank ℚ K) → (K →+* ℚ_[p]), Function.Injective e) ∧
        Nonempty (Module.Basis (Fin n) ℚ (ℚ ⊗[ℤ] E.toAffine.Point)) := by
    intro n
    induction n with
    | zero =>
      let _ : DecidableEq ℚ := Classical.decEq ℚ
      let E : WeierstrassCurve ℚ := ⟨0,119884+270027,0,119884*270027,0⟩
      refine ⟨ℚ, inferInstance, inferInstance, ?_, ?_⟩
      · intro p hp _
        refine ⟨fun _ => algebraMap ℚ ℚ_[p], ?_⟩
        intro x y _
        apply Fin.ext
        have hx := x.isLt
        have hy := y.isLt
        have hh : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
        omega
      · have zero (x : ℚ ⊗[ℤ] E.toAffine.Point) : x = 0 := by
          obtain ⟨⟨P,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰
            (TensorProduct.mk ℤ ℚ E.toAffine.Point 1) x
          obtain ⟨a,ha,hP⟩ := start P
          have h := (IsLocalizedModule.eq_zero_iff ℤ⁰
            (TensorProduct.mk ℤ ℚ E.toAffine.Point 1) (m := P)).mpr
            ⟨⟨a,mem_nonZeroDivisors_of_ne_zero ha⟩,hP⟩
          have hx : (s.val:ℚ) • x = 0 := by
            rw [Int.cast_smul_eq_zsmul]
            exact hs.trans h
          exact (smul_eq_zero.mp hx).resolve_left (by exact_mod_cast nonZeroDivisors.coe_ne_zero s)
        let _ : Subsingleton (ℚ ⊗[ℤ] E.toAffine.Point) :=
          ⟨fun x y => (zero x).trans (zero y).symm⟩
        exact ⟨Module.Basis.empty _⟩
    | succ n ih =>
      obtain ⟨K,k,nf,pr,b⟩ := ih
      let _ : Field K := k
      let _ : NumberField K := nf
      obtain ⟨L,l,nf',pr',i,t,P,ti,tp,inf,ker⟩ := step K pr
      obtain ⟨ti',tp',inf',ker'⟩ := rat _ _ i t P ti tp inf ker
      exact ⟨L,l,nf',pr',grow _ _ _ _ _ ti' tp' inf' ker' n b⟩
  intro n _
  obtain ⟨K,k,nf,_,⟨b⟩⟩ := tower n
  let _ : Field K := k
  let _ : NumberField K := nf
  let _ : DecidableEq K := Classical.decEq K
  let E : WeierstrassCurve K := ⟨0,119884+270027,0,119884*270027,0⟩
  refine ⟨K,k,nf,E,?_,b,b.linearIndependent,b.span_eq.ge⟩
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
  norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

end OMA.R_mo_334853_R1_H2_R1
