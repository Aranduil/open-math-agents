import OMAReductions.R_arxiv_2603_24915_R1_H2_R1
import Mathlib

/-!
# The simultaneous torsion sieve as the complement of a union of subgroups

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
Index by pairs of nonzero points killed by a common small prime.
Finite torsion at the chosen level makes this a finite index set.
Openness follows by fixing the two coordinates of a point in the Krull topology.
-/

noncomputable section
open WeierstrassCurve OMA.S_arxiv_2603_24915 Filter Topology
open scoped Classical
namespace CommonStabilizers

abbrev G := Qbar ≃ₐ[ℚ] Qbar

abbrev act (E : WeierstrassCurve ℚ) (σ : G) : Points E →+ Points E :=
  Affine.Point.map (W' := E) σ.toAlgHom

theorem combine (E : WeierstrassCurve ℚ) (g h : G) (P : Points E) :
    act E (g * h) P = act E g (act E h P) := by
  cases P <;> rfl

theorem undo (E : WeierstrassCurve ℚ) (g : G) (P : Points E) :
    act E g⁻¹ (act E g P) = P := by
  rw [← combine, inv_mul_cancel]
  cases P <;> rfl

def stab (E : WeierstrassCurve ℚ) (P : Points E) : Subgroup G where
  carrier := {g | act E g P = P}
  one_mem' := by change act E 1 P = P; cases P <;> rfl
  mul_mem' {x y} hx hy := by
    change act E (x*y) P = P
    rw [combine,show act E y P = P from hy]
    exact hx
  inv_mem' {x} hx := by
    change act E x⁻¹ P = P
    have t := undo E x P
    rw [show act E x P = P from hx] at t
    exact t

theorem opened (E : WeierstrassCurve ℚ) (P : Points E) :
    IsOpen (stab E P : Set G) := by
  apply isOpen_iff_mem_nhds.mpr
  intro σ hσ
  change act E σ P = P at hσ
  cases P with
  | zero => exact Filter.mem_of_superset Filter.univ_mem (fun _ _ => rfl)
  | some x y h =>
    have fix (z : Qbar) : ∀ᶠ τ : G in 𝓝 σ, τ z = σ z := by
      have al : Algebra.IsAlgebraic ℚ Qbar := by
        convert AlgebraicClosure.isAlgebraic ℚ using 1
        · rfl
        exact Subsingleton.elim _ _
      have : Algebra.IsIntegral ℚ Qbar := Algebra.IsAlgebraic.isIntegral
      filter_upwards [((stabilizer_isOpen_of_isIntegral (K := ℚ) z).preimage
        (continuous_const_mul σ⁻¹)).mem_nhds (x := σ) (by simp)] with τ hτ
      change σ.symm (τ z) = z at hτ
      exact (AlgEquiv.symm_apply_eq σ).mp hτ
    filter_upwards [fix x,fix y] with τ hx hy
    apply Eq.trans _ hσ
    simp [act, Affine.Point.map_some,hx,hy]

variable {m : ℕ}

def move (E : WeierstrassCurve ℚ) (g : G) (x : Torsion E m) : Torsion E m :=
  ⟨act E g x.val,by rw [← map_nsmul,x.property,map_zero]⟩

theorem rotate (E : WeierstrassCurve ℚ) (m ℓ : ℕ) (a b : G) :
    HasFixedTorsion (E := E) (d := m) (fun x => act E (a*b) x.val) ℓ →
    HasFixedTorsion (E := E) (d := m) (fun x => act E (b*a) x.val) ℓ := by
  rintro ⟨x,nz,d,fix⟩
  refine ⟨move E b x,?_,?_,?_⟩
  · intro h
    change act E b x.val = 0 at h
    exact nz (by rw [← undo E b x.val,h,map_zero])
  · change ℓ • act E b x.val = 0
    rw [← map_nsmul,d,map_zero]
  · change act E (a*b) x.val = x.val at fix
    change act E (b*a) (act E b x.val) = act E b x.val
    rw [combine, ← combine E a b,fix]

theorem image_finite (E F : WeierstrassCurve ℚ) (m : ℕ)
    [Finite (Torsion E m)] [Finite (Torsion F m)] :
    Finite (OMA.S_arxiv_2603_24915.image E F m) := by
  let A := (Torsion E m → Torsion E m) × (Torsion F m → Torsion F m)
  let point := fun a : A => ((fun x => (a.1 x).val),(fun x => (a.2 x).val))
  suffices h : OMA.S_arxiv_2603_24915.image E F m ⊆ Set.range point from
    ((Set.finite_range point).subset h).to_subtype
  rintro _ ⟨g,rfl⟩
  exact ⟨(move E g,move F g),rfl⟩

end CommonStabilizers
open CommonStabilizers

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H2_R1.H3 := by
  intro E F n fe ff I r P
  have pair {x y : G} (h : r x = r y) :
      (∀ a : Torsion E n.factorial, act E x a.val = act E y a.val) ∧
      (∀ b : Torsion F n.factorial, act F x b.val = act F y b.val) :=
    ⟨congrFun (congrArg (fun a : I => a.val.1) h),
      congrFun (congrArg (fun a : I => a.val.2) h)⟩
  have cyc (σ τ : G) (h : P (r (σ*τ))) : P (r (τ*σ)) :=
    fun ℓ q k a => h ℓ q k
      ⟨rotate E _ ℓ τ σ a.1,rotate F _ ℓ τ σ a.2⟩
  refine ⟨image_finite E F _,?_,fun σ τ => ⟨cyc σ τ,cyc τ σ⟩,?_⟩
  · intro x y h g
    apply Subtype.ext
    apply Prod.ext
    · funext a
      change act E (x*g) a.val = act E (y*g) a.val
      rw [combine,combine]
      exact (pair h).1 (move E g a)
    · funext b
      change act F (x*g) b.val = act F (y*g) b.val
      rw [combine,combine]
      exact (pair h).2 (move F g b)
  · let J := {z : Torsion E n.factorial × Torsion F n.factorial //
      ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ n ∧ z.1.val ≠ 0 ∧ ℓ • z.1.val = 0 ∧
        z.2.val ≠ 0 ∧ ℓ • z.2.val = 0}
    let U := fun j : J => stab E j.val.1.val ⊓ stab F j.val.2.val
    refine ⟨J,inferInstance,U,fun j => (opened E _).inter (opened F _),?_,?_⟩
    · rintro j x y h ⟨e,f⟩
      exact ⟨((pair h).1 j.val.1).symm.trans e,((pair h).2 j.val.2).symm.trans f⟩
    · intro σ
      constructor
      · intro s j h
        obtain ⟨ℓ,q,k,ne,de,nf,df⟩ := j.property
        exact s ℓ q k ⟨⟨j.val.1,ne,de,h.1⟩,⟨j.val.2,nf,df,h.2⟩⟩
      · rintro s ℓ q k ⟨⟨a,u,v,w⟩,⟨b,i,j,l⟩⟩
        exact s ⟨(a,b),ℓ,q,k,u,v,i,j⟩ ⟨w,l⟩
