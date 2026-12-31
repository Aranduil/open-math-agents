import OMAReductions.R_wp_nakai_conjecture_R2

-- Credit: @qixingyiguan
namespace OMA.R_wp_nakai_conjecture_R2_H1_R1

open OMA.S_wp_nakai_conjecture

private noncomputable def FirstGenerated (A : Type) [CommRing A] [Algebra ℂ A] :=
  Algebra.adjoin ℂ {D : Module.End ℂ A | HasOrderAtMost 1 D}

/-- The operator-theoretic obstruction: failure of projectivity should
give a higher-order operator whose top order cannot be removed by words
in first-order operators. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    ¬ Module.Projective A (KaehlerDifferential ℂ A) →
    ∃ (n : ℕ) (D : Module.End ℂ A), HasOrderAtMost (n + 2) D ∧
      ∀ E ∈ FirstGenerated A, ¬ HasOrderAtMost (n + 1) (D - E)

/-- A geometric question independent of differential operators. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    Module.Projective A (KaehlerDifferential ℂ A) →
    Subsingleton (Algebra.H1Cotangent ℂ A)

variable {A : Type} [CommRing A] [Algebra ℂ A]

private theorem first_iff (D : Module.End ℂ A) :
    HasOrderAtMost 1 D ↔ ∃ (a : A) (d : Derivation ℂ A A),
      D = Algebra.lmul ℂ A a + d.toLinearMap := by
  constructor
  · intro h
    let L := D - Algebra.lmul ℂ A (D 1)
    have rule (a b : A) : L (a*b) = a • L b + b • L a := by
      obtain ⟨c, hc⟩ := h a
      have comm (z : A) : D (a*z) - a * D z = c*z :=
        DFunLike.congr_fun hc z
      have ha := comm 1
      rw [mul_one, mul_one] at ha
      have hab := comm b
      rw [← ha] at hab
      change D (a*b) - D 1 * (a*b) = a * (D b - D 1 * b) + b * (D a - D 1 * a)
      rw [sub_eq_iff_eq_add.mp hab]
      ring
    have one : L 1 = 0 := by
      change D 1 - D 1 * 1 = 0
      rw [mul_one, sub_self]
    exact ⟨D 1, ⟨L,one,rule⟩, (add_sub_cancel _ _).symm⟩
  · rintro ⟨a,d,rfl⟩ b
    refine ⟨d b, ?_⟩
    ext z
    change (a * (b*z) + d (b*z)) - b * (a*z + d z) = d b * z
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    ring

private theorem first_eq (A : Type) [CommRing A] [Algebra ℂ A] :
    FirstGenerated A = generatedByDerivations A := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro D hD
    obtain ⟨a,d,rfl⟩ := (first_iff D).mp hD
    exact (generatedByDerivations A).add_mem
      (Algebra.subset_adjoin (Or.inl ⟨a,rfl⟩))
      (Algebra.subset_adjoin (Or.inr ⟨d,rfl⟩))
  · apply Algebra.adjoin_le
    rintro D (⟨a,rfl⟩ | ⟨d,rfl⟩)
    · apply Algebra.subset_adjoin
      exact (first_iff _).mpr ⟨a,0,by simp⟩
    · apply Algebra.subset_adjoin
      exact (first_iff _).mpr ⟨0,d,by simp⟩

private theorem zero_order (n : ℕ) : HasOrderAtMost n (0 : Module.End ℂ A) := by
  induction n with
  | zero => exact ⟨0,(map_zero _).symm⟩
  | succ n ih =>
    intro a
    rw [zero_mul, mul_zero, sub_zero]
    exact ih

theorem main : H1 → H2 → OMA.R_wp_nakai_conjecture_R2.H1 := by
  intro obs vanish A _ _ _ _ _ gen
  have proj : Module.Projective A (KaehlerDifferential ℂ A) := by
    by_contra bad
    obtain ⟨n,D,hd,impossible⟩ := obs A bad
    have hm : D ∈ FirstGenerated A := by rw [first_eq]; exact gen _ D hd
    apply impossible D hm
    rw [sub_self]
    exact zero_order _
  exact ⟨⟨proj,vanish A proj⟩,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end OMA.R_wp_nakai_conjecture_R2_H1_R1
