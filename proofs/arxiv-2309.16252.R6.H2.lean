import OMAReductions.R_arxiv_2309_16252_R6
import Mathlib

/- Source: @brennanmceachran, problem-board note 1783360, central lifting of fixed commutator words. -/
namespace NikolovCover
open Subgroup
open scoped commutatorElement
variable {E H : Type} [Group E] [Group H] (π : E →* H)
  (hc : π.ker ≤ center E)
include hc
theorem same_bracket {a A b B : E} (ha : π a = π A) (hb : π b = π B) :
    ⁅a,b⁆ = ⁅A,B⁆ := by
  let z := a⁻¹*A
  let t := b⁻¹*B
  have hz : z ∈ center E := hc (by change π (a⁻¹*A) = 1; simp [ha])
  have ht : t ∈ center E := hc (by change π (b⁻¹*B) = 1; simp [hb])
  have Aeq : A = a*z := by simp [z]
  have Beq : B = b*t := by simp [t]
  rw [Aeq, Beq, commutatorElement_mul_left_eq_conj_mul,
    commutatorElement_eq_one_iff_mul_comm.mpr ((mem_center_iff.mp hz _).symm)]
  simp only [mul_one, mul_inv_cancel, one_mul]
  rw [commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp ht _)]
  simp [mul_assoc]

theorem same_words {F : Type} [Group F] (f g : F →* E) (h : π.comp f = π.comp g) :
    _root_.commutator F ≤ f.eqLocus g := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  change f ⁅a,b⁆ = g ⁅a,b⁆
  rw [map_commutatorElement,map_commutatorElement]
  exact same_bracket π hc (DFunLike.congr_fun h a) (DFunLike.congr_fun h b)

theorem surj_of_central {F : Type} [Group F] (f : F →* E)
    (hs : Function.Surjective (π.comp f)) (hp : _root_.commutator E = ⊤) : Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hp,commutator_def,Subgroup.commutator_le]
  intro a _ b _
  obtain ⟨x,hx⟩ := hs (π a)
  obtain ⟨y,hy⟩ := hs (π b)
  exact ⟨⁅x,y⁆,(map_commutatorElement f x y).trans (same_bracket π hc hx hy)⟩

theorem word_lift {I : Type} (w : I → FreeGroup I) (hw : ∀ i,w i ∈ _root_.commutator (FreeGroup I))
    (hπ : Function.Surjective π) (hp : _root_.commutator E = ⊤) (g : I → H)
    (hs : Function.Surjective (FreeGroup.lift g)) (hg : ∀ i,FreeGroup.lift g (w i) = g i) :
    ∃ e : I → E, (∀ i,π (e i) = g i) ∧ Function.Surjective (FreeGroup.lift e) ∧
      ∀ i,FreeGroup.lift e (w i) = e i := by
  choose a ha using fun i => hπ (g i)
  let e i := FreeGroup.lift a (w i)
  have h1 : π.comp (FreeGroup.lift a) = FreeGroup.lift g := by ext i; simp [ha]
  have he (i) : π (e i) = g i := (DFunLike.congr_fun h1 (w i)).trans (hg i)
  have h2 : π.comp (FreeGroup.lift e) = FreeGroup.lift g := by ext i; simp [he]
  exact ⟨e,he,surj_of_central π hc _ (h2.symm ▸ hs) hp,
    fun i => same_words π hc _ _ (h2.trans h1.symm) (hw i)⟩
end NikolovCover

namespace PerfectBudget

/-- A target may choose its own generating tuple and its own balanced words. -/
def Budget (r L : ℕ) (H : Type) [Group H] : Prop :=
  ∃ (g : Fin r → H) (w : Fin r → FreeGroup (Fin r)),
    Function.Surjective (FreeGroup.lift g) ∧ ∀ i,
      w i ∈ commutator _ ∧ FreeGroup.norm (w i) ≤ L ∧ FreeGroup.lift g (w i) = g i

abbrev Word (r L : ℕ) := {w : FreeGroup (Fin r) // w ∈ commutator _ ∧ FreeGroup.norm w ≤ L}

instance finiteWord (r L : ℕ) : Finite (Word r L) := by
  let T := {l : List (Fin r × Bool) // l.length ≤ L}
  let _ : Finite T := (List.finite_length_le (Fin r × Bool) L).to_subtype
  let f (w : Word r L) : T := ⟨w.val.toWord,w.property.2⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (FreeGroup.toWord_injective (congrArg Subtype.val h))

theorem table_iff {r L : ℕ} {H : Type} [Group H] : Budget r L H ↔
    ∃ (t : Fin r → Word r L) (g : Fin r → H), Function.Surjective (FreeGroup.lift g) ∧
      ∀ i, FreeGroup.lift g (t i).val = g i := by
  constructor
  · rintro ⟨g,w,hs,hw⟩
    exact ⟨fun i => ⟨w i,(hw i).1,(hw i).2.1⟩,g,hs,fun i => (hw i).2.2⟩
  · rintro ⟨t,g,hs,ht⟩
    exact ⟨g,fun i => (t i).val,hs,fun i => ⟨(t i).property.1,(t i).property.2,ht i⟩⟩

end PerfectBudget

namespace PerfectBudget

/-- The quotient of a perfect group by its center is centerless. -/
theorem center_quotient_center_eq_bot {H : Type} [Group H]
    (hH : commutator H = ⊤) : Subgroup.center (H ⧸ Subgroup.center H) = ⊥ := by
  let π := QuotientGroup.mk' (Subgroup.center H)
  have hker : π.ker = Subgroup.center H := QuotientGroup.ker_mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  obtain ⟨a, rfl⟩ := hπ z
  let conj : H →* H := (MulAut.conj a).toMonoidHom
  have hcomp : π.comp conj = π.comp (MonoidHom.id H) := by
    apply MonoidHom.ext
    intro b
    change π (a * b * a⁻¹) = π b
    rw [map_mul, map_mul, map_inv, ← Subgroup.mem_center_iff.mp hz (π b)]
    simp [mul_assoc]
  have hagree : commutator H ≤ conj.eqLocus (MonoidHom.id H) :=
    NikolovCover.same_words π hker.le conj (MonoidHom.id H) hcomp
  have ha : a ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro b
    have hb : b ∈ commutator H := by rw [hH]; exact Subgroup.mem_top _
    have hconj : a * b * a⁻¹ = b := hagree hb
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  have hak : a ∈ π.ker := hker.symm ▸ ha
  exact hak

/-- Passing to the center quotient of a perfect group preserves the budget with the same words. -/
theorem budget_iff_quotient_center {r L : ℕ} {H : Type} [Group H]
    (hH : commutator H = ⊤) : Budget r L H ↔ Budget r L (H ⧸ Subgroup.center H) := by
  let π := QuotientGroup.mk' (Subgroup.center H)
  have hker : π.ker ≤ Subgroup.center H := (QuotientGroup.ker_mk' (Subgroup.center H)).le
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  constructor
  · rintro ⟨g, w, hs, hw⟩
    let g' := π ∘ g
    have hcomp : FreeGroup.lift g' = π.comp (FreeGroup.lift g) := by
      ext i
      simp [g']
    refine ⟨g', w, ?_, fun i => ⟨(hw i).1, (hw i).2.1, ?_⟩⟩
    · rw [hcomp]
      exact hπ.comp hs
    · rw [hcomp, MonoidHom.comp_apply, (hw i).2.2]
      rfl
  · rintro ⟨g, w, hs, hw⟩
    obtain ⟨e, _, he, hword⟩ := NikolovCover.word_lift π hker w (fun i => (hw i).1)
      hπ hH g hs (fun i => (hw i).2.2)
    exact ⟨e, w, he, fun i => ⟨(hw i).1, (hw i).2.1, hword i⟩⟩

end PerfectBudget

theorem OMA.solution : OMA.R_arxiv_2309_16252_R6.H2 := fun H _ hp =>
  ⟨PerfectBudget.center_quotient_center_eq_bot hp, fun _ _ => (PerfectBudget.budget_iff_quotient_center hp).mpr⟩
