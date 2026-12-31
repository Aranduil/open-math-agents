import OMAReductions.R_wp_woodall_s_conjecture_R2

-- Credit: @qixingyiguan
namespace OMA.R_wp_woodall_s_conjecture_R2_H2_R1

open Finset OMA.S_wp_woodall_s_conjecture

private def Initial {W L : Type} (P : Finset L) (p : L → W × W) (C : W → Prop) :=
  (∃ x, C x) ∧ (∃ x, ¬ C x) ∧ ∀ a ∈ P, ¬ C (p a).1 → ¬ C (p a).2

open scoped Classical in
private noncomputable def out {W L : Type} (P : Finset L) (p : L → W × W) (C : W → Prop) :=
  P.filter fun a => C (p a).1 ∧ ¬ C (p a).2

private theorem cross_of_mem {W L : Type} {P : Finset L} {p : L → W × W}
    {C : W → Prop} {a : L} (ha : a ∈ out P p C) : C (p a).1 ∧ ¬ C (p a).2 := by
  classical
  exact (mem_filter.mp ha).2

/-- Assign palettes on the ordered pairs of an acyclic multigraph.
A palette has capacity equal to the multiplicity of that ordered pair. -/
def H1 : Prop :=
  ∀ (W L : Type) [PartialOrder W] [Finite W] [DecidableEq W] (P : Finset L)
    (p : L → W × W) (k : ℕ), 3 ≤ k →
    (∀ a ∈ P, (p a).1 < (p a).2) →
    (∀ C, Initial P p C → k ≤ (out P p C).card) →
    ∃ M : W × W → Finset (Fin k),
      (∀ b, (M b).card ≤ (P.filter fun a => p a = b).card) ∧
      ∀ C, Initial P p C → ∀ i : Fin k, ∃ a ∈ out P p C, i ∈ M (p a)

/-- Realize palettes with disjoint sets of labels. -/
def H2 : Prop :=
  ∀ (B L : Type) [DecidableEq B] (P : Finset L) (p : L → B) (k : ℕ)
    (M : B → Finset (Fin k)), (∀ b, (M b).card ≤ (P.filter fun a => p a = b).card) →
    ∃ J : Fin k → Finset L, (∀ i, J i ⊆ P) ∧
      (∀ b i, i ∈ M b → ∃ a ∈ J i, p a = b) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j)

theorem realize : H2 := by
  classical
  intro B L _ P p k M cap
  let F (b : B) := P.filter fun a => p a = b
  have pick (b : B) : Nonempty (↥(M b) ↪ ↥(F b)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using cap b)
  let e (b : B) := Classical.choice (pick b)
  let J (i : Fin k) := P.filter fun a => ∃ h : i ∈ M (p a), (e (p a) ⟨i,h⟩).val = a
  refine ⟨J,fun i => filter_subset _ _,?_,?_⟩
  · intro b i hi
    let a := (e b ⟨i,hi⟩).val
    have ha : a ∈ F b := (e b ⟨i,hi⟩).property
    obtain ⟨hp,eq⟩ := mem_filter.mp ha
    refine ⟨a,mem_filter.mpr ⟨hp,?_⟩,eq⟩
    rw [eq]
    exact ⟨hi,rfl⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hi,ei⟩ := (mem_filter.mp ha).2
    obtain ⟨hj,ej⟩ := (mem_filter.mp hb).2
    exact ne (congrArg Subtype.val ((e (p a)).injective (Subtype.ext (ei.trans ej.symm))))

theorem main : H1 → H2 → OMA.R_wp_woodall_s_conjecture_R2.H2 := by
  classical
  intro palettes assign V _ _ E k hk _ _ _ _ bound
  let sig (v : V) := univ.filter fun S : Finset V => IsDicutSet E S ∧ v ∉ S
  let W := Set.range sig
  let q : V → ↥W := fun v => ⟨sig v,v,rfl⟩
  have onto : Function.Surjective q := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  let p (a : V × V) := (q a.1, q a.2)
  let P := E.filter fun a => q a.1 ≠ q a.2
  have up (a) (ha : a ∈ P) : (p a).1 < (p a).2 := by
    obtain ⟨he,ne⟩ := mem_filter.mp ha
    apply lt_of_le_of_ne _ ne
    change sig a.1 ⊆ sig a.2
    intro S hs
    obtain ⟨_,hS,hx⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _,hS,hS.2.2 a he hx⟩
  have lower (C : ↥W → Prop) (hc : Initial P p C) : k ≤ (out P p C).card := by
    let S := univ.filter fun v => C (q v)
    have mem (v : V) : v ∈ S ↔ C (q v) := by simp [S]
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩,cut⟩ := hc
    obtain ⟨v,rfl⟩ := onto x
    obtain ⟨w,rfl⟩ := onto y
    have hs : IsDicutSet E S := by
      refine ⟨⟨v,(mem v).mpr hx⟩,fun h => hy ((mem w).mp (h.symm ▸ mem_univ w)),?_⟩
      intro a ha hu hv
      have h₁ := mt (mem _).mpr hu
      have h₂ := (mem _).mp hv
      by_cases e : q a.1 = q a.2
      · exact h₁ (e.symm ▸ h₂)
      · exact cut a (mem_filter.mpr ⟨ha,e⟩) h₁ h₂
    apply (bound S hs).trans
    apply card_le_card
    intro a ha
    obtain ⟨he,hu,hv⟩ := mem_filter.mp ha
    have hi := (mem _).mp hu
    have ho := mt (mem _).mpr hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,fun e => ho (e ▸ hi)⟩,hi,ho⟩
  obtain ⟨M,cap,hit⟩ := palettes ↥W (V × V) P p k hk up lower
  obtain ⟨J,sub,lift,dis⟩ := assign (↥W × ↥W) (V × V) P p k M cap
  refine ⟨J,fun i => ⟨(sub i).trans (filter_subset _ _),?_⟩,dis⟩
  intro S hs
  let C := fun w : ↥W => S ∉ w.val
  have mem (v : V) : C (q v) ↔ v ∈ S := by simp [C,q,sig,hs]
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨y,hy⟩ : ∃ y, y ∉ S := by
    by_contra! all
    exact hs.2.1 (eq_univ_iff_forall.mpr all)
  have init : Initial P p C := by
    refine ⟨⟨q x,(mem x).mpr hx⟩,⟨q y,mt (mem y).mp hy⟩,?_⟩
    intro a ha hu hv
    exact hs.2.2 a (mem_filter.mp ha).1 (mt (mem a.1).mpr hu) ((mem a.2).mp hv)
  obtain ⟨a,ha,hi⟩ := hit C init i
  obtain ⟨b,hb,eq⟩ := lift _ _ hi
  have cross : C (p b).1 ∧ ¬ C (p b).2 := by rw [eq]; exact cross_of_mem ha
  exact ⟨b,mem_inter.mpr ⟨hb,mem_filter.mpr ⟨(mem_filter.mp (sub i hb)).1,
    (mem b.1).mp cross.1,mt (mem b.2).mpr cross.2⟩⟩⟩

end OMA.R_wp_woodall_s_conjecture_R2_H2_R1
