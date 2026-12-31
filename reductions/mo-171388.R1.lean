import OMAStatements.S_mo_171388

-- Credit: @bigdegenenergy
namespace OMA.R_mo_171388_R1

open OMA.S_mo_171388
open scoped Topology

-- The finite case needs only the complex atlas and the line-bundle cocycle.
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    (A : Atlas n X), IsAtlas A → ∀ (Y : Set X), Y.Finite →
    ∀ L : Transition X, Line A L → AnalyticFrameNear A L Y

-- The formal-to-neighborhood problem is left open for infinite divisors.
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A : Atlas n X), IsAtlas A → (∃ H, Ample A H) →
    ∀ (Y : Set X) (h : X → X → ℂ), SmoothDivisor A Y h → Set.Infinite Y →
    ∀ L : Transition X, Line A L → FormalFrame A L Y h →
      ZariskiFrameNear A L Y ∨ AnalyticFrameNear A L Y

private lemma disjointOpenShrink {X : Type} [TopologicalSpace X] [T2Space X]
    {Y : Set X} (hY : Y.Finite) (S : Y → Set X)
    (hS : ∀ a : Y, IsOpen (S a) ∧ (a : X) ∈ S a) :
    ∃ V : Y → Set X, (∀ a : Y, IsOpen (V a) ∧ (a : X) ∈ V a ∧ V a ⊆ S a) ∧
      (∀ a b : Y, a ≠ b → Disjoint (V a) (V b)) := by
  classical
  letI := hY.fintype
  have sep (a b : Y) : ∃ P Q : Set X,
      IsOpen P ∧ IsOpen Q ∧ (a : X) ∈ P ∧ (b : X) ∈ Q ∧ (a ≠ b → Disjoint P Q) := by
    by_cases hab : a = b
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.mem_univ _,
        Set.mem_univ _, fun h => (h hab).elim⟩
    · have hne : (a : X) ≠ (b : X) := fun h => hab (Subtype.ext h)
      obtain ⟨P, Q, hP, hQ, ha, hb, hd⟩ := t2_separation hne
      exact ⟨P, Q, hP, hQ, ha, hb, fun _ => hd⟩
  choose P Q hP hQ ha hb hd using sep
  let V (a : Y) := S a ∩ ⋂ b : Y, (P a b ∩ Q b a)
  refine ⟨V, ?_, ?_⟩
  · intro a
    exact ⟨(hS a).1.inter (isOpen_iInter_of_finite fun b => (hP a b).inter (hQ b a)),
      ⟨(hS a).2, Set.mem_iInter.mpr fun b => ⟨ha a b, hb b a⟩⟩, Set.inter_subset_left⟩
  · intro a b hab
    apply (hd a b hab).mono
    · intro x hx
      exact (Set.mem_iInter.mp hx.2 b).1
    · intro x hx
      exact (Set.mem_iInter.mp hx.2 a).2

/-- Choose a chart for each disjoint patch. In that chart use the constant frame 1;
    on another chart its coefficient is the transition from the chosen chart. -/
lemma finiteDivisorCase : H1 := by
  classical
  intro n X _ _ A hA Y hY L hL
  obtain ⟨V, hV, hd⟩ := disjointOpenShrink hY (fun a => (A a).source)
    (fun a => ⟨(A a).open_source, hA.1 a⟩)
  let U := ⋃ a : Y, V a
  let s (i x : X) : ℂ :=
    if h : ∃ a : Y, x ∈ V a then L h.choose i x else 0
  have hs {a : Y} {x : X} (hx : x ∈ V a) (i : X) : s i x = L a i x := by
    have he : ∃ b : Y, x ∈ V b := ⟨a, hx⟩
    have hchoice : he.choose = a := by
      by_contra hn
      exact Set.disjoint_left.mp (hd _ _ hn) he.choose_spec hx
    simp only [s, dif_pos he, hchoice]
  have diag {a x : X} (hx : x ∈ (A a).source) : L a a x = 1 := by
    have hc := hL.2 a a a x hx hx hx
    exact mul_left_cancel₀ (hL.1 a a x hx hx).1 (by simpa only [mul_one] using hc.symm)
  have recip {a i x : X} (ha : x ∈ (A a).source) (hi : x ∈ (A i).source) :
      L a i x = (L i a x)⁻¹ := by
    have hc := hL.2 a i a x ha hi ha
    rw [diag ha] at hc
    exact eq_inv_of_mul_eq_one_right hc.symm
  refine ⟨U, s, isOpen_iUnion (fun a => (hV a).1), ?_, ?_, ?_⟩
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).2.1⟩
  · intro i x hx
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx.1
    have hia : x ∈ (A a).source := (hV a).2.2 hxa
    refine ⟨hs hxa i ▸ (hL.1 a i x hia hx.2).1, ?_⟩
    have hg : DifferentiableAt ℂ (fun z => (L i a ((A i).symm z))⁻¹) (A i x) := by
      apply (hL.1 i a x hx.2 hia).2.inv
      rw [(A i).left_inv hx.2]
      exact (hL.1 i a x hx.2 hia).1
    apply hg.congr_of_eventuallyEq
    have hmem : V a ∩ (A i).source ∈ 𝓝 x :=
      ((hV a).1.inter (A i).open_source).mem_nhds ⟨hxa, hx.2⟩
    rw [← (A i).symm_map_nhds_eq hx.2] at hmem
    change ∀ᶠ z in 𝓝 (A i x), (A i).symm z ∈ V a ∩ (A i).source at hmem
    filter_upwards [hmem] with z hz
    exact (hs hz.1 i).trans (recip ((hV a).2.2 hz.1) hz.2)
  · intro i j x hx
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx.1.1
    rw [hs hxa i, hs hxa j]
    exact hL.2 a i j x ((hV a).2.2 hxa) hx.1.2 hx.2

theorem main : H1 → H2 → type_of% @OMA.S_mo_171388.main := by
  intro finiteCase infiniteCase n X _ _ _ _ A hA hAmple Y h hY L hL hFormal
  by_cases hf : Y.Finite
  · exact Or.inr (finiteCase n X A hA Y hf L hL)
  · exact infiniteCase n X A hA hAmple Y h hY hf L hL hFormal

end OMA.R_mo_171388_R1
