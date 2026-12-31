import OMAStatements.S_mo_17313

-- Reduction mo-17313.R2 of the open disk dissection problem
-- Credit: @thatoneguy006
-- Thanks to @Dugongue for the statement and @para1lel for the template viewpoint.

namespace OMA.R_mo_17313_R2

open OMA.S_mo_17313 Set Metric Relation

/-- Seek a cover with one or two incidences per point, genuinely double on a ball.
The double incidences define edges between template points. Single incidences
force their preimages. Forbid odd walks from a point to itself or between forced
points. Each step toggles the second coordinate, which records walk parity. -/
def H1 : Prop :=
  ∃ (k : ℕ) (g : Fin (k + 2) → P ≃ᵢ P) (U : Set P) (b : P) (r : ℝ)
      (V : Set P) (ε : ℝ),
    let E := fun y z : P => y ∈ U ∧ z ∈ U ∧ ∃ i j, i ≠ j ∧ g i y = g j z
    let F := fun y : P => ∃ i, ∀ j, g i y ∈ g j '' U ↔ j = i
    0 < r ∧ 0 < ε ∧ (∀ i, g i '' U ⊆ ball 0 1) ∧
    (∀ x ∈ ball (0 : P) ε, ∀ i, x ∈ g i '' U ↔ i = 0) ∧
    (∀ x ∈ ball b r ∪ V, ∃ i j, i ≠ j ∧ ∀ t, x ∈ g t '' U ↔ t = i ∨ t = j) ∧
    (∀ x ∈ ball (0 : P) 1, x ∉ ball b r ∪ V → ∃! i, x ∈ g i '' U) ∧
    ∀ y z : P, y = z ∨ F y ∧ F z →
      ¬ ReflTransGen (fun p q : P × Bool => E p.1 q.1 ∧ p.2 ≠ q.2) (y, true) (z, false)

/-- Ordinary bipartition with no prescribed colors, also for infinite graphs. -/
def H2 : Prop :=
  ∀ (X : Type) (E : X → X → Prop), (∀ y z, E y z → E z y) →
    (∀ y, ¬ ReflTransGen (fun p q : X × Bool => E p.1 q.1 ∧ p.2 ≠ q.2)
      (y, true) (y, false)) →
    ∃ c : X → Bool, ∀ y z, E y z → c y ≠ c z

lemma precolor (h₂ : H2) {X : Type} (E : X → X → Prop) (F : X → Prop)
    (hs : ∀ y z, E y z → E z y)
    (ho : ∀ y z, y = z ∨ F y ∧ F z →
      ¬ ReflTransGen (fun p q : X × Bool => E p.1 q.1 ∧ p.2 ≠ q.2)
        (y, true) (z, false)) :
    ∃ S : Set X, (∀ y, F y → y ∈ S) ∧ (∀ y z, E y z → (y ∈ S ↔ z ∉ S)) := by
  classical
  let L := fun p q : X × Bool => E p.1 q.1 ∧ p.2 ≠ q.2
  let R := fun (y : X) (b : Bool) => ∃ a, F a ∧ ReflTransGen L (a, true) (y, b)
  obtain ⟨c, hc⟩ := h₂ X E hs (fun y => ho y y (.inl rfl))
  have rev : ∀ p q, ReflTransGen L p q →
      ReflTransGen L (q.1, !q.2) (p.1, !p.2) := by
    intro p q h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      refine ReflTransGen.head ?_ ih
      refine ⟨hs _ _ h.1, ?_⟩
      intro he
      apply h.2
      simpa using congrArg Bool.not he.symm
  have unique : ∀ y, R y true → ¬ R y false := by
    rintro y ⟨a, ha, pa⟩ ⟨b, hb, pb⟩
    exact ho b a (.inr ⟨hb, ha⟩) (pb.trans (rev _ _ pa))
  have step : ∀ y z, E y z → ∀ b, R y b → R z (!b) := by
    rintro y z h b ⟨a, ha, pa⟩
    exact ⟨a, ha, pa.tail ⟨h, by cases b <;> simp⟩⟩
  -- On a forced component use parity from its forced vertices.
  -- On every remaining component use the ordinary bipartition.
  refine ⟨{y | R y true ∨ (¬ R y false ∧ c y = true)}, ?_, ?_⟩
  · intro y hy
    exact Or.inl ⟨y, hy, .refl⟩
  · intro y z h
    have h1 : R y true → R z false := step y z h true
    have h2 : R y false → R z true := step y z h false
    have h3 : R z true → R y false := step z y (hs y z h) true
    have h4 : R z false → R y true := step z y (hs y z h) false
    change R y true ∨ (¬ R y false ∧ c y = true) ↔
      ¬ (R z true ∨ (¬ R z false ∧ c z = true))
    constructor
    · rintro (hy | ⟨hy, ey⟩) (hz | ⟨hz, ez⟩)
      · exact unique z hz (h1 hy)
      · exact hz (h1 hy)
      · exact hy (h3 hz)
      · exact hc y z h (ey.trans ez.symm)
    · intro hn
      by_cases hy : R y true
      · exact .inl hy
      have hcz : c z ≠ true := fun ez => hn (.inr ⟨fun hz => hy (h4 hz), ez⟩)
      refine .inr ⟨fun hf => hn (.inl (h2 hf)), ?_⟩
      have hne := hc y z h
      cases ey : c y <;> cases ez : c z <;> simp [ey, ez] at hne hcz ⊢

theorem main : H1 → H2 → type_of% @OMA.S_mo_17313.main := by
  classical
  rintro ⟨k, g, U, b, r, V, ε, _, hε, hd, hcenter, hdouble, hsingle, hodd⟩ h₂
  let E := fun y z : P => y ∈ U ∧ z ∈ U ∧ ∃ i j, i ≠ j ∧ g i y = g j z
  let F := fun y : P => ∃ i, ∀ j, g i y ∈ g j '' U ↔ j = i
  have hs : ∀ y z, E y z → E z y := by
    rintro y z ⟨hy, hz, i, j, hne, he⟩
    exact ⟨hz, hy, j, i, hne.symm, he.symm⟩
  obtain ⟨S, hf, hedge⟩ := precolor h₂ E F hs hodd
  let A := fun i => g i '' (U ∩ S)
  have single : ∀ x : P, ∀ i, (∀ j, x ∈ g j '' U ↔ j = i) → x ∈ A i := by
    intro x i hx
    obtain ⟨y, hy, he⟩ := (hx i).mpr rfl
    exact ⟨y, ⟨hy, hf y ⟨i, by rw [he]; exact hx⟩⟩, he⟩
  refine ⟨k, A, ?_, ?_, ?_, 0, ε, hε, fun x hx => single x 0 (hcenter x hx)⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨y, ⟨hy, hys⟩, he⟩ ⟨z, ⟨hz, hzs⟩, he'⟩
    exact (hedge y z ⟨hy, hz, i, j, hij, he.trans he'.symm⟩).mp hys hzs
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨i, y, hy, he⟩ := mem_iUnion.mp hx
      exact hd i ⟨y, hy.1, he⟩
    · intro x hx
      apply mem_iUnion.mpr
      by_cases h : x ∈ ball b r ∪ V
      · obtain ⟨i, j, hij, hpair⟩ := hdouble x h
        obtain ⟨y, hy, he⟩ := (hpair i).mpr (.inl rfl)
        obtain ⟨z, hz, he'⟩ := (hpair j).mpr (.inr rfl)
        have e := hedge y z ⟨hy, hz, i, j, hij, he.trans he'.symm⟩
        by_cases hys : y ∈ S
        · exact ⟨i, y, ⟨hy, hys⟩, he⟩
        · exact ⟨j, z, ⟨hz, Classical.byContradiction fun hn => hys (e.mpr hn)⟩, he'⟩
      · obtain ⟨i, hi, hu⟩ := hsingle x hx h
        exact ⟨i, single x i (fun j => ⟨hu j, fun he => he.symm ▸ hi⟩)⟩
  · intro i
    refine ⟨(g 0).symm.trans (g i), ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g 0 y, ⟨y, hy, rfl⟩, by
        change g i ((g 0).symm (g 0 y)) = g i y
        rw [IsometryEquiv.symm_apply_apply]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      change g i y = g i ((g 0).symm (g 0 y))
      rw [IsometryEquiv.symm_apply_apply]

end OMA.R_mo_17313_R2
