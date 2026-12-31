import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3
-- Credit: @Zihanbubu

/-!
A dual Baire criterion for moving a supported class to hyperplane sections.
Original problem by @Hennyrick. Earlier steps by @zxcipo753, @Falcury
and @William7743. Compare the approach via cap products in #401028.

A detecting cycle may depend on the functional and need not have the
class we are moving. The dense open may also depend on that functional.
Pass to a countable list of restrictions on finitely many rational
coordinates and use algebraic separation. A closed presentation of
the incidence locus then yields an actual open set, not just a point.
The three geometric inputs are hypotheses.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2

open Set Module Submodule OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

def H1 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
    span ℚ {c : Chain (2*p) (HSpace n) |
      ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n p T, SmoothProj n (2*p+1) T →
    ∃ s : Finset (Chain (2*p) (HSpace n)), ∀ l,
      G n p T l ≤ B n p T ⊔ span ℚ (s : Set _)

def H2 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
    span ℚ {c : Chain (2*p) (HSpace n) |
      ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n p T, SmoothProj n (2*p+1) T → ∀ Z ⊆ T, SmallSupport n p Z →
    ∀ c : Chain (2*p) (HSpace n), ChainIn Z c → IsCycle c →
      ∀ φ : Chain (2*p) (HSpace n) →ₗ[ℚ] ℚ, B n p T ≤ φ.ker → φ c ≠ 0 →
      ∃ U, IsOpen U ∧ Dense U ∧ ∀ l ∈ U, ∃ b ∈ G n p T l, φ b ≠ 0

def H3 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
    span ℚ {c : Chain (2*p) (HSpace n) |
      ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n p T, SmoothProj n (2*p+1) T → ∀ Z ⊆ T, SmallSupport n p Z →
    ∀ c : Chain (2*p) (HSpace n), ChainIn Z c → IsCycle c →
      ∃ F : ℕ → Set (Fin (n+1) → ℂ), (∀ j, IsClosed (F j)) ∧
        ∀ l, (∃ b ∈ G n p T l, c-b ∈ B n p T) ↔ ∃ j, l ∈ F j

/-- Scalar detection on dense opens can be made simultaneous.
Only finitely many rational coordinates are needed modulo B.
The closed presentation upgrades a residual conclusion to an open one. -/
lemma detectOnOpen {E V : Type} [TopologicalSpace E] [BaireSpace E] [Nonempty E]
    [AddCommGroup V] [Module ℚ V] (B : Submodule ℚ V) (G : E → Submodule ℚ V) (x : V)
    (finite : ∃ s : Finset V, ∀ l, G l ≤ B ⊔ span ℚ (s : Set V))
    (probe : ∀ φ : V →ₗ[ℚ] ℚ, B ≤ φ.ker → φ x ≠ 0 →
      ∃ U, IsOpen U ∧ Dense U ∧ ∀ l ∈ U, ∃ b ∈ G l, φ b ≠ 0)
    (loci : ∃ C : ℕ → Set E, (∀ n, IsClosed (C n)) ∧
      ∀ l, (∃ b ∈ G l, x-b ∈ B) ↔ ∃ n, l ∈ C n) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ ∀ l ∈ U, ∃ b ∈ G l, x-b ∈ B := by
  obtain ⟨s,hs⟩ := finite
  obtain ⟨C,hC,hcover⟩ := loci
  let A := {φ : V →ₗ[ℚ] ℚ // B ≤ φ.ker ∧ φ x ≠ 0}
  let sigm : A → (↥s → ℚ) := fun φ z => φ.val z.val
  let J := ↥(Set.range sigm)
  have pick (i : J) : ∃ φ : A, sigm φ = i.val := i.property
  choose rep hrep using pick
  choose U ho hd hu using fun i : J =>
    probe (rep i).val (rep i).property.1 (rep i).property.2
  let F : J ⊕ ℕ → Set E := Sum.elim U (fun n => (frontier (C n))ᶜ)
  have hD : Dense (⋂ i, F i) := by
    apply dense_iInter_of_isOpen
    · rintro (i|n)
      · exact ho i
      · exact isClosed_frontier.isOpen_compl
    · rintro (i|n)
      · exact hd i
      · change Dense (frontier (C n))ᶜ
        rw [dense_iff_closure_eq, closure_compl, interior_frontier (hC n), compl_empty]
  obtain ⟨l,hl⟩ := hD.nonempty
  have hm : x ∈ G l ⊔ B := by
    by_contra hn
    obtain ⟨φ,hx,hkill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have kill (y) (hy : y ∈ G l ⊔ B) : φ y = 0 := by
      have hmem : φ y ∈ (G l ⊔ B).map φ := ⟨y,hy,rfl⟩
      rw [hkill] at hmem
      exact hmem
    have hφ : B ≤ φ.ker := fun y hy => kill y ((show B ≤ G l ⊔ B from le_sup_right) hy)
    let φ' : A := ⟨φ,hφ,hx⟩
    let i : J := ⟨sigm φ',φ',rfl⟩
    let ψ := (rep i).val
    have agree : B ⊔ span ℚ (s : Set V) ≤ (ψ - φ).ker := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · intro y hy
        have h1 : ψ y = 0 := (rep i).property.1 hy
        have h2 : φ y = 0 := hφ hy
        exact show ψ y - φ y = 0 from by rw [h1,h2,sub_zero]
      · intro y hy
        exact show ψ y - φ y = 0 from sub_eq_zero.mpr (congrFun (hrep i) ⟨y,hy⟩)
    obtain ⟨b,hb,hne⟩ := hu i l (mem_iInter.mp hl (Sum.inl i))
    have he : ψ b - φ b = 0 := agree (hs l hb)
    exact hne ((sub_eq_zero.mp he).trans (kill b ((show G l ≤ G l ⊔ B from le_sup_left) hb)))
  obtain ⟨b,hb,y,hy,hyx⟩ := Submodule.mem_sup.mp hm
  have hy' : x-b ∈ B := by rw [← hyx,add_sub_cancel_left]; exact hy
  obtain ⟨n,hn⟩ := (hcover l).mp ⟨b,hb,hy'⟩
  have hin : l ∈ interior (C n) := by
    by_contra h
    exact (mem_iInter.mp hl (Sum.inr n)) ⟨subset_closure hn,h⟩
  exact ⟨_,isOpen_interior,⟨l,hin⟩,fun y hy => (hcover y).mpr ⟨n,interior_subset hy⟩⟩


set_option maxHeartbeats 1700000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H3 := by
  intro finite probe loci
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H3
  intro B H G n p T hs Z hZ hsmall c hc hcy
  exact detectOnOpen (B n p T) (G n p T) c (finite n p T hs)
    (probe n p T hs Z hZ hsmall c hc hcy) (loci n p T hs Z hZ hsmall c hc hcy)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2
