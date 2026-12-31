import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R2 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H2
-- Credit: @Zihanbubu

/-!
A single section suffices under an analytic stratification hypothesis.
Original problem by @Hennyrick, with earlier reductions by @zxcipo753,
@Falcury and @William7743. Compare the incidence approach in #400187.
Here no incidence cycle, choice of cap, or transfer map is assumed.

The first hypothesis asks for a countable list of supported generators
modulo boundaries with loci given by systems of entire equations.
The second asks for a finite rank test on just one section, not
necessarily a general one. Neither geometric assertion is proved here.
The argument proves simultaneous containment in EVERY section image
on a dense set of parameters, including all linear combinations.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2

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
    let E := Fin (n+1) → ℂ
    ∃ (a : ℕ → Chain (2*p) (HSpace n)) (f : ℕ → ℕ → E → ℂ),
      (∀ i j, AnalyticOnNhd ℂ (f i j) univ) ∧
      ∀ l : E, (G n p T l).map (B n p T).mkQ =
        span ℚ {x | ∃ i, (∀ j, f i j l = 0) ∧ (B n p T).mkQ (a i) = x}

def H2 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
  let S := fun n k (T : Set (HSpace n)) => B n k T ⊔
    span ℚ {c : Chain (2*k) (HSpace n) | ∃ Z ⊆ T, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}
  let h := fun n k (T : Set (HSpace n)) => finrank ℚ ((S n k T).map (B n k T).mkQ)
  let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
    ∑ i, l i * z i=0}
  let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
    span ℚ {c : Chain (2*p) (HSpace n) |
      ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n p T, SmoothProj n (2*p+1) T →
    ∃ l : Fin (n+1) → ℂ, let V := (G n p T l).map (B n p T).mkQ
      Module.Finite ℚ V ∧ finrank ℚ V ≤ h n (p+1) T

lemma persistentZeros {n : ℕ} (f : ℕ → ℕ → (Fin (n+1) → ℂ) → ℂ)
    (hf : ∀ i j, AnalyticOnNhd ℂ (f i j) univ) :
    ∃ D : Set (Fin (n+1) → ℂ), Dense D ∧
      ∀ l ∈ D, ∀ i j, f i j l = 0 → ∀ w, f i j w = 0 := by
  let Z := fun ij : ℕ × ℕ => {x | f ij.1 ij.2 x = 0}
  have hc (ij : ℕ × ℕ) : IsClosed (Z ij) :=
    isClosed_eq (continuousOn_univ.mp (hf ij.1 ij.2).continuousOn) continuous_const
  refine ⟨⋂ ij, (frontier (Z ij))ᶜ, dense_iInter_of_isOpen
    (fun _ => isClosed_frontier.isOpen_compl) ?_, ?_⟩
  · intro ij
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (hc ij), compl_empty]
  · intro l hl i j hz w
    have hin : l ∈ interior (Z (i,j)) := by
      by_contra hn
      exact (Set.mem_iInter.mp hl (i,j)) ⟨subset_closure hz, hn⟩
    have hsame : f i j = fun _ => (0 : ℂ) :=
      (hf i j).eq_of_eventuallyEq analyticOnNhd_const
        (show f i j =ᶠ[nhds l] (fun _ => (0 : ℂ)) from mem_interior_iff_mem_nhds.mp hin)
    exact congrFun hsame w

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro loci test
  dsimp only [H1] at loci
  dsimp only [H2] at test
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H2
  intro B S h H G n p T hx
  obtain ⟨a,f,hf,hG⟩ := loci n p T hx
  obtain ⟨w,hfin,hbound⟩ := test n p T hx
  obtain ⟨D,hD,hzero⟩ := persistentZeros f hf
  have hle (l) (hl : l ∈ D) :
      (G n p T l).map (B n p T).mkQ ≤ (G n p T w).map (B n p T).mkQ := by
    rw [hG l, hG w]
    apply Submodule.span_mono
    rintro x ⟨i,hz,rfl⟩
    exact ⟨i,fun j => hzero l hl i j (hz j) w,rfl⟩
  have htotal : (⨆ l ∈ D, G n p T l).map (B n p T).mkQ ≤
      (G n p T w).map (B n p T).mkQ :=
    Submodule.map_le_iff_le_comap.mpr
      (iSup_le fun l => iSup_le fun hl => Submodule.map_le_iff_le_comap.mp (hle l hl))
  let : Module.Finite ℚ ((G n p T w).map (B n p T).mkQ) := hfin
  exact ⟨D,hD,(Submodule.finrank_mono htotal).trans hbound⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2
