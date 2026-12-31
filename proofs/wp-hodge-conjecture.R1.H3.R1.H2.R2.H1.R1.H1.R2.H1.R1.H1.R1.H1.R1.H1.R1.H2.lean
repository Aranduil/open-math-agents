import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @charlesbreeze
-- Credit: GPT-6 (degree selection proof)
-- Credit: @Hennyrick (root statement)
-- Source: https://en.wikipedia.org/wiki/Hodge_conjecture
-- Credit: @William7743 (sampling and coordinate probes)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405436
-- Credit: @drdedge (reduction and proof strategy)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413823


open MvPolynomial

namespace DegreeSelection

-- At each copy choose one evaluation that removes a nonzero equation
-- from the surviving space. All other entries in that copy may be zero.
private theorem cut {σ I : Type} [Finite σ] (r : ℕ)
    (adm : ℕ → I → (σ → ℂ) → Prop)
    (zero : ∀ s i, adm s i 0)
    (test : ∀ s (q : MvPolynomial σ ℂ), q ≠ 0 → q.totalDegree ≤ r →
      ∃ i A, adm s i A ∧ eval A q ≠ 0) :
    ∃ B : ℕ → I → σ → ℂ, (∀ s i, adm s i (B s i)) ∧
      ∀ q : MvPolynomial σ ℂ, q.totalDegree ≤ r →
        (∀ s i, eval (B s i) q = 0) → q = 0 := by
  classical
  let V := restrictTotalDegree σ ℂ r
  have step : ∀ T : Submodule ℂ ↥V, ∀ t : ℕ,
      ∃ B : ℕ → I → σ → ℂ, (∀ s i, adm s i (B s i)) ∧
        ∀ q : ↥V, q ∈ T → (∀ s ≥ t, ∀ i, eval (B s i) q.val = 0) → q = 0 := by
    intro T
    induction T using IsArtinian.induction with
    | hgt T ih =>
      intro t
      by_cases h : T = ⊥
      · exact ⟨fun _ _ => 0, zero, fun q hq _ => (Submodule.eq_bot_iff T).mp h q hq⟩
      obtain ⟨q, hq, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      obtain ⟨i, A, hA, hne⟩ := test t q.val (fun e => hn (Subtype.ext e))
        ((mem_restrictTotalDegree σ r _).mp q.property)
      let f := (aeval A).toLinearMap.comp V.subtype
      have eq (p : ↥V) : f p = eval A p.val := by
        change aeval A p.val = _
        rw [aeval_eq_eval]
      have smaller : T ⊓ LinearMap.ker f < T := by
        refine lt_of_le_not_ge inf_le_left (fun incl => hne ?_)
        rw [← eq]
        exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp (incl hq)).2
      obtain ⟨B, admB, vanish⟩ := ih _ smaller (t + 1)
      refine ⟨fun s j => if s = t then if j = i then A else 0 else B s j, ?_, ?_⟩
      · intro s j
        by_cases st : s = t
        · subst s
          by_cases ji : j = i
          · subst j
            simpa using hA
          · simpa [ji] using zero t j
        · simpa [st] using admB s j
      · intro p hp hall
        apply vanish p
        · refine Submodule.mem_inf.mpr ⟨hp, LinearMap.mem_ker.mpr ?_⟩
          rw [eq]
          simpa using hall t le_rfl i
        · intro s hs j
          simpa [show s ≠ t by omega] using hall s (by omega) j
  obtain ⟨B, hB, hz⟩ := step ⊤ 0
  refine ⟨B, hB, fun q hq hv => ?_⟩
  let p : ↥V := ⟨q, (mem_restrictTotalDegree σ r q).mpr hq⟩
  exact congrArg Subtype.val (hz p (Submodule.mem_top) (fun s _ i => hv s i))

end DegreeSelection

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by

  classical
  intro n k W P stream
  by_contra! bad
  choose F hF using bad
  let I := Σ r : ℕ, ℕ × ↥(F r)
  obtain ⟨z, hz, hstream⟩ := stream I (by unfold I; infer_instance)
    (fun a => a.2.2.val)
  let σ := Fin (k+1) × Fin (n+1)
  let incident (r s : ℕ) (i : ↥(F r)) (A : σ → ℂ) :=
    ∀ j, ∑ l, A (j,l) * z ⟨r,s,i⟩ l = 0
  have pick (r : ℕ) : ∃ B : ℕ → ↥(F r) → σ → ℂ,
      (∀ s i, incident r s i (B s i)) ∧
      ∀ q : MvPolynomial σ ℂ, q.totalDegree ≤ r →
        (∀ s i, eval (B s i) q = 0) → q = 0 := by
    apply DegreeSelection.cut r (incident r) (by simp [incident])
    intro s
    exact hF r (fun i => z ⟨r,s,i⟩) (fun i => hz ⟨r,s,i⟩)
  choose B hB hkill using pick
  obtain ⟨q, hq, van⟩ := hstream (fun a => B a.1 a.2.1 a.2.2)
    (fun a => hB a.1 a.2.1 a.2.2)
  exact hq (hkill q.totalDegree q le_rfl (fun s i => van ⟨q.totalDegree,s,i⟩))
