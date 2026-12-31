import OMAReductions.R_mo_346737_R1

-- Credit: @qixingyiguan
namespace OMA.R_mo_346737_R1_H2_R1

open OMA.S_mo_346737 OMA.R_mo_346737_R1 MvPolynomial Set
open scoped ENNReal

/-- Zariski closed weak sublevels relative to the center. -/
def H1 : Prop :=
  ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → 0 < c → c < n →
    ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
    (∀ i : Fin N, ∀ x ∈ zeroLocus ℂ (patch I i),
      ∃ U φ, Coordinates (patch I i) x n U φ) →
    ∀ i : Fin N,
    let S := zeroLocus ℂ (patch I i) ∩ zeroLocus ℂ (patch Y i)
    let t := Threshold n c (patch I i) (patch Y i)
    ∀ b : ℝ≥0∞, ∃ B : Equations N, ∀ x ∈ S, x ∈ zeroLocus ℂ B ↔ t x ≤ b

/-- Ascending chain condition just for values on a single chart of a fixed pair. -/
def H2 : Prop :=
  ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → 0 < c → c < n →
    ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
    (∀ i : Fin N, ∀ x ∈ zeroLocus ℂ (patch I i),
      ∃ U φ, Coordinates (patch I i) x n U φ) →
    ∀ i : Fin N,
    let S := zeroLocus ℂ (patch I i) ∩ zeroLocus ℂ (patch Y i)
    let t := Threshold n c (patch I i) (patch Y i)
    ∀ T : Set (Coord N), T ⊆ S → T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, t y ≤ t x

lemma stratify {N : ℕ} (S : Set (Coord N)) (t : Coord N → ℝ≥0∞)
    (closed : ∀ b : ℝ≥0∞, ∃ B : Equations N, ∀ x ∈ S, x ∈ zeroLocus ℂ B ↔ t x ≤ b)
    (acc : ∀ T : Set (Coord N), T ⊆ S → T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, t y ≤ t x) :
    ConstructibleOn S t := by
  classical
  -- Each stratum has the right value on all of S, even in the recursive call.
  let Good := fun A : Equations N =>
    ∃ (k : ℕ) (P Q : Fin k → Equations N) (v : Fin k → ℝ≥0∞),
      (∀ x ∈ S ∩ zeroLocus ℂ A, ∃ j, x ∈ zeroLocus ℂ (P j) \ zeroLocus ℂ (Q j)) ∧
      ∀ j, ∀ x ∈ S ∩ (zeroLocus ℂ (P j) \ zeroLocus ℂ (Q j)), t x = v j
  suffices h : Good ⊥ by
    simpa [Good, ConstructibleOn, zeroLocus_bot] using h
  by_contra hbad
  obtain ⟨A,hA,hmax⟩ := wellFounded_gt.has_min {A | ¬ Good A} ⟨⊥,hbad⟩
  apply hA
  let T := S ∩ zeroLocus ℂ A
  by_cases he : T.Nonempty
  · obtain ⟨x,hx,hv⟩ := acc T (fun _ h => h.1) he
    let U := {y ∈ T | t y < t x}
    have cut : ∃ B : Equations N, ∀ y ∈ T, y ∈ zeroLocus ℂ B ↔ t y < t x := by
      by_cases hu : U.Nonempty
      · obtain ⟨z,hz,hw⟩ := acc U (fun _ h => h.1.1) hu
        obtain ⟨B,hB⟩ := closed (t z)
        refine ⟨B, fun y hy => ?_⟩
        rw [hB y hy.1]
        exact ⟨fun h => lt_of_le_of_lt h hz.2, fun h => hw y ⟨hy,h⟩⟩
      · refine ⟨⊤, fun y hy => ⟨fun h => ?_, fun h => (hu ⟨y,hy,h⟩).elim⟩⟩
        simp [zeroLocus_top] at h
    obtain ⟨B,hB⟩ := cut
    have hlt : A < A ⊔ B := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro eq
      have hm : x ∈ zeroLocus ℂ (A ⊔ B) := eq ▸ (show x ∈ zeroLocus ℂ A from hx.2)
      exact lt_irrefl _ ((hB x hx).mp (mem_chart_sup.mp hm).2)
    have next : Good (A ⊔ B) := by
      by_contra hb
      exact hmax (A ⊔ B) hb hlt
    obtain ⟨k,P,Q,v,hcov,hval⟩ := next
    refine ⟨k+1, Fin.cases A P, Fin.cases B Q, Fin.cases (t x) v, ?_, ?_⟩
    · intro y hy
      by_cases hb : y ∈ zeroLocus ℂ B
      · obtain ⟨j,hj⟩ := hcov y ⟨hy.1,mem_chart_sup.mpr ⟨hy.2,hb⟩⟩
        exact ⟨j.succ, by simpa only [Fin.cases_succ] using hj⟩
      · exact ⟨0, by simpa only [Fin.cases_zero] using
          (show y ∈ zeroLocus ℂ A \ zeroLocus ℂ B from ⟨hy.2,hb⟩)⟩
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · intro y hy
        simp only [Fin.cases_zero] at hy ⊢
        have hyt : y ∈ T := ⟨hy.1,hy.2.1⟩
        exact le_antisymm (hv y hyt) (le_of_not_gt fun h => hy.2.2 ((hB y hyt).mpr h))
      · simpa only [Fin.cases_succ] using hval l
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun x hx => (he ⟨x,hx⟩).elim,
      fun j => Fin.elim0 j⟩

theorem main : H1 → H2 → OMA.R_mo_346737_R1.H2 := by
  intro h₁ h₂ N n c I Y hn hc hc' hI hY hle hch i
  exact stratify _ _ (h₁ N n c I Y hn hc hc' hI hY hle hch i)
    (h₂ N n c I Y hn hc hc' hI hY hle hch i)

end OMA.R_mo_346737_R1_H2_R1
