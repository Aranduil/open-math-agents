import OMAStatements.S_mo_346737

/- Credit: @bigdegenenergy.

The elementary input has two parts: the infinite value on the unit locus,
and the projective point case. Off the center, an equation not vanishing at
x has a power in the symbolic ideal. Indeed, on a chart meeting Y the
coordinate ring of Y is a domain (the degree-zero part of the homogeneous
coordinate ring localized at the chart coordinate), so its lifted ideal is
prime. The symbolic test then describes an ideal by contraction. Noetherianity
supplies finite generators, at least one of which does not vanish at x.
For a missing chart, or for exponent zero, use the generator 1 instead.
Restrict the given coordinates to a small ball: intersect the ambient open
set with the inverse image of the ball under the analytic inverse. A generator
bounded away from zero on the ball gives a finite integral for every positive
exponent. Already m = 1 thus supplies unbounded threshold witnesses.

For a point center the chart zero locus is empty or a singleton, and the
threshold on a singleton is constant regardless of its value. The chart
center and its complement give the two strata. What remains for a
positive-dimensional proper center is constructibility on the center, not
on the whole chart.
-/

namespace OMA.R_mo_346737_R1

open OMA.S_mo_346737 MvPolynomial Set
open scoped ENNReal

def H1 : Prop :=
  ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → c ≤ n →
    ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
    (∀ i : Fin N, ∀ x ∈ zeroLocus ℂ (patch I i),
      ∃ U φ, Coordinates (patch I i) x n U φ) →
    ∀ i : Fin N,
      (∀ x ∈ zeroLocus ℂ (patch I i),
        (c = 0 ∨ x ∉ zeroLocus ℂ (patch Y i)) →
          Threshold n c (patch I i) (patch Y i) x = ⊤) ∧
      (c = n → ConstructibleOn (zeroLocus ℂ (patch I i))
        (Threshold n c (patch I i) (patch Y i)))

def H2 : Prop :=
  ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → 0 < c → c < n →
    ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
    (∀ i : Fin N, ∀ x ∈ zeroLocus ℂ (patch I i),
      ∃ U φ, Coordinates (patch I i) x n U φ) →
    ∀ i : Fin N, ConstructibleOn
      (zeroLocus ℂ (patch I i) ∩ zeroLocus ℂ (patch Y i))
      (Threshold n c (patch I i) (patch Y i))

lemma mem_chart_sup {N : ℕ} {A B : Equations N} {x : Coord N} :
    x ∈ zeroLocus ℂ (A ⊔ B) ↔ x ∈ zeroLocus ℂ A ∧ x ∈ zeroLocus ℂ B := by
  simp only [mem_zeroLocus_iff]
  change A ⊔ B ≤ RingHom.ker (aeval x).toRingHom ↔
    A ≤ RingHom.ker (aeval x).toRingHom ∧ B ≤ RingHom.ker (aeval x).toRingHom
  exact sup_le_iff

private lemma constant_stratum {N : ℕ} {S : Set (Coord N)} {t : Coord N → ℝ≥0∞}
    {v : ℝ≥0∞} (h : ∀ x ∈ S, t x = v) : ConstructibleOn S t := by
  refine ⟨1, fun _ => ⊥, fun _ => ⊤, fun _ => v, ?_, ?_⟩
  · intro x _
    exact ⟨0, by simp [zeroLocus_bot, zeroLocus_top]⟩
  · exact fun _ x hx => h x hx.1

private lemma adjoin_complement {N : ℕ} {S : Set (Coord N)} {P : Equations N}
    {t : Coord N → ℝ≥0∞} {w : ℝ≥0∞}
    (hopen : ∀ x ∈ S, x ∉ zeroLocus ℂ P → t x = w)
    (hclosed : ConstructibleOn (S ∩ zeroLocus ℂ P) t) : ConstructibleOn S t := by
  classical
  obtain ⟨k, A, B, v, cover, values⟩ := hclosed
  refine ⟨k + 1, Fin.cases ⊥ (fun j => A j ⊔ P), Fin.cases P B,
    Fin.cases w v, ?_, ?_⟩
  · intro x hx
    by_cases hp : x ∈ zeroLocus ℂ P
    · obtain ⟨j, hj⟩ := cover x ⟨hx, hp⟩
      refine ⟨j.succ, ?_⟩
      simpa only [Fin.cases_succ] using
        (show x ∈ zeroLocus ℂ (A j ⊔ P) \ zeroLocus ℂ (B j) from
          ⟨mem_chart_sup.mpr ⟨hj.1, hp⟩, hj.2⟩)
    · refine ⟨0, ?_⟩
      simp [zeroLocus_bot, hp]
  · intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · intro x hx
      exact hopen x hx.1 (by simpa only [Fin.cases_zero] using hx.2.2)
    · intro x hx
      simp only [Fin.cases_succ] at hx ⊢
      obtain ⟨ha, hp⟩ := mem_chart_sup.mp hx.2.1
      exact values a x ⟨⟨hx.1, hp⟩, ⟨ha, hx.2.2⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_346737.main := by
  intro h1 h2 N n c I Y hn hc hI hY hle hcoords i
  obtain ⟨hoff, hpoint⟩ := h1 N n c I Y hn hc hI hY hle hcoords i
  by_cases hz : c = 0
  · exact constant_stratum (fun x hx => hoff x hx (Or.inl hz))
  by_cases hp : c = n
  · exact hpoint hp
  exact adjoin_complement (fun x hx h => hoff x hx (Or.inr h))
    (h2 N n c I Y hn (Nat.pos_of_ne_zero hz) (lt_of_le_of_ne hc hp) hI hY hle hcoords i)

end OMA.R_mo_346737_R1
