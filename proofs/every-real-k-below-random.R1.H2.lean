import OMAReductions.R_every_real_k_below_random_R1

-- Credit: @chrisneeley
-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at every-real-k-below-random.R1.H3.R1.H2.R1.H1.

-- Step every-real-k-below-random.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction every-real-k-below-random.R1.H3.R1.H2.R1
-- Credit: @BeckettKaplinski
-- H1 := ∀ U : List Bool →. List Bool, IsOptimal U →     ∃ y : ℕ → Bool, ∃ c : ℕ, ∀ n : ℕ,       (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)

open MeasureTheory Set OMA.S_every_real_k_below_random
open scoped ENNReal

namespace CoinWords

private def cyl (w : List Bool) : Set (ℕ → Bool) :=
  (↑(Finset.range w.length) : Set ℕ).pi fun i => {w[i]?.getD false}

private lemma bits {w : List Bool} {y : ℕ → Bool} (h : y ∈ cyl w)
    (i : ℕ) (hi : i < w.length) : y i = w[i] := by
  have e : y i = w[i]?.getD false := h i (Finset.mem_range.mpr hi)
  simpa [List.getElem?_eq_getElem hi] using e

private lemma comparable {p q : List Bool} {y : ℕ → Bool}
    (hp : y ∈ cyl p) (hq : y ∈ cyl q) (h : p.length ≤ q.length) : p <+: q :=
  List.prefix_iff_getElem.mpr ⟨h, fun i hi =>
    (bits hp i hi).symm.trans (bits hq i (hi.trans_le h))⟩

private lemma start (y : ℕ → Bool) (n : ℕ) : y ∈ cyl (initSeg y n) := by
  intro i hi
  have h := Finset.mem_range.mp hi
  change y i = (initSeg y n)[i]?.getD false
  rw [List.getElem?_eq_getElem h]
  simp [initSeg]

private noncomputable abbrev coin : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

private lemma mass (w : List Bool) : coin (cyl w) = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  unfold coin cyl
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

end CoinWords

open CoinWords

theorem OMA.solution : OMA.R_every_real_k_below_random_R1.H2 := by
  classical
  intro U hU
  let D := {p : List Bool // ∃ w ∈ U p, p.length < w.length}
  choose out hout hlen using fun p : D => p.property
  have dom (p : D) : (U p.val).Dom := (hout p).choose
  have disj : Pairwise (Function.onFun Disjoint (fun p : D => cyl p.val)) := by
    intro p q ne
    apply Set.disjoint_left.mpr
    intro y hp hq
    apply ne
    apply Subtype.ext
    rcases le_total p.val.length q.val.length with h|h
    · exact hU.1.2 _ _ (dom p) (dom q) (comparable hp hq h)
    · exact (hU.1.2 _ _ (dom q) (dom p) (comparable hq hp h)).symm
  have budget : (∑' p : D, coin (cyl p.val)) ≤ 1 := by
    have meas (p : D) : MeasurableSet (cyl p.val) := by
      unfold cyl
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
    rw [← measure_iUnion disj meas]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
  have half : (2 : ℝ≥0∞)⁻¹ < 1 := by norm_num
  have small : coin (⋃ p : D, cyl (out p)) < 1 := by
    calc
      _ ≤ ∑' p : D, coin (cyl (out p)) := measure_iUnion_le _
      _ ≤ ∑' p : D, (2 : ℝ≥0∞)⁻¹ * coin (cyl p.val) := by
        apply ENNReal.tsum_le_tsum
        intro p
        rw [mass, mass, ← pow_succ']
        exact pow_le_pow_of_le_one (by positivity) half.le (hlen p)
      _ = (2 : ℝ≥0∞)⁻¹ * ∑' p : D, coin (cyl p.val) := ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_right budget _
      _ < 1 := by rw [mul_one]; exact half
  have ex : ∃ y, y ∉ ⋃ p : D, cyl (out p) := by
    by_contra! h
    rw [Set.eq_univ_of_forall h, measure_univ] at small
    exact lt_irrefl _ small
  obtain ⟨y,hy⟩ := ex
  refine ⟨y,0,fun n => ?_⟩
  simp only [Nat.cast_zero, add_zero, K]
  refine le_iInf fun p => le_iInf fun hp => ENat.natCast_le_natCast.mpr ?_
  by_contra! h
  have hl : p.length < (initSeg y n).length := by simpa [initSeg] using h
  let d : D := ⟨p,_,hp,hl⟩
  apply hy
  apply Set.mem_iUnion.mpr
  refine ⟨d, ?_⟩
  rw [Part.mem_unique (hout d) hp]
  exact start y n
