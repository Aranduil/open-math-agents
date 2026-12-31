import OMAStatements.S_e_pseudosegment_cutting
import Mathlib

-- Reduction e-pseudosegment-cutting.R1 of Cutting n circles into pseudosegments: Ω(n^{4/3}) vs O(n^{13/9+ε}) cuts
-- Credit: @thatoneguy006
-- Statement by @huynd2210. Source: https://lefttosolve.com/cs/p/e-pseudosegment-cutting
-- Lens approach: Tamaki and Tokuyama, as reviewed by Chan and Zheng, §1.1,
-- https://arxiv.org/abs/2612.08300. Their 13/9 exponent does not give the bound below.

namespace OMA.R_e_pseudosegment_cutting_R1

open OMA.S_e_pseudosegment_cutting

/-- Hit each short lens in the interior of at least one side. Both orientations
are allowed. The marks are unsorted, with no obligation to construct pieces. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n →
    ∀ C : Fin n → OMA.S_e_pseudosegment_cutting.Circle, Function.Injective C →
      ∃ M : Fin n → Finset ℝ,
        ((∑ i : Fin n, (M i).card : ℕ) : ℝ) ≤ K * (n : ℝ) ^ ((4 : ℝ) / 3 + ε) ∧
        (∀ i, ∀ t ∈ M i, 0 < t ∧ t < 2 * Real.pi) ∧
        ∀ i j : Fin n, i ≠ j → ∀ p q : ℝ × ℝ, p ≠ q →
        ∀ a b c d : ℝ,
          (0 ≤ a ∧ a < b ∧ b ≤ 2 * Real.pi ∧ b - a ≤ 2 * Real.pi / 3 ∧
            (((C i).point a = p ∧ (C i).point b = q) ∨
             ((C i).point a = q ∧ (C i).point b = p))) →
          (0 ≤ c ∧ c < d ∧ d ≤ 2 * Real.pi ∧ d - c ≤ 2 * Real.pi / 3 ∧
            (((C j).point c = p ∧ (C j).point d = q) ∨
             ((C j).point c = q ∧ (C j).point d = p))) →
          (∃ t ∈ M i, a < t ∧ t < b) ∨ (∃ t ∈ M j, c < t ∧ t < d)

/-- Single-circle geometry. Adjoin 0, 2π/3 and 4π/3 and sort the distinct
angles. The last closed arc then ends at 2π without crossing the origin. -/
def H2 : Prop :=
  ∀ (C : OMA.S_e_pseudosegment_cutting.Circle) (M : Finset ℝ),
    (∀ t ∈ M, 0 < t ∧ t < 2 * Real.pi) →
    ∃ cut : CircleCut, cut.count ≤ M.card + 3 ∧
      (∀ j : Fin cut.count, ∃ a b : ℝ,
        0 ≤ a ∧ a < b ∧ b ≤ 2 * Real.pi ∧ b - a ≤ 2 * Real.pi / 3 ∧
        cut.piece C j = C.arc a b ∧ ¬ ∃ t ∈ M, a < t ∧ t < b) ∧
      ∀ j k : Fin cut.count, j ≠ k →
        (cut.piece C j ∩ cut.piece C k).Subsingleton

/-- Two points on a piece determine a shorter unmarked side. Keeping both
possible orders is important because the two circles are oriented separately. -/
lemma side {C : OMA.S_e_pseudosegment_cutting.Circle} {M : Finset ℝ}
    {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (cell : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 2 * Real.pi ∧ b - a ≤ 2 * Real.pi / 3 ∧
      S = C.arc a b ∧ ¬ ∃ t ∈ M, a < t ∧ t < b)
    (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) :
    ∃ u v : ℝ, (0 ≤ u ∧ u < v ∧ v ≤ 2 * Real.pi ∧ v - u ≤ 2 * Real.pi / 3 ∧
      ((C.point u = p ∧ C.point v = q) ∨ (C.point u = q ∧ C.point v = p))) ∧
      ¬ ∃ t ∈ M, u < t ∧ t < v := by
  obtain ⟨a, b, ha, _, hb, width, eq, clear⟩ := cell
  rw [eq] at hp hq
  obtain ⟨x, ax, xb, px⟩ := hp
  obtain ⟨y, ay, yb, qy⟩ := hq
  rcases lt_trichotomy x y with h | h | h
  · refine ⟨x, y, ⟨ha.trans ax, h, yb.trans hb, by linarith, Or.inl ⟨px.symm, qy.symm⟩⟩, ?_⟩
    rintro ⟨t, ht, xt, ty⟩
    exact clear ⟨t, ht, ax.trans_lt xt, ty.trans_le yb⟩
  · exact (ne (px.trans ((congrArg C.point h).trans qy.symm))).elim
  · refine ⟨y, x, ⟨ha.trans ay, h, xb.trans hb, by linarith, Or.inr ⟨qy.symm, px.symm⟩⟩, ?_⟩
    rintro ⟨t, ht, yt, tx⟩
    exact clear ⟨t, ht, ay.trans_lt yt, tx.trans_le xb⟩

theorem main : H1 → H2 → type_of% @OMA.S_e_pseudosegment_cutting.main := by
  intro mark realize ε he
  obtain ⟨K, hK, select⟩ := mark ε he
  refine ⟨K + 3, by linarith, ?_⟩
  intro n hn C inj
  obtain ⟨M, budget, interior, hit⟩ := select n hn C inj
  let cuts := fun i => Classical.choose (realize (C i) (M i) (interior i))
  have spec (i : Fin n) := Classical.choose_spec (realize (C i) (M i) (interior i))
  refine ⟨cuts, ?_, ?_⟩
  · have total : (∑ i : Fin n, (cuts i).count) ≤ (∑ i : Fin n, (M i).card) + n * 3 := by
      calc
        _ ≤ ∑ i : Fin n, ((M i).card + 3) := Finset.sum_le_sum fun i _ => (spec i).1
        _ = _ := by simp [Finset.sum_add_distrib]
    have lifted : ((∑ i : Fin n, (cuts i).count : ℕ) : ℝ) ≤
        ((∑ i : Fin n, (M i).card : ℕ) : ℝ) + (n : ℝ) * 3 := by exact_mod_cast total
    have scale : (n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3 + ε) :=
      Real.self_le_rpow_of_one_le (by exact_mod_cast hn) (by linarith)
    linarith only [lifted, budget, scale]
  · intro i j k l different p q hp hp' hq hq'
    by_cases same : i = k
    · subst k
      have jne : j ≠ l := by
        intro eq
        subst l
        exact different rfl
      exact (spec i).2.2 j l jne ⟨hp, hp'⟩ ⟨hq, hq'⟩
    by_contra ne
    obtain ⟨a, b, left, miss⟩ := side ((spec i).2.1 j) hp hq ne
    obtain ⟨c, d, right, miss'⟩ := side ((spec k).2.1 l) hp' hq' ne
    exact (hit i k same p q ne a b c d left right).elim miss miss'

end OMA.R_e_pseudosegment_cutting_R1
