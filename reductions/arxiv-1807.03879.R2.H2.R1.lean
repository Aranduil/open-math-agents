import OMAReductions.R_arxiv_1807_03879_R2

-- Credit: @qixingyiguan
namespace OMA.R_arxiv_1807_03879_R2_H2_R1

open OMA.S_arxiv_1807_03879 Filter Topology

private noncomputable def freq {X : Type} [Fintype X] (P : X → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Fintype.card X

private lemma sandwich {X : Type} [Fintype X] [Nonempty X] (P Q R : X → Prop)
    (h : ∀ x, P x → Q x → R x) :
    freq P + freq Q - 1 ≤ freq R ∧ freq R ≤ 1 := by
  classical
  let A := Finset.univ.filter P
  let B := Finset.univ.filter Q
  let D := Finset.univ.filter R
  have inc : A ∩ B ⊆ D := by
    intro x hx
    simp only [A, B, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    exact h x hx.1 hx.2
  have count : A.card + B.card ≤ D.card + Fintype.card X := by
    have he := Finset.card_union_add_card_inter A B
    have hu := Finset.card_le_univ (A ∪ B)
    have hi := Finset.card_le_card inc
    omega
  have pos : (0 : ℝ) < Fintype.card X := by positivity
  unfold freq
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (A.card : ℝ) / (Fintype.card X : ℝ) + (B.card : ℝ) / (Fintype.card X : ℝ) - 1 ≤ (D.card : ℝ) / (Fintype.card X : ℝ) ∧
    (D.card : ℝ) / (Fintype.card X : ℝ) ≤ 1
  constructor
  · rw [← add_div, sub_le_iff_le_add, div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne',
        one_mul]
    exact_mod_cast count
  · rw [div_le_iff₀ pos, one_mul]
    exact_mod_cast Finset.card_le_univ D

private def test (cut : ℕ → ℕ → Prop) (n k : ℕ) (ε : ℝ)
    (x : Fin k → alternatingGroup (Fin n)) : Prop :=
  ∀ Y : Finset (alternatingGroup (Fin n)),
    2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
    cut Y.card (Fintype.card (alternatingGroup (Fin n))) →
    ε * Y.card ≤ edgesOut (symmGens x) Y

private def regime (cut : ℕ → ℕ → Prop) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∃ ε : ℝ, 0 < ε ∧
    Tendsto (fun n => freq (test cut n k ε)) atTop (𝓝 1)

/-- The small-set test, up to the square root of the group order. -/
def H1 : Prop := regime (fun s N => s^2 ≤ N)

/-- The complementary test, still restricted to at most half the group. -/
def H2 : Prop := regime (fun s N => N < s^2)

theorem main : H1 → H2 → OMA.R_arxiv_1807_03879_R2.H2 := by
  rintro ⟨K, small⟩ ⟨L, large⟩
  let k := 2 * (K + L + 1) + 1
  obtain ⟨a, ha, ta⟩ := small k (by unfold k; omega)
  obtain ⟨b, hb, tb⟩ := large k (by unfold k; omega)
  refine ⟨k, by unfold k; omega, by unfold k; omega, min a b, lt_min ha hb, ?_⟩
  let p (n : ℕ) := freq (test (fun s N => s^2 ≤ N) n k a)
  let q (n : ℕ) := freq (test (fun s N => N < s^2) n k b)
  have bounds (n : ℕ) : p n + q n - 1 ≤ expandingProbability n k (min a b) ∧
      expandingProbability n k (min a b) ≤ 1 := by
    let R (x : Fin k → alternatingGroup (Fin n)) := IsExpanding (min a b) (symmGens x)
    have eq : expandingProbability n k (min a b) = freq R := by
      simp only [expandingProbability, freq, R, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [eq]
    apply sandwich
    intro x h₁ h₂ Y hy
    rcases le_or_gt (Y.card ^ 2) (Fintype.card (alternatingGroup (Fin n))) with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left a b) (Nat.cast_nonneg _)).trans
        (h₁ Y hy h)
    · exact (mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg _)).trans
        (h₂ Y hy h)
  have tend : Tendsto (fun n => p n + q n - 1) atTop (𝓝 1) := by
    have h := (ta.add tb).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tend tendsto_const_nhds
    (fun n => (bounds n).1) (fun n => (bounds n).2)

end OMA.R_arxiv_1807_03879_R2_H2_R1
