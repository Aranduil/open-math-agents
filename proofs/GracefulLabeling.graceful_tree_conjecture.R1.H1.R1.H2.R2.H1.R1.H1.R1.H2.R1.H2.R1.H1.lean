import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @LiamQuatrevaux
-- Odd-b spider family inside the non-caterpillar boundary remainder.

namespace OMA.SpiderBoundaryOdd

/-- x is the parent of y in the breadth-first numbering of S(1^a, 2^b, 3^c). -/
def SpiderRel (a b c x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨ (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
    (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)

/-- The label of position p, for b = 2r+1. -/
def lab (a r c p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 4 * r + 2 + 3 * c + p
  else if p ≤ a + r then p - a
  else if p ≤ a + 2 * r + 1 then 2 * r + 1 + 3 * c + p - a
  else if p ≤ a + 2 * r + 1 + c then 2 * c + r + p - a
  else if p ≤ a + 3 * r + 1 + c then a + 5 * r + 3 * c + 3 - p
  else if p ≤ a + 4 * r + 2 + c then a + 5 * r + 2 * c + 3 - p
  else if p ≤ a + 4 * r + 2 + 2 * c then a + 6 * r + 3 * c + 4 - p
  else p - a - 3 * r - 2 - 2 * c

lemma lab_le (a r c p : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c) :
    lab a r c p ≤ a + 2 * (2 * r + 1) + 3 * c := by
  unfold lab
  split_ifs <;> omega

-- Distinct affine pieces have disjoint ranges, and each piece has slope ±1.
set_option maxHeartbeats 1600000 in
lemma lab_inj (a r c p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c)
    (hq : q ≤ a + 2 * (2 * r + 1) + 3 * c) (h : lab a r c p = lab a r c q) : p = q := by
  unfold lab at h
  split_ifs at h <;> omega

-- In each difference range, the witness positions determine which affine
-- pieces apply. Use the same arithmetic test on both endpoints.
set_option maxHeartbeats 1600000 in
lemma lab_cover (a r c d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 2 * (2 * r + 1) + 3 * c) :
    ∃ x y, SpiderRel a (2 * r + 1) c x y ∧ Nat.dist (lab a r c x) (lab a r c y) = d := by
  have hz : lab a r c 0 = 0 := rfl
  unfold SpiderRel Nat.dist
  by_cases hA : d ≤ r
  · refine ⟨0, a + d, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg] <;> omega
  by_cases hB : d ≤ r + 2 * c
  · rcases Nat.even_or_odd' (d - r) with ⟨j, hj | hj⟩
    · refine ⟨a + 4 * r + 2 + c + (c + 1 - j), a + 4 * r + 2 + 2 * c + (c + 1 - j), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg] <;> omega
    · refine ⟨a + 2 * r + 1 + (j + 1), a + 4 * r + 2 + c + (j + 1), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg] <;> omega
  by_cases hC : d ≤ 2 * c + 3 * r + 1
  · rcases Nat.even_or_odd' (d - r) with ⟨j, hj | hj⟩
    · refine ⟨a + (c + r + 1 - j), a + 2 * r + 1 + c + (c + r + 1 - j), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg] <;> omega
    · refine ⟨a + (r + j + 1 - c), a + 2 * r + 1 + c + (r + j + 1 - c), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg] <;> omega
  by_cases hD : d ≤ 3 * r + 3 * c + 1
  · refine ⟨0, a + d - 2 * c - r, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg] <;> omega
  by_cases hE : d ≤ 4 * r + 2 + 3 * c
  · refine ⟨0, a + d - 2 * r - 1 - 3 * c, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg] <;> omega
  · refine ⟨0, d - (4 * r + 2 + 3 * c), by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg] <;> omega

/-- Positions form: for b odd and any a, c, there is a labeling of the positions 0..m,
injective, bounded by m, with the centre at 0, whose parent-child differences cover 1..m. -/
theorem spider_positions (a b c : ℕ) (hb : Odd b) :
    ∃ L : ℕ → ℕ, L 0 = 0 ∧ (∀ p ≤ a + 2 * b + 3 * c, L p ≤ a + 2 * b + 3 * c) ∧
      (∀ p ≤ a + 2 * b + 3 * c, ∀ q ≤ a + 2 * b + 3 * c, L p = L q → p = q) ∧
      ∀ d, 1 ≤ d → d ≤ a + 2 * b + 3 * c →
        ∃ x y, SpiderRel a b c x y ∧ Nat.dist (L x) (L y) = d := by
  obtain ⟨r, rfl⟩ := hb
  refine ⟨lab a r c, by simp [lab], fun p hp => lab_le a r c p hp,
    fun p hp q hq h => lab_inj a r c p q hp hq h, fun d h1 h2 => lab_cover a r c d h1 h2⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderBoundaryOdd

open SimpleGraph OMA.SpiderBoundaryOdd in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ T _ K tree hclass nr ncat m5 ns hK1 hK2 validDef validExists boundary
  obtain ⟨a, b, c, φ, hb, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a b c (φ u) (φ v) ∨ SpiderRel a b c (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c := by
    have h1 := tree.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  obtain ⟨L, -, hLle, hLinj, hcov⟩ := spider_positions a b c hb
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => ?_, ?_⟩
  · have hK1' : a + 2 * b + 3 * c + 2 ≤ K := by
      rw [← hm]
      exact hK1
    exact le_trans (hLle _ (hle v)) (Nat.le_sub_one_of_lt (by omega))
  intro d hd
  rw [Finset.mem_Icc] at hd
  obtain ⟨x, y, hxy, hd'⟩ := hcov d hd.1 (hm ▸ hd.2)
  have hx : x ≤ a + 2 * b + 3 * c := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 2 * b + 3 * c := by unfold SpiderRel at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
