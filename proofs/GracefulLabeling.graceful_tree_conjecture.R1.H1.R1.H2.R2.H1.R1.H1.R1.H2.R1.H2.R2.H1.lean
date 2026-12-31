import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @LiamQuatrevaux
-- Even-b spider family inside the non-caterpillar boundary remainder.

namespace OMA.SpiderBoundaryEven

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

/-- Position of S(1^a, 2^(2r+2), 3^c) seen in S(1^(a+1), 2^(2r+1), 3^c). -/
def psi (a r c p : ℕ) : ℕ := if p ≤ a + (2 * r + 2) + c then p else p - 1

/-- Inverse of `psi` away from the new vertex. -/
def phi (a r c q : ℕ) : ℕ := if q ≤ a + (2 * r + 2) + c then q else q + 1

/-- The label of position p, for b = 2r+2. -/
def labE (a r c p : ℕ) : ℕ :=
  if p = a + (2 * r + 2) + c + 1 then a + 2 * (2 * r + 2) + 3 * c
  else a + 2 * (2 * r + 2) + 3 * c - 1 - lab (a + 1) r c (psi a r c p)

lemma psi_le (a r c p : ℕ) (hp : p ≤ a + 2 * (2 * r + 2) + 3 * c) :
    psi a r c p ≤ a + 1 + 2 * (2 * r + 1) + 3 * c := by
  unfold psi; split_ifs <;> omega

lemma labE_le (a r c p : ℕ) :
    labE a r c p ≤ a + 2 * (2 * r + 2) + 3 * c := by
  unfold labE; split_ifs <;> omega

lemma labE_inj (a r c p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 2) + 3 * c)
    (hq : q ≤ a + 2 * (2 * r + 2) + 3 * c) (h : labE a r c p = labE a r c q) : p = q := by
  have hp' := psi_le a r c p hp
  have hq' := psi_le a r c q hq
  have lp := lab_le (a + 1) r c _ hp'
  have lq := lab_le (a + 1) r c _ hq'
  unfold labE at h
  split_ifs at h with e1 e2 e2
  · omega
  · omega
  · omega
  · have e : lab (a + 1) r c (psi a r c p) = lab (a + 1) r c (psi a r c q) := by omega
    have := lab_inj (a + 1) r c _ _ hp' hq' e
    unfold psi at this
    split_ifs at this <;> omega

lemma labE_phi (a r c q : ℕ) (hq : q ≤ a + 1 + 2 * (2 * r + 1) + 3 * c) :
    labE a r c (phi a r c q) = a + 2 * (2 * r + 2) + 3 * c - 1 - lab (a + 1) r c q := by
  have hpsi : psi a r c (phi a r c q) = q := by
    unfold psi phi; split_ifs <;> omega
  have hne : phi a r c q ≠ a + (2 * r + 2) + c + 1 := by
    unfold phi; split_ifs <;> omega
  rw [labE, if_neg hne, hpsi]

lemma labE_cover (a r c d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 2 * (2 * r + 2) + 3 * c) :
    ∃ x y, SpiderRel a (2 * r + 2) c x y ∧ Nat.dist (labE a r c x) (labE a r c y) = d := by
  by_cases hm : d = a + 2 * (2 * r + 2) + 3 * c
  · have e1 : labE a r c (a + 1) = 0 := by
      rw [labE, if_neg (by omega), psi, if_pos (by omega), lab, if_neg (by omega), if_pos le_rfl]
      omega
    have e2 : labE a r c (a + (2 * r + 2) + c + 1) = a + 2 * (2 * r + 2) + 3 * c := by
      rw [labE, if_pos rfl]
    refine ⟨a + 1, a + (2 * r + 2) + c + 1, ?_, ?_⟩
    · unfold SpiderRel; omega
    · rw [e1, e2]; unfold Nat.dist; omega
  · obtain ⟨x, y, hxy, hd⟩ := lab_cover (a + 1) r c d h1 (by omega)
    have hx : x ≤ a + 1 + 2 * (2 * r + 1) + 3 * c := by unfold SpiderRel at hxy; omega
    have hy : y ≤ a + 1 + 2 * (2 * r + 1) + 3 * c := by unfold SpiderRel at hxy; omega
    have lx := lab_le (a + 1) r c x hx
    have ly := lab_le (a + 1) r c y hy
    refine ⟨phi a r c x, phi a r c y, ?_, ?_⟩
    · unfold SpiderRel at hxy ⊢
      unfold phi
      split_ifs <;> omega
    · rw [labE_phi a r c x hx, labE_phi a r c y hy]
      unfold Nat.dist at hd ⊢
      omega

/-- Positions form: for b even and positive and any a, c, there is a labeling of the positions
0..m, injective and bounded by m, whose parent-child differences cover 1..m. -/
theorem spider_positions (a b c : ℕ) (hb : Even b) (hb0 : 0 < b) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * b + 3 * c, L p ≤ a + 2 * b + 3 * c) ∧
      (∀ p ≤ a + 2 * b + 3 * c, ∀ q ≤ a + 2 * b + 3 * c, L p = L q → p = q) ∧
      ∀ d, 1 ≤ d → d ≤ a + 2 * b + 3 * c →
        ∃ x y, SpiderRel a b c x y ∧ Nat.dist (L x) (L y) = d := by
  obtain ⟨s, hs⟩ := hb
  obtain ⟨r, rfl⟩ : ∃ r, b = 2 * r + 2 := ⟨s - 1, by omega⟩
  exact ⟨labE a r c, fun p _ => labE_le a r c p,
    fun p hp q hq h => labE_inj a r c p q hp hq h, fun d h1 h2 => labE_cover a r c d h1 h2⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderBoundaryEven

open SimpleGraph OMA.SpiderBoundaryEven in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro V _ _ T _ K tree hclass nr ncat m5 ns hK1 hK2 validDef validExists boundary
  obtain ⟨a, b, c, φ, ⟨hb, hb0⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a b c (φ u) (φ v) ∨ SpiderRel a b c (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c := by
    have h1 := tree.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions a b c hb hb0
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
