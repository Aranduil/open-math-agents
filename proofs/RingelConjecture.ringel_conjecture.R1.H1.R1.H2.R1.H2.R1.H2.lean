import OMAReductions.R_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Every three-tier spider S(1^a, 2^b, 3^c) is graceful (uniting b = 0, b odd, and b even
-- positive; adapted from @mht77 and @semyonfox).

namespace OMA.P_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1_H2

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

set_option maxHeartbeats 1600000 in
lemma lab_inj (a r c p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c)
    (hq : q ≤ a + 2 * (2 * r + 1) + 3 * c) (h : lab a r c p = lab a r c q) : p = q := by
  unfold lab at h
  split_ifs at h <;> omega

set_option maxHeartbeats 1600000 in
lemma lab_cover (a r c d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 2 * (2 * r + 1) + 3 * c) :
    ∃ x y, SpiderRel a (2 * r + 1) c x y ∧ Nat.dist (lab a r c x) (lab a r c y) = d := by
  have hz : lab a r c 0 = 0 := rfl
  unfold SpiderRel Nat.dist
  by_cases hA : d ≤ r
  · refine ⟨0, a + d, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg]; try omega
  by_cases hB : d ≤ r + 2 * c
  · rcases Nat.even_or_odd' (d - r) with ⟨j, hj | hj⟩
    · refine ⟨a + 4 * r + 2 + c + (c + 1 - j), a + 4 * r + 2 + 2 * c + (c + 1 - j), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg]; try omega
    · refine ⟨a + 2 * r + 1 + (j + 1), a + 4 * r + 2 + c + (j + 1), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg]; try omega
  by_cases hC : d ≤ 2 * c + 3 * r + 1
  · rcases Nat.even_or_odd' (d - r) with ⟨j, hj | hj⟩
    · refine ⟨a + (c + r + 1 - j), a + 2 * r + 1 + c + (c + r + 1 - j), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg]; try omega
    · refine ⟨a + (r + j + 1 - c), a + 2 * r + 1 + c + (r + j + 1 - c), by omega, ?_⟩
      simp (disch := omega) only [lab, if_pos, if_neg]; try omega
  by_cases hD : d ≤ 3 * r + 3 * c + 1
  · refine ⟨0, a + d - 2 * c - r, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg]; try omega
  by_cases hE : d ≤ 4 * r + 2 + 3 * c
  · refine ⟨0, a + d - 2 * r - 1 - 3 * c, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg]; try omega
  · refine ⟨0, d - (4 * r + 2 + 3 * c), by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [lab, if_pos, if_neg]; try omega

/-- Position of S(1^a, 2^(2r+2), 3^c) seen in S(1^(a+1), 2^(2r+1), 3^c). -/
def psiE (a r c p : ℕ) : ℕ := if p ≤ a + (2 * r + 2) + c then p else p - 1

/-- Inverse of psiE away from the new vertex. -/
def phiE (a r c q : ℕ) : ℕ := if q ≤ a + (2 * r + 2) + c then q else q + 1

/-- The label of position p, for b = 2r+2. -/
def labE (a r c p : ℕ) : ℕ :=
  if p = a + (2 * r + 2) + c + 1 then a + 2 * (2 * r + 2) + 3 * c
  else a + 2 * (2 * r + 2) + 3 * c - 1 - lab (a + 1) r c (psiE a r c p)

lemma psiE_le (a r c p : ℕ) (hp : p ≤ a + 2 * (2 * r + 2) + 3 * c) :
    psiE a r c p ≤ a + 1 + 2 * (2 * r + 1) + 3 * c := by
  unfold psiE; split_ifs <;> omega

lemma labE_le (a r c p : ℕ) :
    labE a r c p ≤ a + 2 * (2 * r + 2) + 3 * c := by
  unfold labE; split_ifs <;> omega

lemma labE_inj (a r c p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 2) + 3 * c)
    (hq : q ≤ a + 2 * (2 * r + 2) + 3 * c) (h : labE a r c p = labE a r c q) : p = q := by
  have hp' := psiE_le a r c p hp
  have hq' := psiE_le a r c q hq
  have lp := lab_le (a + 1) r c _ hp'
  have lq := lab_le (a + 1) r c _ hq'
  unfold labE at h
  split_ifs at h with e1 e2 e2
  · omega
  · omega
  · omega
  · have e : lab (a + 1) r c (psiE a r c p) = lab (a + 1) r c (psiE a r c q) := by omega
    have := lab_inj (a + 1) r c _ _ hp' hq' e
    unfold psiE at this
    split_ifs at this <;> omega

lemma labE_phiE (a r c q : ℕ) (_hq : q ≤ a + 1 + 2 * (2 * r + 1) + 3 * c) :
    labE a r c (phiE a r c q) = a + 2 * (2 * r + 2) + 3 * c - 1 - lab (a + 1) r c q := by
  have hpsi : psiE a r c (phiE a r c q) = q := by
    unfold psiE phiE; split_ifs <;> omega
  have hne : phiE a r c q ≠ a + (2 * r + 2) + c + 1 := by
    unfold phiE; split_ifs <;> omega
  rw [labE, if_neg hne, hpsi]

lemma labE_cover (a r c d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 2 * (2 * r + 2) + 3 * c) :
    ∃ x y, SpiderRel a (2 * r + 2) c x y ∧ Nat.dist (labE a r c x) (labE a r c y) = d := by
  by_cases hm : d = a + 2 * (2 * r + 2) + 3 * c
  · have e1 : labE a r c (a + 1) = 0 := by
      rw [labE, if_neg (by omega), psiE, if_pos (by omega), lab, if_neg (by omega), if_pos le_rfl]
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
    refine ⟨phiE a r c x, phiE a r c y, ?_, ?_⟩
    · unfold SpiderRel at hxy ⊢
      unfold phiE
      split_ifs <;> omega
    · rw [labE_phiE a r c x hx, labE_phiE a r c y hy]
      unfold Nat.dist at hd ⊢
      omega

/-- The label of position p, for b = 0 and c = 2h+1. -/
def labO (a h p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 6 * h + 3 + p
  else if p ≤ a + h then p - a
  else if p ≤ a + 2 * h + 1 then 4 * h + 2 + p - a
  else if p ≤ a + 3 * h + 1 then 7 * h + 4 + a - p
  else if p ≤ a + 4 * h + 2 then 5 * h + 3 + a - p
  else p - a - 2 * h - 1

lemma labO_le (a h p : ℕ) (hp : p ≤ a + 3 * (2 * h + 1)) :
    labO a h p ≤ a + 3 * (2 * h + 1) := by
  unfold labO
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
lemma labO_inj (a h p q : ℕ) (hp : p ≤ a + 3 * (2 * h + 1)) (hq : q ≤ a + 3 * (2 * h + 1))
    (e : labO a h p = labO a h q) : p = q := by
  unfold labO at e
  split_ifs at e <;> omega

set_option maxHeartbeats 1600000 in
lemma labO_cover (a h d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 3 * (2 * h + 1)) :
    ∃ x y, SpiderRel a 0 (2 * h + 1) x y ∧ Nat.dist (labO a h x) (labO a h y) = d := by
  have hz : labO a h 0 = 0 := rfl
  unfold SpiderRel Nat.dist
  by_cases hA : d ≤ h
  · refine ⟨0, a + d, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [labO, if_pos, if_neg]; try omega
  by_cases hB : d ≤ 5 * h + 2
  · rcases Nat.even_or_odd' (d - h) with ⟨j, hj | hj⟩
    · by_cases hjh : j ≤ h
      · refine ⟨a + 3 * h + 2 - j, a + 5 * h + 3 - j, by omega, ?_⟩
        simp (disch := omega) only [labO, if_pos, if_neg]; try omega
      · refine ⟨a + j, a + 2 * h + 1 + j, by omega, ?_⟩
        simp (disch := omega) only [labO, if_pos, if_neg]; try omega
    · by_cases hjh : j ≤ h
      · refine ⟨a + 3 * h + 2 + j, a + 5 * h + 3 + j, by omega, ?_⟩
        simp (disch := omega) only [labO, if_pos, if_neg]; try omega
      · refine ⟨a + 2 * h + 1 - j, a + 4 * h + 2 - j, by omega, ?_⟩
        simp (disch := omega) only [labO, if_pos, if_neg]; try omega
  by_cases hC : d ≤ 6 * h + 3
  · refine ⟨0, a + d - 4 * h - 2, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [labO, if_pos, if_neg]; try omega
  · refine ⟨0, d - 6 * h - 3, by omega, ?_⟩
    rw [hz]
    simp (disch := omega) only [labO, if_pos, if_neg]; try omega

/-- Position of S(1^a, 3^(2h+2)) seen in S(1^(a+1), 3^(2h+1)). -/
def psi0 (a h p : ℕ) : ℕ :=
  if p ≤ a + 2 * h + 2 then p else if p ≤ a + 4 * h + 4 then p - 1 else p - 2

/-- Inverse of psi0 away from the two new vertices. -/
def phi0 (a h q : ℕ) : ℕ :=
  if q ≤ a + 2 * h + 2 then q else if q ≤ a + 4 * h + 3 then q + 1 else q + 2

/-- The label of position p, for b = 0 and c = 2h+2. -/
def labV (a h p : ℕ) : ℕ :=
  if p = a + 2 * h + 3 then 0
  else if p = a + 4 * h + 5 then a + 3 * (2 * h + 2)
  else labO (a + 1) h (psi0 a h p) + 1

lemma psi0_le (a h p : ℕ) (hp : p ≤ a + 3 * (2 * h + 2)) :
    psi0 a h p ≤ a + 1 + 3 * (2 * h + 1) := by
  unfold psi0; split_ifs <;> omega

lemma labV_le (a h p : ℕ) (hp : p ≤ a + 3 * (2 * h + 2)) :
    labV a h p ≤ a + 3 * (2 * h + 2) := by
  have := labO_le (a + 1) h _ (psi0_le a h p hp)
  unfold labV; split_ifs <;> omega

lemma labV_inj (a h p q : ℕ) (hp : p ≤ a + 3 * (2 * h + 2)) (hq : q ≤ a + 3 * (2 * h + 2))
    (e : labV a h p = labV a h q) : p = q := by
  have hp' := psi0_le a h p hp
  have hq' := psi0_le a h q hq
  have lp := labO_le (a + 1) h _ hp'
  have lq := labO_le (a + 1) h _ hq'
  unfold labV at e
  split_ifs at e with e1 e2 e3 e4 e3 e4 <;> try omega
  have e' : labO (a + 1) h (psi0 a h p) = labO (a + 1) h (psi0 a h q) := by omega
  have := labO_inj (a + 1) h _ _ hp' hq' e'
  unfold psi0 at this
  split_ifs at this <;> omega

lemma labV_phi0 (a h q : ℕ) (_hq : q ≤ a + 1 + 3 * (2 * h + 1)) :
    labV a h (phi0 a h q) = labO (a + 1) h q + 1 := by
  have hpsi : psi0 a h (phi0 a h q) = q := by
    unfold psi0 phi0; split_ifs <;> omega
  have hne1 : phi0 a h q ≠ a + 2 * h + 3 := by
    unfold phi0; split_ifs <;> omega
  have hne2 : phi0 a h q ≠ a + 4 * h + 5 := by
    unfold phi0; split_ifs <;> omega
  rw [labV, if_neg hne1, if_neg hne2, hpsi]

lemma labV_cover (a h d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ a + 3 * (2 * h + 2)) :
    ∃ x y, SpiderRel a 0 (2 * h + 2) x y ∧ Nat.dist (labV a h x) (labV a h y) = d := by
  have e0 : labV a h (a + 2 * h + 3) = 0 := by rw [labV, if_pos rfl]
  by_cases hm : d = a + 3 * (2 * h + 2)
  · have e2 : labV a h (a + 4 * h + 5) = a + 3 * (2 * h + 2) := by
      rw [labV, if_neg (by omega), if_pos rfl]
    refine ⟨a + 2 * h + 3, a + 4 * h + 5, ?_, ?_⟩
    · unfold SpiderRel; omega
    · rw [e0, e2]; unfold Nat.dist; omega
  by_cases hm1 : d = a + 3 * (2 * h + 2) - 1
  · have e1 : labV a h (a + 1) = a + 3 * (2 * h + 2) - 1 := by
      rw [labV, if_neg (by omega), if_neg (by omega), psi0, if_pos (by omega),
        labO, if_neg (by omega), if_pos le_rfl]
      omega
    refine ⟨a + 1, a + 2 * h + 3, ?_, ?_⟩
    · unfold SpiderRel; omega
    · rw [e0, e1]; unfold Nat.dist; omega
  obtain ⟨x, y, hxy, hd⟩ := labO_cover (a + 1) h d h1 (by omega)
  have hx : x ≤ a + 1 + 3 * (2 * h + 1) := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 1 + 3 * (2 * h + 1) := by unfold SpiderRel at hxy; omega
  refine ⟨phi0 a h x, phi0 a h y, ?_, ?_⟩
  · unfold SpiderRel at hxy ⊢
    unfold phi0
    split_ifs <;> omega
  · rw [labV_phi0 a h x hx, labV_phi0 a h y hy]
    unfold Nat.dist at hd ⊢
    omega

theorem spider_positions_all (a b c : ℕ) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * b + 3 * c, L p ≤ a + 2 * b + 3 * c) ∧
      (∀ p ≤ a + 2 * b + 3 * c, ∀ q ≤ a + 2 * b + 3 * c, L p = L q → p = q) ∧
      ∀ d, 1 ≤ d → d ≤ a + 2 * b + 3 * c →
        ∃ x y, SpiderRel a b c x y ∧ Nat.dist (L x) (L y) = d := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · refine ⟨fun p => p, fun p hp => hp, fun p _ q _ e => e, fun d h1 h2 => ⟨0, d, ?_, ?_⟩⟩
      · unfold SpiderRel; omega
      · dsimp only; unfold Nat.dist; omega
    rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
    · obtain ⟨h, rfl⟩ : ∃ h, k = h + 1 := ⟨k - 1, by omega⟩
      have hc2 : 2 * (h + 1) = 2 * h + 2 := by ring
      rw [hc2]
      exact ⟨labV a h, fun p hp => labV_le a h p (by omega),
        fun p hp q hq e => labV_inj a h p q (by omega) (by omega) e,
        fun d h1 h2 => labV_cover a h d h1 (by omega)⟩
    · exact ⟨labO a k, fun p hp => by have := labO_le a k p (by omega); omega,
        fun p hp q hq e => labO_inj a k p q (by omega) (by omega) e,
        fun d h1 h2 => labO_cover a k d h1 (by omega)⟩
  · rcases Nat.even_or_odd b with he | ho
    · obtain ⟨s, hs⟩ := he
      obtain ⟨r, rfl⟩ : ∃ r, b = 2 * r + 2 := ⟨s - 1, by omega⟩
      exact ⟨labE a r c, fun p _ => labE_le a r c p,
        fun p hp q hq h => labE_inj a r c p q hp hq h,
        fun d h1 h2 => labE_cover a r c d h1 h2⟩
    · obtain ⟨r, rfl⟩ := ho
      exact ⟨lab a r c, fun p hp => lab_le a r c p hp,
        fun p hp q hq h => lab_inj a r c p q hp hq h,
        fun d h1 h2 => lab_cover a r c d h1 h2⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.P_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1_H2

open SimpleGraph OMA.P_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, φ, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a b c (φ u) (φ v) ∨ SpiderRel a b c (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions_all a b c
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => (hLle _ (hle v)).trans_eq hm.symm, ?_⟩
  intro d hd
  rw [Finset.mem_Icc] at hd
  obtain ⟨x, y, hxy, hd'⟩ := hcov d hd.1 (hd.2.trans_eq hm)
  have hx : x ≤ a + 2 * b + 3 * c := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 2 * b + 3 * c := by unfold SpiderRel at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
