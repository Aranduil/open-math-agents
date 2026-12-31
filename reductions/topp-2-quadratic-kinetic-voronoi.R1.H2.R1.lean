import OMAReductions.R_topp_2_quadratic_kinetic_voronoi_R1

-- Credit: @qixingyiguan
namespace OMA.R_topp_2_quadratic_kinetic_voronoi_R1_H2_R1

open OMA.S_topp_2_quadratic_kinetic_voronoi Finset Polynomial

/-- Only a supporting line or an empty circle can cause a change. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Motion n), Generic M → ∀ t, IsChange M t →
    ∃ s, Event M t s ∧
      ((s.card = 3 ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        (∀ i ∈ s, a * M.pos i t 0 + b * M.pos i t 1 = c) ∧
        (∀ i, a * M.pos i t 0 + b * M.pos i t 1 ≤ c)) ∨
      (s.card = 4 ∧ Face M t s))

/-- Count distinct labels, ignoring the number of times each one occurs. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (M : Motion n), Generic M →
    (¬ ∃ (w : Pt) (E : Finset (Fin n)), E.card ≤ 1 ∧ ∀ i ∉ E, M.v i = w) →
    ∃ S : Finset (Finset (Fin n)), S.card ≤ C * n^2 ∧
    ∀ (t : ℝ) (s : Finset (Fin n)),
      ((s.card = 3 ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        (∀ i ∈ s, a * M.pos i t 0 + b * M.pos i t 1 = c) ∧
        (∀ i, a * M.pos i t 0 + b * M.pos i t 1 ≤ c)) ∨
      (s.card = 4 ∧ Face M t s)) → s ∈ S

/-- Fix one ordering of each label. The orientation and in-circle
determinants have degrees at most two and four respectively. -/
def H3 : Prop :=
  ∀ (n : ℕ) (M : Motion n), Generic M → ∀ s : Finset (Fin n),
    ∃ p : ℝ[X], p.natDegree ≤ 4 ∧ Crosses (fun t => p.eval t) ∧
      ∀ t, Event M t s → p.eval t = 0

lemma crossing_ne_zero (p : ℝ[X]) (h : Crosses fun t => p.eval t) : p ≠ 0 := by
  intro eq
  subst p
  obtain ⟨ε,he,hc⟩ := h 0 (by simp)
  have hx := hc (-ε/2) ⟨by linarith, by linarith⟩ (ε/2) ⟨by linarith, by linarith⟩
  simp at hx

theorem main : H1 → H2 → H3 → OMA.R_topp_2_quadratic_kinetic_voronoi_R1.H2 := by
  classical
  rintro active ⟨C,bound⟩ poly
  refine ⟨4*C,?_⟩
  intro n M hg hn
  obtain ⟨S,hs,labels⟩ := bound n M hg hn
  choose p deg cross zero using poly n M hg
  let R := fun s => (p s).roots.toFinset
  have small (s) : (R s).card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg s))
  have cover : {t : ℝ | IsChange M t} ⊆ (↑(S.biUnion R) : Set ℝ) := by
    intro t ht
    obtain ⟨s,ev,h⟩ := active n M hg t ht
    refine mem_biUnion.mpr ⟨s,labels t s h,?_⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (crossing_ne_zero _ (cross s))).mpr (zero s t ev))
  have bound' : (S.biUnion R).card ≤ 4*C*n^2 := by
    calc
      _ ≤ ∑ s ∈ S, (R s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ S, 4 := sum_le_sum fun s _ => small s
      _ = 4 * S.card := by simp [Nat.mul_comm]
      _ ≤ 4 * (C*n^2) := Nat.mul_le_mul_left _ hs
      _ = _ := (Nat.mul_assoc _ _ _).symm
  apply (Set.encard_mono cover).trans
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast bound'

end OMA.R_topp_2_quadratic_kinetic_voronoi_R1_H2_R1
