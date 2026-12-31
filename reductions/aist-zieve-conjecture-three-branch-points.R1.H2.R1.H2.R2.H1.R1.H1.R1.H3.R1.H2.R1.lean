import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H2.R1 of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H2
-- Credit: @pokemonlover1234
--
-- Losslessly splits the higher-genus both-Const+1 subcase R1.H2 (w + v >= 7) by the
-- multiplicities m = b.count 1 and n = c.count 1 (both >= 1 by gcd = 1, using b <-> c
-- symmetry (x⁻¹, z⁻¹, y⁻¹) to reduce m >= 2, n = 1 to m = 1, n >= 2):
-- 1. H1: 2 <= b.count 1 and 2 <= c.count 1 (A0_ge2).
-- 2. H2: b.count 1 = 1 and c.count 1 = 1 (A0_m1_n1).
-- 3. H3: b.count 1 = 1 and 2 <= c.count 1 (A0_m1_ge2).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

def H1 : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → 11 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a → 3 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    (∃ w v, 3 ≤ w ∧ 3 ≤ v ∧ 7 ≤ w + v ∧
      (∀ x ∈ b, x = w ∨ x = 1) ∧ (∀ y ∈ c, y = v ∨ y = 1)) →
    2 ≤ b.count 1 ∧ 2 ≤ c.count 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → 11 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a → 3 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    (∃ w v, 3 ≤ w ∧ 3 ≤ v ∧ 7 ≤ w + v ∧
      (∀ x ∈ b, x = w ∨ x = 1) ∧ (∀ y ∈ c, y = v ∨ y = 1)) →
    b.count 1 = 1 ∧ c.count 1 = 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → 11 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a → 3 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    (∃ w v, 3 ≤ w ∧ 3 ≤ v ∧ 7 ≤ w + v ∧
      (∀ x ∈ b, x = w ∨ x = 1) ∧ (∀ y ∈ c, y = v ∨ y = 1)) →
    b.count 1 = 1 ∧ 2 ≤ c.count 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c hcc
  rcases hcc with ⟨w, v, hw3, hv3, hwv7, hbw, hcv⟩
  have hb_one : 1 ≤ b.count 1 := by
    by_contra h0
    have h1n : 1 ∉ b := fun hm => h0 (Multiset.count_pos.mpr hm)
    have hdvd : w ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rcases hbw x hx with rfl | rfl
      · exact dvd_rfl
      · exact absurd hx h1n)
    rw [hb.2.2.2] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hc_one : 1 ≤ c.count 1 := by
    by_contra h0
    have h1n : 1 ∉ c := fun hm => h0 (Multiset.count_pos.mpr hm)
    have hdvd : v ∣ c.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      rcases hcv y hy with rfl | rfl
      · exact dvd_rfl
      · exact absurd hy h1n)
    rw [hc.2.2.2] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  by_cases hm2 : 2 ≤ b.count 1
  · by_cases hn2 : 2 ≤ c.count 1
    · exact h1 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c
        ⟨w, v, hw3, hv3, hwv7, hbw, hcv⟩ ⟨hm2, hn2⟩
    · exact swap_bc (h3 d h hh2 hd11 hdeg a c b ha hc hb ha3 hc3 hb3 (by omega) hra2 h2a h3a hrc2 hrb2 hr3c hr3b
        ⟨v, w, hv3, hw3, by omega, hcv, hbw⟩ ⟨by omega, hm2⟩)
  · by_cases hn2 : 2 ≤ c.count 1
    · exact h3 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c
        ⟨w, v, hw3, hv3, hwv7, hbw, hcv⟩ ⟨by omega, hn2⟩
    · exact h2 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c
        ⟨w, v, hw3, hv3, hwv7, hbw, hcv⟩ ⟨by omega, by omega⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1
