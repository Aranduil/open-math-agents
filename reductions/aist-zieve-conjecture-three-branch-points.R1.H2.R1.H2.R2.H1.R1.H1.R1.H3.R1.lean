import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1 of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3
-- Credit: @pokemonlover1234
--
-- Losslessly decomposes the higher-genus r(a) = 2 Const+1 / Both-Spread-1 leaf H3
-- (2 <= h, 11 <= d, 7 + 2h <= d, 4 <= q <= p, r2(b), r2(c) >= 2, r3(b), r3(c) >= 1)
-- into four independent subcases (using b <-> c monodromy symmetry (x⁻¹, z⁻¹, y⁻¹)):
-- 1. H1 (Both-Spread-1): neither b nor c is Const+1, both b.erase 1 and c.erase 1 are spread-1.
-- 2. H2 (A0, w + v >= 7): both b and c are Const+1 with maximal parts w + v >= 7.
-- 3. H3 (w = v = 3): b is {3, 1} and every part of c is <= 3.
-- 4. H4 (A1, w + v >= 7): b is Const+1, c is not Const+1, and 4 <= w or some part of c is >= 4.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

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
    ¬ (∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) →
    ¬ (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) →
    (∃ w v, 3 ≤ w ∧ 3 ≤ v ∧
      (∀ x ∈ b.erase 1, x = w ∨ x = w - 1) ∧ (∀ y ∈ c.erase 1, y = v ∨ y = v - 1)) →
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
    (∀ x ∈ b, x = 3 ∨ x = 1) → (∀ y ∈ c, y ≤ 3) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → 11 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a → 3 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    (∃ w, 3 ≤ w ∧ (∀ x ∈ b, x = w ∨ x = 1) ∧ (4 ≤ w ∨ ∃ y ∈ c, 4 ≤ y)) →
    ¬ (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c hcase _ _ _ _
  have solve_const1 : ∀ B C : Multiset ℕ, Branch d B → Branch d C →
      3 ≤ B.card → 3 ≤ C.card → a.card + B.card + C.card + 2 * h = d + 2 →
      2 ≤ (B.filter (2 ≤ ·)).card → 2 ≤ (C.filter (2 ≤ ·)).card →
      1 ≤ (B.filter (3 ≤ ·)).card → 1 ≤ (C.filter (3 ≤ ·)).card →
      (∃ w, 3 ≤ w ∧ ∀ x ∈ B, x = w ∨ x = 1) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = B ∧ fullCycleType z = C ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro B C hB hC hB3 hC3 hBC hB2 hC2 hB3f hC3f hcb
    by_cases h33 : (∀ x ∈ B, x = 3 ∨ x = 1) ∧ (∀ y ∈ C, y ≤ 3)
    · exact h3 d h hh2 hd11 hdeg a B C ha hB hC ha3 hB3 hC3 hBC hra2 h2a h3a hB2 hC2 hB3f hC3f h33.1 h33.2
    · by_cases hcc : ∃ v, 3 ≤ v ∧ ∀ y ∈ C, y = v ∨ y = 1
      · rcases hcb with ⟨w, hw3, hbw⟩
        rcases hcc with ⟨v, hv3, hcv⟩
        have hwv7 : 7 ≤ w + v := by
          by_contra hlt
          apply h33
          have hw3e : w = 3 := by omega
          have hv3e : v = 3 := by omega
          subst hw3e; subst hv3e
          refine ⟨hbw, fun y hy => ?_⟩
          rcases hcv y hy with rfl | rfl <;> omega
        exact h2 d h hh2 hd11 hdeg a B C ha hB hC ha3 hB3 hC3 hBC hra2 h2a h3a hB2 hC2 hB3f hC3f
          ⟨w, v, hw3, hv3, hwv7, hbw, hcv⟩
      · rcases hcb with ⟨w, hw3, hbw⟩
        have hw4_or : 4 ≤ w ∨ ∃ y ∈ C, 4 ≤ y := by
          by_cases hw4 : 4 ≤ w
          · exact Or.inl hw4
          · right
            have hw3e : w = 3 := by omega
            subst hw3e
            by_contra hno
            apply h33
            refine ⟨hbw, fun y hy => ?_⟩
            by_contra hy4
            exact hno ⟨y, hy, by omega⟩
        exact h4 d h hh2 hd11 hdeg a B C ha hB hC ha3 hB3 hC3 hBC hra2 h2a h3a hB2 hC2 hB3f hC3f
          ⟨w, hw3, hbw, hw4_or⟩ hcc
  rcases hcase with hcb | hcc | hsp
  · exact solve_const1 b c hb hc hb3 hc3 hrh hrb2 hrc2 hr3b hr3c hcb
  · exact swap_bc (solve_const1 c b hc hb hc3 hb3 (by omega) hrc2 hrb2 hr3c hr3b hcc)
  · by_cases hcb : ∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1
    · exact solve_const1 b c hb hc hb3 hc3 hrh hrb2 hrc2 hr3b hr3c hcb
    · by_cases hcc : ∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1
      · exact swap_bc (solve_const1 c b hc hb hc3 hb3 (by omega) hrc2 hrb2 hr3c hr3b hcc)
      · exact h1 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c hcb hcc hsp

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1
