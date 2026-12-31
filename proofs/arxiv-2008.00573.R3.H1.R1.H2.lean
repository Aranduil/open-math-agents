import OMAReductions.R_arxiv_2008_00573_R3_H1_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2008_00573_R3_H1_R1_H2

open Finset OMA.S_arxiv_2008_00573

/-- A connected multigraph with given degrees: peel off one edge at a time,
from a vertex of minimal degree to one of maximal degree. -/
theorem realize {m : ℕ} : ∀ (e : ℕ) (t : Fin m → ℕ), ∑ j, t j = 2 * e →
    (univ.filter fun j => t j ≠ 0).card ≤ e + 1 →
    ∃ g : Fin e → Bool → Fin m, (∀ j, ∑ i, ∑ b, (if g i b = j then 1 else 0) = t j) ∧
      ∀ z : Fin m → Bool, (∀ i, z (g i false) = z (g i true)) →
        ∀ j k, t j ≠ 0 → t k ≠ 0 → z j = z k := by
  intro e
  induction e with
  | zero =>
    intro t h _
    simp at h
    exact ⟨Fin.elim0, by simp [h], fun _ _ j _ hj => (hj (h j)).elim⟩
  | succ e ih =>
    intro t h hc
    have hsum := (sum_filter_ne_zero _).trans h
    have hne := nonempty_of_sum_ne_zero (hsum.trans_ne (by omega : 2 * (e + 1) ≠ 0))
    obtain ⟨y, hy, hmax⟩ := exists_max_image _ t hne
    obtain ⟨x, hx, hmin⟩ := exists_min_image _ (fun j => 2 * t j + if j = y then 1 else 0) hne
    have hx0 := (mem_filter.1 hx).2
    have hy0 := (mem_filter.1 hy).2
    have loop : x = y → ∀ j, t j ≠ 0 → j = y := by
      intro hxy j hj
      have h1 := hmin j (mem_filter.2 ⟨mem_univ _, hj⟩)
      have h2 := hmax j (mem_filter.2 ⟨mem_univ _, hj⟩)
      by_contra hne
      simp [hxy, hne] at h1
      omega
    have hw : ∀ j, (if x = j then 1 else 0) + (if y = j then 1 else 0) ≤ t j := by
      intro j
      split_ifs with h1 h2 h2
      · have : (univ.filter fun j => t j ≠ 0) = {y} := eq_singleton_iff_unique_mem.2
          ⟨hy, fun j hj => loop (h1.trans h2.symm) j (mem_filter.1 hj).2⟩
        rw [this, sum_singleton, h2] at hsum
        omega
      all_goals subst_vars; omega
    let t' := fun j => t j - ((if x = j then 1 else 0) + (if y = j then 1 else 0))
    have hsub : (univ.filter fun j => t' j ≠ 0) ⊆ univ.filter fun j => t j ≠ 0 :=
      monotone_filter_right _ fun j _ hj h0 => hj (by simp [t', h0])
    obtain ⟨g, hdeg, hcon⟩ := ih t'
      (by
        rw [sum_tsub_distrib _ fun j _ => hw j, sum_add_distrib, h]
        simp [mul_add])
      (by
        by_cases h1 : t x = 1
        · have : (univ.filter fun j => t' j ≠ 0) ⊆ (univ.filter fun j => t j ≠ 0).erase x :=
            fun j hj => mem_erase.2 ⟨by rintro rfl; simp [t', h1] at hj, hsub hj⟩
          have := card_le_card this
          rw [card_erase_of_mem hx] at this
          omega
        · have := card_nsmul_le_sum (univ.filter fun j => t j ≠ 0) t 2 fun j hj => by
            have := hmin j hj
            split_ifs at this <;> omega
          rw [hsum, smul_eq_mul] at this
          have := card_le_card hsub
          omega)
    refine ⟨Fin.cons (fun b => bif b then y else x) g, fun j => ?_, fun z hz => ?_⟩
    · have := hw j
      simp only [Fin.sum_univ_succ (n := e), Fin.cons_zero, Fin.cons_succ, hdeg]
      simp only [Fintype.sum_bool, cond, t']
      omega
    have hxy : z x = z y := hz 0
    have key : ∀ j, t j ≠ 0 → z j = z y := by
      intro j hj
      by_cases hjy : j = y
      · rw [hjy]
      by_cases hjx : j = x
      · rw [hjx, hxy]
      have hxy' : x ≠ y := fun h => hjy (loop h j hj)
      have hy2 : t y ≠ 1 := by
        intro h1
        have := sum_le_card_nsmul _ t 1 fun k hk => (hmax k hk).trans h1.le
        rw [hsum, smul_eq_mul] at this
        have := two_lt_card.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, x, hx, y, hy, hjx, hjy, hxy'⟩
        omega
      refine hcon z (fun i => by simpa using hz i.succ) j y ?_ ?_
      · simpa [t', Ne.symm hjx, Ne.symm hjy]
      · simp [t', hxy']
        omega
    exact fun j k hj hk => (key j hj).trans (key k hk).symm

theorem solve_one : OMA.R_arxiv_2008_00573_R3_H1_R1.H2 := by
  intro e m _ d t _ ht hds hts hlt _
  obtain ⟨g, hdeg, hcon⟩ := realize e t hts (by
    have := card_le_univ (univ.filter fun j => t j ≠ 0)
    rw [Fintype.card_fin] at this
    omega)
  let E : Fin e × Bool × Bool ≃ Flag e := Fintype.equivOfCardEq (by simp; ring)
  let p := E ∘ Prod.map id (Prod.map id not) ∘ E.symm
  let q := E ∘ Prod.map id (Prod.map not id) ∘ E.symm
  let f : Flag e → Fin m := fun a => g (E.symm a).1 (E.symm a).2.2
  have hf : ∀ j, (univ.filter fun a => f a = j).card = 2 * t j := by
    intro j
    rw [card_equiv E.symm (t := univ.filter fun x => g x.1 x.2.2 = j) (by simp [f]), card_filter,
      ← hdeg, mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
  refine ⟨p, q, fun _ => 0, f, ?_, ?_, ?_, ?_, ?_, hf, ?_, ?_, fun u hv _ x y => hv x y rfl⟩
  iterate 4
    intro a
    obtain ⟨⟨i, b, c⟩, rfl⟩ := E.surjective a
    simp [p, q, f]
  · intro i
    simp at hds
    simp [Subsingleton.elim i 0, hds]
    ring
  · rintro ⟨i, j⟩
    simp [Subsingleton.elim i 0, hf]
  · intro u hc
    refine ⟨fun hp x y _ => ?_, fun _ x y h => hc x y (by rw [h])⟩
    have hcf : u.FactorsThrough f := fun a b h => hc a b (by rw [h])
    obtain ⟨z, hz⟩ : ∃ z : Fin m → Bool, ∀ a, z (f a) = u a :=
      ⟨_, hcf.extend_apply fun _ => true⟩
    rw [← hz, ← hz]
    refine hcon z (fun i => ?_) _ _ (ht _).ne' (ht _).ne'
    have h := hp (E (i, false, false))
    rw [← hz, ← hz] at h
    simpa [f, p] using h.symm

end OMA.P_arxiv_2008_00573_R3_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H1_R1.H2 :=
  OMA.P_arxiv_2008_00573_R3_H1_R1_H2.solve_one
