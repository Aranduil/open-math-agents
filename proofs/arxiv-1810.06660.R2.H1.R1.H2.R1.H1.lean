import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1.H1 := by
  intro n k G _ hreg _ _ _ _ Γ _ f S hev hs
  have hS : ∀ s ∈ S, s⁻¹ ∈ S := fun s h => by
    simpa [hs, h] using G.adj_comm (f.symm 1) (f.symm s)
  choose m hm using fun s x : Γ => Subgroup.mem_zpowers_iff.mp
    (QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : Γ ⧸ Subgroup.zpowers s)))
  have hpar : ∀ s : Γ, Even (orderOf s) → ∀ x, (m s (x * s) : ZMod 2) = m s x + 1 := fun s he x => by
    have h1 : s ^ m s (x * s) = s ^ (m s x + 1) := by
      rw [hm, zpow_add_one, hm, QuotientGroup.mk_mul_of_mem x (Subgroup.mem_zpowers s), mul_assoc]
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
      ((zpow_eq_zpow_iff_modEq.mp h1).of_dvd (by exact_mod_cast he.two_dvd))
  let r : Γ → Γ := fun s => s(s, s⁻¹).out.1
  let F : Γ → Γ → Γ := fun x s => if (m (r s) x : ZMod 2) = 0 then s else s⁻¹
  have hr : ∀ s, r s⁻¹ = r s := fun s => by simp only [r, inv_inv, Sym2.eq_swap]
  have inj : ∀ x, Function.Injective (F x) := fun x => Function.Involutive.injective fun s => by
    by_cases h : (m (r s) x : ZMod 2) = 0 <;> simp [F, h, hr]
  have hF : ∀ s ∈ S, ∀ x, F (x * s) s⁻¹ = F x s := fun s h x => by
    have key : (m (r s) (x * s) : ZMod 2) = m (r s) x + 1 := by
      rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(s, s⁻¹)) with e | e <;> rw [show r s = _ from e]
      · exact hpar s (hev s h) x
      · have := hpar s⁻¹ (by simpa using hev s h) (x * s)
        rw [mul_inv_cancel_right] at this
        rw [this, CharTwo.add_cancel_right]
    simp only [F, hr, key, inv_inv]
    generalize (m (r s) x : ZMod 2) = a
    fin_cases a <;> rfl
  let col : G.EdgeLabeling S := .mk
    (fun u v h => ⟨F (f u) ((f u)⁻¹ * f v), by
      dsimp only [F]; split_ifs <;> simp only [hS, (hs u v).mp h]⟩)
    fun u v h => Subtype.ext (by simpa using hF _ ((hs u v).mp h) (f u))
  refine (SimpleGraph.Coloring.mk col fun {a b} hab heq => ?_).colorable.mono ?_
  · obtain ⟨hne, v, h1, h2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hab
    obtain ⟨_, _⟩ := a
    obtain ⟨_, _⟩ := b
    obtain ⟨u1, rfl⟩ := Sym2.mem_iff_exists.mp h1
    obtain ⟨u2, rfl⟩ := Sym2.mem_iff_exists.mp h2
    exact hne (by simp [f.injective (mul_left_cancel (inj _ (congrArg Subtype.val heq)))])
  · rw [Fintype.card_coe, ← hreg (f.symm 1), ← G.card_neighborFinset_eq_degree]
    exact (Finset.card_equiv f fun v => by simp [hs]).ge
