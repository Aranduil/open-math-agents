import FormalConjectures.ErdosProblems.«626»

section
open SimpleGraph Filter Finset Real

private lemma key {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k D : ℕ) (hD : 0 < D)
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) < G.egirth) (T : Finset V) :
    ∃ c : V → ℕ, (∀ x, c x ≤ D + k + #T / D ^ k) ∧ ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  by_cases hsp : ∃ v ∈ T, #{x ∈ T | G.Adj v x} ≤ D + k
  · obtain ⟨v, hv, hdv⟩ := hsp
    obtain ⟨c, hc1, hc2⟩ := ih _ (erase_ssubset hv)
    obtain ⟨col, h1, h2⟩ := exists_mem_notMem_of_card_lt_card (((card_image_le (f := c)).trans hdv).trans_lt (by simp : D + k < #(range (D + k + 1))))
    have : #(T.erase v) / D ^ k ≤ #T / D ^ k := Nat.div_le_div_right card_erase_le
    refine ⟨fun x => if x = v then col else c x, fun x => ?_, fun x hx y hy h => ?_⟩ <;> dsimp only <;> split_ifs <;> grind [Adj.symm, Adj.ne]
  · simp only [not_exists, not_and, not_le] at hsp
    rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨I, hIT, hIc, hI⟩ : ∃ I ⊆ T, D ^ k ≤ #I ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
      have hu x (P Q : G.Walk x v) (hP : P.IsPath) (hQ : Q.IsPath) (hl : P.length + Q.length ≤ 2 * k + 1) : P = Q := by
        by_contra hne; obtain ⟨w, -, -, c, hc, hcl⟩ := hP.exists_isCycle_length_le_add_of_ne hQ hne
        have : 2 * k + 1 < c.length := by exact_mod_cast hg.trans_le (egirth_le_length hc)
        omega
      let S j := {x ∈ T | ∃ p : G.Walk x v, p.IsPath ∧ p.length = j}
      have size j (hj : j ≤ k) : D ^ j ≤ #(S j) := by
        induction j with
        | zero => exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, .nil, .nil, rfl⟩⟩
        | succ j ih =>
          let E x := {y ∈ T | G.Adj x y ∧ ∃ p : G.Walk x v, p.IsPath ∧ p.length = j ∧ y ∉ p.support}
          calc D ^ (j + 1) ≤ #(S j) • D := by rw [pow_succ, smul_eq_mul]; exact Nat.mul_le_mul_right D (ih (by omega))
            _ ≤ ∑ x ∈ S j, #(E x) := card_nsmul_le_sum _ _ _ fun x hx => by
              obtain ⟨hxT, p, hp, hl⟩ := mem_filter.1 hx
              have h1 := hsp x hxT; have h2 := le_card_sdiff p.support.toFinset {y ∈ T | G.Adj x y}
              have h3 : #p.support.toFinset ≤ j + 1 := (List.toFinset_card_le _).trans (by simp [hl])
              have h4 : #({y ∈ T | G.Adj x y} \ p.support.toFinset) ≤ #(E x) := card_le_card fun y hy => by
                obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy; obtain ⟨hyT, hxy⟩ := mem_filter.1 hy1
                exact mem_filter.2 ⟨hyT, hxy, p, hp, hl, by simpa using hy2⟩
              omega
            _ = #((S j).biUnion E) := (card_biUnion fun a _ b _ hab => disjoint_left.2 fun y ha hb => hab (by
              simp only [E, mem_filter] at ha hb
              obtain ⟨-, hay, pa, hpa, hla, hya⟩ := ha; obtain ⟨-, hby, pb, hpb, hlb, hyb⟩ := hb
              exact (Walk.cons.inj (hu _ (.cons hay.symm pa) (.cons hby.symm pb) (hpa.cons hya) (hpb.cons hyb) (by simp only [Walk.length_cons, hla, hlb]; omega))).1)).symm
            _ ≤ _ := card_le_card fun y hy => by
              simp only [mem_biUnion, E, mem_filter] at hy; obtain ⟨x, -, hyT, hxy, p, hp, hl, hyp⟩ := hy
              exact mem_filter.2 ⟨hyT, .cons hxy.symm p, hp.cons hyp, by simp [hl]⟩
      refine ⟨S k, filter_subset _ _, size k le_rfl, fun x hx y hy h => ?_⟩
      obtain ⟨-, px, hpx, hlx⟩ := mem_filter.1 hx; obtain ⟨-, py, hpy, hly⟩ := mem_filter.1 hy
      by_cases hxy : x ∈ py.support
      · have h1 := Walk.length_dropUntil_lt_length hxy h.ne
        have := congrArg Walk.length (hu _ _ _ (hpy.dropUntil hxy) hpx (by omega)); omega
      · have := congrArg Walk.length (hu _ _ _ (hpy.cons hxy (h := h)) hpx (by simp only [Walk.length_cons]; omega))
        simp only [Walk.length_cons] at this; omega
    obtain ⟨c, hc1, hc2⟩ := ih _ (sdiff_ssubset hIT (card_pos.1 ((pow_pos hD k).trans_le hIc)))
    have h3 := card_sdiff_add_card_eq_card hIT
    have h4 : #(T \ I) / D ^ k + 1 ≤ #T / D ^ k := by rw [← Nat.add_div_right _ (pow_pos hD k)]; exact Nat.div_le_div_right (by omega)
    refine ⟨fun x => if x ∈ I then D + k + #T / D ^ k else c x, fun x => ?_, fun x hx y hy h => ?_⟩ <;> dsimp only <;> split_ifs <;> grind

theorem OMA.solution : type_of% @Erdos626.erdos_626.variants.h_upper_odd := fun m ⟨k, hk⟩ ε hε => by
  subst hk
  filter_upwards [((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (k + 5 : ℝ), eventually_ge_atTop 1] with n hn hn1
  dsimp at hn
  rw [show (2 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ by push_cast; field_simp; ring, rpow_add (by positivity)]
  set a := (n : ℝ) ^ ((k + 1 : ℕ) : ℝ)⁻¹
  have ha : 1 ≤ a := one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hD : n ≤ ⌈a⌉₊ ^ (k + 1) := by
    have := pow_le_pow_left₀ (by linarith) (Nat.le_ceil a) (k + 1)
    rw [rpow_inv_natCast_pow n.cast_nonneg (by omega)] at this; exact_mod_cast this
  have hh : Erdos626.h (2 * k + 1) n ≤ 2 * ⌈a⌉₊ + k + 1 := csSup_le' <| by
    rintro c ⟨G, hG, hc⟩
    obtain ⟨col, h1, h2⟩ := key G k ⌈a⌉₊ (Nat.ceil_pos.2 (by linarith)) hG univ
    have : n / ⌈a⌉₊ ^ k ≤ ⌈a⌉₊ := Nat.div_le_of_le_mul (by rw [← pow_succ]; exact hD)
    have := ((colorable_iff_exists_bdd_nat_coloring (2 * ⌈a⌉₊ + k + 1)).2
      ⟨Coloring.mk col fun h => h2 _ (by simp) _ (by simp) h, fun x => (h1 x).trans_lt (by simp; omega)⟩).chromaticNumber_le
    exact_mod_cast hc ▸ this
  have : (Erdos626.h (2 * k + 1) n : ℝ) ≤ 2 * ⌈a⌉₊ + k + 1 := by exact_mod_cast hh
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ a)
  nlinarith [mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ a), (k.cast_nonneg : (0 : ℝ) ≤ k)]

end
