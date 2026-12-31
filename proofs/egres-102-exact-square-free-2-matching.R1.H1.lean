import OMAReductions.R_egres_102_exact_square_free_2_matching_R1

open OMA.S_egres_102_exact_square_free_2_matching

theorem OMA.solution : OMA.R_egres_102_exact_square_free_2_matching_R1.H1 := by
  dsimp only [OMA.R_egres_102_exact_square_free_2_matching_R1.H1]
  intro n F hsimple hdeg hsq
  let N : Fin n → Finset (Fin n) := fun v => Finset.univ.filter fun j => F v j = true
  let S1 : Finset (Fin n) := Finset.univ.filter fun v => deg n F v = 1
  let S2 : Finset (Fin n) := Finset.univ.filter fun v => deg n F v = 2
  have hN_inj : Set.InjOn N (S2 : Set (Fin n)) := by
    intro u hu v hv hNuv
    by_contra huv
    have hcu : (N u).card = 2 := (Finset.mem_filter.mp hu).2
    obtain ⟨x, y, hxy, hNu⟩ := Finset.card_eq_two.mp hcu
    have hNv : N v = {x, y} := hNuv.symm.trans hNu
    have hxNu : x ∈ N u := by rw [hNu]; simp
    have hyNu : y ∈ N u := by rw [hNu]; simp
    have hxNv : x ∈ N v := by rw [hNv]; simp
    have hyNv : y ∈ N v := by rw [hNv]; simp
    have hux : F u x = true := (Finset.mem_filter.mp hxNu).2
    have huy : F u y = true := (Finset.mem_filter.mp hyNu).2
    have hvx : F v x = true := (Finset.mem_filter.mp hxNv).2
    have hvy : F v y = true := (Finset.mem_filter.mp hyNv).2
    have hux_ne : u ≠ x := fun h => by subst h; rw [hsimple.2] at hux; exact Bool.false_ne_true hux
    have huy_ne : u ≠ y := fun h => by subst h; rw [hsimple.2] at huy; exact Bool.false_ne_true huy
    have hvx_ne : v ≠ x := fun h => by subst h; rw [hsimple.2] at hvx; exact Bool.false_ne_true hvx
    have hvy_ne : v ≠ y := fun h => by subst h; rw [hsimple.2] at hvy; exact Bool.false_ne_true hvy
    exact hsq ⟨u, x, v, y, hux_ne, huv, huy_ne, hvx_ne.symm, hxy, hvy_ne,
      hux, (hsimple.1 x v).trans hvx, hvy, (hsimple.1 y u).trans huy⟩
  have hcard_img : (S2.image N).card = S2.card := Finset.card_image_of_injOn hN_inj
  have hsum_deg : ∑ v : Fin n, deg n F v = S1.card + 2 * S2.card := by
    simp only [S1, S2, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : deg n F v ≤ 2 := hdeg v
    split_ifs <;> omega
  have hhandshake : ∑ v : Fin n, deg n F v = 2 * edgeCount n F := by
    let E_all : Finset (Fin n × Fin n) := Finset.univ.filter fun p => F p.1 p.2 = true
    let E_lt : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2 ∧ F p.1 p.2 = true
    let E_gt : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1 ∧ F p.1 p.2 = true
    have hall_sum : E_all.card = ∑ v : Fin n, deg n F v := by
      simp only [E_all, deg, Finset.card_filter]
      exact Fintype.sum_prod_type (fun p : Fin n × Fin n => if F p.1 p.2 = true then 1 else 0)
    have hdisj : Disjoint E_lt E_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2.1
    have hunion : E_all = E_lt ∪ E_gt := by
      ext ⟨u, v⟩
      simp only [E_all, E_lt, E_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huv
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · exact Or.inl ⟨hlt, huv⟩
        · rw [hsimple.2] at huv
          exact absurd huv Bool.false_ne_true
        · exact Or.inr ⟨hgt, huv⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hgt_eq : E_gt.card = E_lt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hF⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hsimple.1 p.2 p.1).trans hF⟩
      · intro p _ q _ hpq
        rcases Prod.mk.inj hpq with ⟨h1, h2⟩
        exact Prod.ext h2 h1
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hlt, hF⟩
        exact ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hsimple.1 q.2 q.1).trans hF⟩, rfl⟩
    have hE : E_all.card = 2 * E_lt.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hgt_eq, two_mul]
    exact hall_sum.symm.trans hE
  change S1.card + 2 * (S2.image N).card = 2 * edgeCount n F
  rw [hcard_img, ← hsum_deg, hhandshake]
