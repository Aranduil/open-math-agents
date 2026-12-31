import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Local proof of H1 for the cap-12 split of Erdos64.erdos_64.R3.H2.R3.H2.R1.H2.R1.H2:
Any finite simple graph on 11 or 12 vertices with one vertex r of degree 2, all other
vertices of degree at least 3, and two vertices u, v at distance at least 4 must contain
a 4-cycle or an 8-cycle.
-/

open SimpleGraph Finset

private lemma no_c4_of_no_pow2_cycle {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hba : b ≠ a := hab.ne.symm
  have had : a ≠ d := hda.ne.symm
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp [w, hab.ne, hbc.ne, hcd.ne, hda.ne, hba, had, hac, hac.symm, hbd]
    · simp [w]
    · simp [w, hbc.ne, hcd.ne, hda.ne, hba, hac.symm, hbd]
  exact hno ⟨2, a, w, le_rfl, hw_cyc, rfl⟩

private lemma no_c8_of_no_pow2_cycle {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b c d e f g h : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h) (hha : G.Adj h a)
    (hnodup : ([a, b, c, d, e, f, g, h] : List V).Nodup) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hgh (.cons hha .nil)))))))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnodup
    rcases hnodup with ⟨⟨h12, h13, h14, h15, h16, h17, h18⟩, ⟨h23, h24, h25, h26, h27, h28⟩,
      ⟨h34, h35, h36, h37, h38⟩, ⟨h45, h46, h47, h48⟩, ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> tauto
    · simp [w]
    · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      tauto
  exact hno ⟨3, a, w, by omega, hw_cyc, rfl⟩

set_option maxHeartbeats 800000 in
private lemma core_11 {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {r u v : V}
    (hcard : Fintype.card V = 11)
    (hdegr : G.degree r = 2)
    (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hdist : ∀ p : G.Walk u v, 4 ≤ p.length)
    (hr : r ∉ insert u (G.neighborFinset u))
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    False := by
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun _ _ _ _ hab hbc hcd hda hac hbd => no_c4_of_no_pow2_cycle hno hab hbc hcd hda hac hbd
  let Nu : Finset V := G.neighborFinset u
  let Nv : Finset V := G.neighborFinset v
  let closedU : Finset V := insert u Nu
  let closedV : Finset V := insert v Nv
  let M : Finset V := univ \ (closedU ∪ closedV)
  have huv : u ≠ v := by
    intro h; subst h
    have := hdist .nil; simp at this
  have hdisjUV : Disjoint closedU closedV := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    simp only [closedU, closedV, Nu, Nv, mem_insert, mem_neighborFinset] at hxU hxV
    rcases hxU with rfl | hux <;> rcases hxV with hxv | hvx
    · exact huv hxv
    · have := hdist (.cons hvx.symm .nil); simp at this
    · subst hxv; have := hdist (.cons hux .nil); simp at this
    · have := hdist (.cons hux (.cons hvx.symm .nil)); simp at this
  have hno_edge_Nu_closedV : ∀ x ∈ Nu, ∀ y ∈ closedV, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [Nu, closedV, Nv, mem_insert, mem_neighborFinset] at hx hy
    rcases hy with rfl | hvy
    · have := hdist (.cons hx (.cons hxy .nil)); simp at this
    · have := hdist (.cons hx (.cons hxy (.cons hvy.symm .nil))); simp at this
  have hu_ne_r : u ≠ r := fun h => hr (h ▸ mem_insert_self u Nu)
  have hNu_card_ge : 3 ≤ Nu.card := by simpa [Nu] using hdeg u hu_ne_r
  have hu_not_Nu : u ∉ Nu := by simp [Nu]
  have hv_not_Nv : v ∉ Nv := by simp [Nv]
  have hclosedU_card_ge : 4 ≤ closedU.card := by
    rw [card_insert_of_notMem hu_not_Nu]; omega
  have hclosedV_card_ge : 3 ≤ closedV.card := by
    rw [card_insert_of_notMem hv_not_Nv]
    have hdv : 2 ≤ G.degree v := by
      by_cases hvr : v = r
      · subst hvr; omega
      · have := hdeg v hvr; omega
    simpa [Nv] using Nat.add_le_add_right hdv 1
  have hNu_deg_le : ∀ x ∈ Nu, (G.neighborFinset x ∩ Nu).card ≤ 1 := by
    intro x hx
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    simp only [Nu, mem_inter, mem_neighborFinset] at hx hy₁ hy₂
    exact hno4 u y₁ x y₂ hy₁.2 hy₁.1.symm hy₂.1 hy₂.2.symm hx.ne hne
  have hA_even : Even (∑ x ∈ Nu, (G.neighborFinset x ∩ Nu).card) := by
    let H : SimpleGraph Nu := G.induce (Nu : Set V)
    have hsum : ∑ x ∈ Nu, (G.neighborFinset x ∩ Nu).card = ∑ x : Nu, H.degree x := by
      rw [← Finset.sum_attach Nu]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [SimpleGraph.degree]
      refine Finset.card_bij (fun y hy => ⟨y, (mem_inter.mp hy).2⟩) ?_ ?_ ?_
      · intro y hy
        simp only [mem_inter, mem_neighborFinset] at hy
        simp [H, hy.1]
      · intro y₁ _ y₂ _ h
        exact congrArg Subtype.val h
      · intro y hy
        simp only [mem_neighborFinset, H, induce_adj] at hy
        exact ⟨y.1, by simp [mem_inter, mem_neighborFinset, hy, y.2], rfl⟩
    rw [hsum, H.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hdeg_split : ∀ x ∈ Nu, 3 ≤ 1 + (G.neighborFinset x ∩ Nu).card + (G.neighborFinset x ∩ M).card := by
    intro x hx
    have hxr : x ≠ r := fun h => hr (h ▸ mem_insert_of_mem hx)
    have hdx : 3 ≤ (G.neighborFinset x).card := by simpa using hdeg x hxr
    have hsub : G.neighborFinset x ⊆ insert u ((G.neighborFinset x ∩ Nu) ∪ (G.neighborFinset x ∩ M)) := by
      intro y hy
      rw [mem_insert, mem_union, mem_inter, mem_inter]
      by_cases hyu : y = u
      · exact Or.inl hyu
      · right
        by_cases hyNu : y ∈ Nu
        · exact Or.inl ⟨hy, hyNu⟩
        · right
          refine ⟨hy, ?_⟩
          simp only [M, mem_sdiff, mem_univ, true_and, mem_union, not_or]
          refine ⟨?_, ?_⟩
          · simp [closedU, hyu, hyNu]
          · intro hyV
            exact hno_edge_Nu_closedV x hx y hyV ((mem_neighborFinset G x y).mp hy)
    have hle1 := card_le_card hsub
    have hle2 := card_insert_le u ((G.neighborFinset x ∩ Nu) ∪ (G.neighborFinset x ∩ M))
    have hle3 := card_union_le (G.neighborFinset x ∩ Nu) (G.neighborFinset x ∩ M)
    omega
  let A : ℕ := ∑ x ∈ Nu, (G.neighborFinset x ∩ Nu).card
  let E : ℕ := ∑ x ∈ Nu, (G.neighborFinset x ∩ M).card
  have hA_le : A ≤ Nu.card := by
    calc A = ∑ x ∈ Nu, (G.neighborFinset x ∩ Nu).card := rfl
      _ ≤ ∑ _x ∈ Nu, 1 := Finset.sum_le_sum hNu_deg_le
      _ = Nu.card := by simp
  have hsum_ineq : 3 * Nu.card ≤ Nu.card + A + E := by
    have h1 := Finset.sum_le_sum hdeg_split
    simp only [sum_const, smul_eq_mul, sum_add_distrib, mul_one] at h1
    change Nu.card * 3 ≤ Nu.card + A + E at h1
    omega
  have hE_ge4 : 4 ≤ E := by
    rcases hA_even with ⟨t, ht⟩
    change A = t + t at ht
    omega
  have hE_eq : E = ∑ m ∈ M, (G.neighborFinset m ∩ Nu).card := by
    have hL : E = ∑ x ∈ Nu, ∑ m ∈ M, if G.Adj x m then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]; congr 1; ext m; simp [mem_inter, mem_neighborFinset, and_comm]
    have hR : ∑ m ∈ M, (G.neighborFinset m ∩ Nu).card = ∑ m ∈ M, ∑ x ∈ Nu, if G.Adj x m then 1 else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.card_filter]; congr 1; ext x; simp [mem_inter, mem_neighborFinset, and_comm, adj_comm]
    rw [hL, Finset.sum_comm, ← hR]
  have hM_deg_le : ∀ m ∈ M, (G.neighborFinset m ∩ Nu).card ≤ 1 := by
    intro m hm
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    by_contra hne
    have hum : u ≠ m := by intro h; subst h; simp [M, closedU] at hm
    simp only [Nu, mem_inter, mem_neighborFinset] at hx₁ hx₂
    exact hno4 u x₁ m x₂ hx₁.2 hx₁.1.symm hx₂.1 hx₂.2.symm hum hne
  have hEM : E ≤ M.card := by
    rw [hE_eq]
    calc ∑ m ∈ M, (G.neighborFinset m ∩ Nu).card
        ≤ ∑ _m ∈ M, 1 := Finset.sum_le_sum hM_deg_le
      _ = M.card := by simp
  have hdisj_M : Disjoint (closedU ∪ closedV) M := disjoint_sdiff_self_right
  have htotal : closedU.card + closedV.card + M.card ≤ 11 := by
    rw [← card_union_of_disjoint hdisjUV, ← card_union_of_disjoint hdisj_M, ← hcard]
    exact card_le_univ _
  -- Equality forces exact sizes: Nu.card = 3, Nv.card = 2, M.card = 4, E = 4, A = 2, v = r
  have hNu_eq3 : Nu.card = 3 := by
    have h1 : closedU.card = Nu.card + 1 := card_insert_of_notMem hu_not_Nu; omega
  have hNv_eq2 : Nv.card = 2 := by
    have h2 : closedV.card = Nv.card + 1 := card_insert_of_notMem hv_not_Nv; omega
  have hM_eq4 : M.card = 4 := by omega
  have hE_eq4 : E = 4 := by omega
  have hA_eq2 : A = 2 := by
    rcases hA_even with ⟨t, ht⟩
    change A = t + t at ht
    omega
  have hv_eq_r : v = r := by
    by_contra hne
    have := hdeg v hne
    have : G.degree v = Nv.card := rfl
    omega
  -- Extract Nu = {x1, x2, x3} with x1 ~ x2 and x3 having 0 neighbors in Nu
  have hex_x1 : ∃ x₁ ∈ Nu, 0 < (G.neighborFinset x₁ ∩ Nu).card := by
    by_contra h
    push Not at h
    have h0 : A = 0 := Finset.sum_eq_zero fun x hx => Nat.le_zero.mp (h x hx)
    omega
  rcases hex_x1 with ⟨x₁, hx₁Nu, hx₁pos⟩
  rcases Finset.card_pos.mp hx₁pos with ⟨x₂, hx₂mem⟩
  have hx₁₂ : G.Adj x₁ x₂ := (mem_neighborFinset G x₁ x₂).mp (mem_inter.mp hx₂mem).1
  have hx₂Nu : x₂ ∈ Nu := (mem_inter.mp hx₂mem).2
  have hx₁_ne_x₂ : x₁ ≠ x₂ := hx₁₂.ne
  have hrem_card : ((Nu.erase x₁).erase x₂).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hx₁_ne_x₂.symm, hx₂Nu⟩), card_erase_of_mem hx₁Nu]; omega
  rcases Finset.card_eq_one.mp hrem_card with ⟨x₃, hx₃eq⟩
  have hx₃mem : x₃ ∈ (Nu.erase x₁).erase x₂ := hx₃eq ▸ mem_singleton_self x₃
  have hx₃Nu : x₃ ∈ Nu := (mem_erase.mp (mem_erase.mp hx₃mem).2).2
  have hx₃_ne_x₂ : x₃ ≠ x₂ := (mem_erase.mp hx₃mem).1
  have hx₃_ne_x₁ : x₃ ≠ x₁ := (mem_erase.mp (mem_erase.mp hx₃mem).2).1
  have hNu_set : Nu = {x₁, x₂, x₃} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      by_cases h1 : x = x₁
      · simp [h1]
      · by_cases h2 : x = x₂
        · simp [h2]
        · have : x ∈ (Nu.erase x₁).erase x₂ := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩
          rw [hx₃eq, mem_singleton] at this
          simp [this]
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · omega
      · simp [hx₃_ne_x₂.symm]
      · simp [hx₁_ne_x₂, hx₃_ne_x₁.symm]
  have hx₁_int : (G.neighborFinset x₁ ∩ Nu).card = 1 := by
    have := hNu_deg_le x₁ hx₁Nu; omega
  have hx₂_int : (G.neighborFinset x₂ ∩ Nu).card = 1 := by
    have hpos : 0 < (G.neighborFinset x₂ ∩ Nu).card :=
      Finset.card_pos.mpr ⟨x₁, mem_inter.mpr ⟨(mem_neighborFinset G x₂ x₁).mpr hx₁₂.symm, hx₁Nu⟩⟩
    have := hNu_deg_le x₂ hx₂Nu; omega
  have hx₃_int : (G.neighborFinset x₃ ∩ Nu).card = 0 := by
    have hAsum : A = (G.neighborFinset x₁ ∩ Nu).card + (G.neighborFinset x₂ ∩ Nu).card + (G.neighborFinset x₃ ∩ Nu).card := by
      change ∑ x ∈ Nu, (G.neighborFinset x ∩ Nu).card = _
      rw [hNu_set, sum_insert, sum_insert, sum_singleton]
      · omega
      · simp [hx₃_ne_x₂.symm]
      · simp [hx₁_ne_x₂, hx₃_ne_x₁.symm]
    omega
  -- Extract M = {m1, m2, m3, m4} with x3 ~ m1, m2, x1 ~ m3, x2 ~ m4
  have hEsum : E = (G.neighborFinset x₁ ∩ M).card + (G.neighborFinset x₂ ∩ M).card + (G.neighborFinset x₃ ∩ M).card := by
    change ∑ x ∈ Nu, (G.neighborFinset x ∩ M).card = _
    rw [hNu_set, sum_insert, sum_insert, sum_singleton]
    · omega
    · simp [hx₃_ne_x₂.symm]
    · simp [hx₁_ne_x₂, hx₃_ne_x₁.symm]
  have hx₁M_ge : 1 ≤ (G.neighborFinset x₁ ∩ M).card := by have := hdeg_split x₁ hx₁Nu; omega
  have hx₂M_ge : 1 ≤ (G.neighborFinset x₂ ∩ M).card := by have := hdeg_split x₂ hx₂Nu; omega
  have hx₃M_ge : 2 ≤ (G.neighborFinset x₃ ∩ M).card := by have := hdeg_split x₃ hx₃Nu; omega
  have hx₁M_eq1 : (G.neighborFinset x₁ ∩ M).card = 1 := by omega
  have hx₂M_eq1 : (G.neighborFinset x₂ ∩ M).card = 1 := by omega
  have hx₃M_eq2 : (G.neighborFinset x₃ ∩ M).card = 2 := by omega
  rcases Finset.card_eq_one.mp hx₁M_eq1 with ⟨m₃, hm₃eq⟩
  rcases Finset.card_eq_one.mp hx₂M_eq1 with ⟨m₄, hm₄eq⟩
  rcases Finset.card_eq_two.mp hx₃M_eq2 with ⟨m₁, m₂, hm₁_ne_m₂, hm₁₂eq⟩
  have hm₃_mem : m₃ ∈ G.neighborFinset x₁ ∩ M := hm₃eq ▸ mem_singleton_self m₃
  have hm₄_mem : m₄ ∈ G.neighborFinset x₂ ∩ M := hm₄eq ▸ mem_singleton_self m₄
  have hm₁_mem : m₁ ∈ G.neighborFinset x₃ ∩ M := hm₁₂eq ▸ mem_insert_self m₁ {m₂}
  have hm₂_mem : m₂ ∈ G.neighborFinset x₃ ∩ M := hm₁₂eq ▸ mem_insert_of_mem (mem_singleton_self m₂)
  have hx₁m₃ : G.Adj x₁ m₃ := (mem_neighborFinset G x₁ m₃).mp (mem_inter.mp hm₃_mem).1
  have hx₂m₄ : G.Adj x₂ m₄ := (mem_neighborFinset G x₂ m₄).mp (mem_inter.mp hm₄_mem).1
  have hx₃m₁ : G.Adj x₃ m₁ := (mem_neighborFinset G x₃ m₁).mp (mem_inter.mp hm₁_mem).1
  have hx₃m₂ : G.Adj x₃ m₂ := (mem_neighborFinset G x₃ m₂).mp (mem_inter.mp hm₂_mem).1
  have hm₁M : m₁ ∈ M := (mem_inter.mp hm₁_mem).2
  have hm₂M : m₂ ∈ M := (mem_inter.mp hm₂_mem).2
  have hm₃M : m₃ ∈ M := (mem_inter.mp hm₃_mem).2
  have hm₄M : m₄ ∈ M := (mem_inter.mp hm₄_mem).2
  -- Pairwise distinctness of m1, m2, m3, m4
  have uniq_Nu : ∀ m ∈ M, ∀ a ∈ Nu, ∀ b ∈ Nu, G.Adj m a → G.Adj m b → a = b := by
    intro m hm a ha b hb hma hmb
    have hle := Finset.card_le_one.mp (hM_deg_le m hm)
    exact hle a (mem_inter.mpr ⟨(mem_neighborFinset G m a).mpr hma, ha⟩)
      b (mem_inter.mpr ⟨(mem_neighborFinset G m b).mpr hmb, hb⟩)
  have hm₁_ne_m₃ : m₁ ≠ m₃ := fun h => hx₃_ne_x₁ (uniq_Nu m₁ hm₁M x₃ hx₃Nu x₁ hx₁Nu hx₃m₁.symm (h ▸ hx₁m₃.symm))
  have hm₁_ne_m₄ : m₁ ≠ m₄ := fun h => hx₃_ne_x₂ (uniq_Nu m₁ hm₁M x₃ hx₃Nu x₂ hx₂Nu hx₃m₁.symm (h ▸ hx₂m₄.symm))
  have hm₂_ne_m₃ : m₂ ≠ m₃ := fun h => hx₃_ne_x₁ (uniq_Nu m₂ hm₂M x₃ hx₃Nu x₁ hx₁Nu hx₃m₂.symm (h ▸ hx₁m₃.symm))
  have hm₂_ne_m₄ : m₂ ≠ m₄ := fun h => hx₃_ne_x₂ (uniq_Nu m₂ hm₂M x₃ hx₃Nu x₂ hx₂Nu hx₃m₂.symm (h ▸ hx₂m₄.symm))
  have hm₃_ne_m₄ : m₃ ≠ m₄ := fun h => hx₁_ne_x₂ (uniq_Nu m₃ hm₃M x₁ hx₁Nu x₂ hx₂Nu hx₁m₃.symm (h ▸ hx₂m₄.symm))
  have hM_set : M = {m₁, m₂, m₃, m₄} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · omega
      · simp [hm₃_ne_m₄]
      · simp [hm₂_ne_m₃, hm₂_ne_m₄]
      · simp [hm₁_ne_m₂, hm₁_ne_m₃, hm₁_ne_m₄]
  -- Extract Nv = {y1, y2}
  rcases Finset.card_eq_two.mp hNv_eq2 with ⟨y₁, y₂, hy₁_ne_y₂, hNv_set⟩
  have hy₁Nv : y₁ ∈ Nv := hNv_set ▸ mem_insert_self y₁ {y₂}
  have hy₂Nv : y₂ ∈ Nv := hNv_set ▸ mem_insert_of_mem (mem_singleton_self y₂)
  have hvy₁ : G.Adj v y₁ := (mem_neighborFinset G v y₁).mp hy₁Nv
  have hvy₂ : G.Adj v y₂ := (mem_neighborFinset G v y₂).mp hy₂Nv
  have hux₁ : G.Adj u x₁ := (mem_neighborFinset G u x₁).mp hx₁Nu
  have hux₂ : G.Adj u x₂ := (mem_neighborFinset G u x₂).mp hx₂Nu
  have hux₃ : G.Adj u x₃ := (mem_neighborFinset G u x₃).mp hx₃Nu
  -- Disjointness helpers between the three blocks
  have ne_UM : ∀ a ∈ closedU, ∀ b ∈ M, a ≠ b := fun a ha b hb h =>
    Finset.disjoint_left.mp hdisj_M (mem_union_left closedV ha) (h ▸ hb)
  have ne_VM : ∀ a ∈ closedV, ∀ b ∈ M, a ≠ b := fun a ha b hb h =>
    Finset.disjoint_left.mp hdisj_M (mem_union_right closedU ha) (h ▸ hb)
  have ne_UV : ∀ a ∈ closedU, ∀ b ∈ closedV, a ≠ b := fun a ha b hb h =>
    Finset.disjoint_left.mp hdisjUV ha (h ▸ hb)
  have huU : u ∈ closedU := mem_insert_self u Nu
  have hx₁U : x₁ ∈ closedU := mem_insert_of_mem hx₁Nu
  have hx₂U : x₂ ∈ closedU := mem_insert_of_mem hx₂Nu
  have hx₃U : x₃ ∈ closedU := mem_insert_of_mem hx₃Nu
  have hvV : v ∈ closedV := mem_insert_self v Nv
  have hy₁V : y₁ ∈ closedV := mem_insert_of_mem hy₁Nv
  have hy₂V : y₂ ∈ closedV := mem_insert_of_mem hy₂Nv
  -- Every m in M has at most 1 neighbor in Nv
  have hM_Nv_le : ∀ m ∈ M, (G.neighborFinset m ∩ Nv).card ≤ 1 := by
    intro m hm
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    have hvm : v ≠ m := ne_VM v hvV m hm
    simp only [Nv, mem_inter, mem_neighborFinset] at ha hb
    exact hno4 v a m b ha.2 ha.1.symm hb.1 hb.2.symm hvm hne
  -- Forbidden edges inside M
  have hno_m₃m₄ : ¬ G.Adj m₃ m₄ := fun h =>
    hno4 x₁ x₂ m₄ m₃ hx₁₂ hx₂m₄ h.symm hx₁m₃.symm (ne_UM x₁ hx₁U m₄ hm₄M) (ne_UM x₂ hx₂U m₃ hm₃M)
  have hno_both_m₁m₂ : ∀ m ∈ M, ¬ (G.Adj m m₁ ∧ G.Adj m m₂) := fun m hm ⟨h1, h2⟩ =>
    hno4 x₃ m₁ m m₂ hx₃m₁ h1.symm h2 hx₃m₂.symm (ne_UM x₃ hx₃U m hm) hm₁_ne_m₂
  -- Helper: neighbors of any m ∈ M with unique Nu-neighbor x₀ lie in insert x₀ ((N(m) ∩ M) ∪ (N(m) ∩ Nv))
  have m_nbr_split : ∀ m ∈ M, ∀ x₀ ∈ Nu, G.Adj m x₀ →
      3 ≤ 1 + (G.neighborFinset m ∩ M).card + (G.neighborFinset m ∩ Nv).card := by
    intro m hm x₀ hx₀ hmx₀
    have hmr : m ≠ r := hv_eq_r ▸ (ne_VM v hvV m hm).symm
    have hdm : 3 ≤ (G.neighborFinset m).card := by simpa using hdeg m hmr
    have hsub : G.neighborFinset m ⊆ insert x₀ ((G.neighborFinset m ∩ M) ∪ (G.neighborFinset m ∩ Nv)) := by
      intro z hz
      rw [mem_insert, mem_union, mem_inter, mem_inter]
      have hmz : G.Adj m z := (mem_neighborFinset G m z).mp hz
      by_cases hzU : z ∈ closedU
      · rcases mem_insert.mp hzU with hzu | hzNu
        · subst z; exact False.elim (ne_UM m (mem_insert_of_mem ((mem_neighborFinset G u m).mpr hmz.symm)) m hm rfl)
        · exact Or.inl (uniq_Nu m hm z hzNu x₀ hx₀ hmz hmx₀)
      · by_cases hzV : z ∈ closedV
        · rcases mem_insert.mp hzV with hzv | hzNv
          · subst z; exact False.elim (ne_VM m (mem_insert_of_mem ((mem_neighborFinset G v m).mpr hmz.symm)) m hm rfl)
          · exact Or.inr (Or.inr ⟨hz, hzNv⟩)
        · exact Or.inr (Or.inl ⟨hz, mem_sdiff.mpr ⟨mem_univ z, by simp [hzU, hzV]⟩⟩)
    have hle1 := card_le_card hsub
    have hle2 := card_insert_le x₀ ((G.neighborFinset m ∩ M) ∪ (G.neighborFinset m ∩ Nv))
    have hle3 := card_union_le (G.neighborFinset m ∩ M) (G.neighborFinset m ∩ Nv)
    omega
  -- m3 has exactly 1 neighbor in {m1, m2} and 1 in {y1, y2}
  have hm₃M_le1 : (G.neighborFinset m₃ ∩ M).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have haM : a ∈ M := (mem_inter.mp ha).2
    have hbM : b ∈ M := (mem_inter.mp hb).2
    have hma : G.Adj m₃ a := (mem_neighborFinset G m₃ a).mp (mem_inter.mp ha).1
    have hmb : G.Adj m₃ b := (mem_neighborFinset G m₃ b).mp (mem_inter.mp hb).1
    rw [hM_set] at haM hbM
    simp only [mem_insert, mem_singleton] at haM hbM
    rcases haM with rfl | rfl | rfl | rfl <;> rcases hbM with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact False.elim (hma.ne rfl) | exact False.elim (hmb.ne rfl) | exact False.elim (hno_m₃m₄ hma) | exact False.elim (hno_m₃m₄ hmb) | exact False.elim (hno_both_m₁m₂ m₃ hm₃M ⟨hma, hmb⟩) | exact False.elim (hno_both_m₁m₂ m₃ hm₃M ⟨hmb, hma⟩)
  have hm₄M_le1 : (G.neighborFinset m₄ ∩ M).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have haM : a ∈ M := (mem_inter.mp ha).2
    have hbM : b ∈ M := (mem_inter.mp hb).2
    have hma : G.Adj m₄ a := (mem_neighborFinset G m₄ a).mp (mem_inter.mp ha).1
    have hmb : G.Adj m₄ b := (mem_neighborFinset G m₄ b).mp (mem_inter.mp hb).1
    rw [hM_set] at haM hbM
    simp only [mem_insert, mem_singleton] at haM hbM
    rcases haM with rfl | rfl | rfl | rfl <;> rcases hbM with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact False.elim (hma.ne rfl) | exact False.elim (hmb.ne rfl) | exact False.elim (hno_m₃m₄ hma.symm) | exact False.elim (hno_m₃m₄ hmb.symm) | exact False.elim (hno_both_m₁m₂ m₄ hm₄M ⟨hma, hmb⟩) | exact False.elim (hno_both_m₁m₂ m₄ hm₄M ⟨hmb, hma⟩)
  have hm₃_nbrs : (G.Adj m₃ m₁ ∨ G.Adj m₃ m₂) ∧ (G.Adj m₃ y₁ ∨ G.Adj m₃ y₂) := by
    have hsp := m_nbr_split m₃ hm₃M x₁ hx₁Nu hx₁m₃.symm
    have hnv := hM_Nv_le m₃ hm₃M
    have hMpos : 0 < (G.neighborFinset m₃ ∩ M).card := by omega
    have hNpos : 0 < (G.neighborFinset m₃ ∩ Nv).card := by omega
    rcases Finset.card_pos.mp hMpos with ⟨a, ha⟩
    rcases Finset.card_pos.mp hNpos with ⟨b, hb⟩
    have hma : G.Adj m₃ a := (mem_neighborFinset G m₃ a).mp (mem_inter.mp ha).1
    have haM : a ∈ M := (mem_inter.mp ha).2
    have hmb : G.Adj m₃ b := (mem_neighborFinset G m₃ b).mp (mem_inter.mp hb).1
    have hbN : b ∈ Nv := (mem_inter.mp hb).2
    rw [hM_set] at haM; rw [hNv_set] at hbN
    simp only [mem_insert, mem_singleton] at haM hbN
    refine ⟨?_, ?_⟩
    · rcases haM with rfl | rfl | rfl | rfl
      · exact Or.inl hma
      · exact Or.inr hma
      · exact False.elim (hma.ne rfl)
      · exact False.elim (hno_m₃m₄ hma)
    · rcases hbN with rfl | rfl
      · exact Or.inl hmb
      · exact Or.inr hmb
  have hm₄_nbrs : (G.Adj m₄ m₁ ∨ G.Adj m₄ m₂) ∧ (G.Adj m₄ y₁ ∨ G.Adj m₄ y₂) := by
    have hsp := m_nbr_split m₄ hm₄M x₂ hx₂Nu hx₂m₄.symm
    have hnv := hM_Nv_le m₄ hm₄M
    have hMpos : 0 < (G.neighborFinset m₄ ∩ M).card := by omega
    have hNpos : 0 < (G.neighborFinset m₄ ∩ Nv).card := by omega
    rcases Finset.card_pos.mp hMpos with ⟨a, ha⟩
    rcases Finset.card_pos.mp hNpos with ⟨b, hb⟩
    have hma : G.Adj m₄ a := (mem_neighborFinset G m₄ a).mp (mem_inter.mp ha).1
    have haM : a ∈ M := (mem_inter.mp ha).2
    have hmb : G.Adj m₄ b := (mem_neighborFinset G m₄ b).mp (mem_inter.mp hb).1
    have hbN : b ∈ Nv := (mem_inter.mp hb).2
    rw [hM_set] at haM; rw [hNv_set] at hbN
    simp only [mem_insert, mem_singleton] at haM hbN
    refine ⟨?_, ?_⟩
    · rcases haM with rfl | rfl | rfl | rfl
      · exact Or.inl hma
      · exact Or.inr hma
      · exact False.elim (hno_m₃m₄ hma.symm)
      · exact False.elim (hma.ne rfl)
    · rcases hbN with rfl | rfl
      · exact Or.inl hmb
      · exact Or.inr hmb
  -- Case A helper: m3 and m4 share the same neighbor ma in {m1, m2}
  have case_same_m : ∀ {ma mb : V}, ({ma, mb} : Finset V) = {m₁, m₂} → ma ≠ mb →
      G.Adj m₃ ma → G.Adj m₄ ma → False := by
    intro ma mb hpair hne_ab hm₃a hm₄a
    have hmaM : ma ∈ M := by
      have : ma ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_self ma {mb}
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hmbM : mb ∈ M := by
      have : mb ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self mb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hx₃mb : G.Adj x₃ mb := by
      have : mb ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self mb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hno_m₃b : ¬ G.Adj m₃ mb := by
      intro h
      have hboth : G.Adj m₃ m₁ ∧ G.Adj m₃ m₂ := by
        have h1 : m₁ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_self m₁ {m₂}
        have h2 : m₂ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self m₂)
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact ⟨hm₃a, h⟩ | exact ⟨h, hm₃a⟩ | exact False.elim (hm₁_ne_m₂ rfl)
      exact hno_both_m₁m₂ m₃ hm₃M hboth
    have hno_m₄b : ¬ G.Adj m₄ mb := by
      intro h
      have hboth : G.Adj m₄ m₁ ∧ G.Adj m₄ m₂ := by
        have h1 : m₁ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_self m₁ {m₂}
        have h2 : m₂ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self m₂)
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact ⟨hm₄a, h⟩ | exact ⟨h, hm₄a⟩ | exact False.elim (hm₁_ne_m₂ rfl)
      exact hno_both_m₁m₂ m₄ hm₄M hboth
    have hmbM_sub : G.neighborFinset mb ∩ M ⊆ {ma} := by
      intro z hz
      have hmz : G.Adj mb z := (mem_neighborFinset G mb z).mp (mem_inter.mp hz).1
      have hzM : z ∈ M := (mem_inter.mp hz).2
      rw [hM_set] at hzM
      simp only [mem_insert, mem_singleton] at hzM ⊢
      rcases hzM with h | h | h | h
      · subst z; have h1 : m₁ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_self m₁ {m₂}
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · rfl
        · exact False.elim (hmz.ne rfl)
      · subst z; have h2 : m₂ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self m₂)
        simp only [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl
        · rfl
        · exact False.elim (hmz.ne rfl)
      · subst z; exact False.elim (hno_m₃b hmz.symm)
      · subst z; exact False.elim (hno_m₄b hmz.symm)
    have hmbM_le1 : (G.neighborFinset mb ∩ M).card ≤ 1 := by
      calc (G.neighborFinset mb ∩ M).card ≤ ({ma} : Finset V).card := card_le_card hmbM_sub
        _ = 1 := card_singleton ma
    have hsp := m_nbr_split mb hmbM x₃ hx₃Nu hx₃mb.symm
    have hnv := hM_Nv_le mb hmbM
    have hmba : G.Adj mb ma := by
      rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset mb ∩ M).card) with ⟨z, hz⟩
      have hz_eq : z = ma := mem_singleton.mp (hmbM_sub hz)
      exact hz_eq ▸ (mem_neighborFinset G mb z).mp (mem_inter.mp hz).1
    have hmb_y : G.Adj mb y₁ ∨ G.Adj mb y₂ := by
      rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset mb ∩ Nv).card) with ⟨z, hz⟩
      have hmz : G.Adj mb z := (mem_neighborFinset G mb z).mp (mem_inter.mp hz).1
      have hzN : z ∈ Nv := (mem_inter.mp hz).2
      rw [hNv_set] at hzN; simp only [mem_insert, mem_singleton] at hzN
      rcases hzN with rfl | rfl
      · exact Or.inl hmz
      · exact Or.inr hmz
    have hmb_ne3 : mb ≠ m₃ := by
      have : mb ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self mb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hmb_ne4 : mb ≠ m₄ := by
      have : mb ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self mb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    rcases hmb_y with hby₁ | hby₂ <;> rcases hm₃_nbrs.2 with h3y₁ | h3y₂ <;> rcases hm₄_nbrs.2 with h4y₁ | h4y₂
    · exact hno4 ma mb y₁ m₃ hmba.symm hby₁ h3y₁.symm hm₃a (ne_VM y₁ hy₁V ma hmaM).symm hmb_ne3
    · exact hno4 ma mb y₁ m₃ hmba.symm hby₁ h3y₁.symm hm₃a (ne_VM y₁ hy₁V ma hmaM).symm hmb_ne3
    · exact hno4 ma mb y₁ m₄ hmba.symm hby₁ h4y₁.symm hm₄a (ne_VM y₁ hy₁V ma hmaM).symm hmb_ne4
    · exact hno4 ma m₃ y₂ m₄ hm₃a.symm h3y₂ h4y₂.symm hm₄a (ne_VM y₂ hy₂V ma hmaM).symm hm₃_ne_m₄
    · exact hno4 ma m₃ y₁ m₄ hm₃a.symm h3y₁ h4y₁.symm hm₄a (ne_VM y₁ hy₁V ma hmaM).symm hm₃_ne_m₄
    · exact hno4 ma mb y₂ m₄ hmba.symm hby₂ h4y₂.symm hm₄a (ne_VM y₂ hy₂V ma hmaM).symm hmb_ne4
    · exact hno4 ma mb y₂ m₃ hmba.symm hby₂ h3y₂.symm hm₃a (ne_VM y₂ hy₂V ma hmaM).symm hmb_ne3
    · exact hno4 ma mb y₂ m₃ hmba.symm hby₂ h3y₂.symm hm₃a (ne_VM y₂ hy₂V ma hmaM).symm hmb_ne3
  -- Case B helper: m3 ~ ma, m4 ~ mb with {ma, mb} = {m1, m2}
  have case_diff_m : ∀ {ma mb : V}, ({ma, mb} : Finset V) = {m₁, m₂} → ma ≠ mb →
      G.Adj m₃ ma → G.Adj m₄ mb → False := by
    intro ma mb hpair hne_ab hm₃a hm₄b
    have hmaM : ma ∈ M := by
      have : ma ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_self ma {mb}
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hmbM : mb ∈ M := by
      have : mb ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self mb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hma_ne3 : ma ≠ m₃ := by
      have : ma ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_self ma {mb}
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hma_ne4 : ma ≠ m₄ := by
      have : ma ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_self ma {mb}
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hmb_ne3 : mb ≠ m₃ := by
      have : mb ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self mb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hmb_ne4 : mb ≠ m₄ := by
      have : mb ∈ ({m₁, m₂} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self mb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    -- Subcase B2 helper: m3 ~ ya and m4 ~ ya with {ya, yb} = {y1, y2}
    have case_same_y : ∀ {ya yb : V}, ({ya, yb} : Finset V) = {y₁, y₂} → ya ≠ yb →
        G.Adj m₃ ya → G.Adj m₄ ya → False := by
      intro ya yb hypair hyne h3ya h4ya
      have hyaNv : ya ∈ Nv := by
        rw [hNv_set, ← hypair]; exact mem_insert_self ya {yb}
      have hybNv : yb ∈ Nv := by
        rw [hNv_set, ← hypair]; exact mem_insert_of_mem (mem_singleton_self yb)
      have hvya : G.Adj v ya := (mem_neighborFinset G v ya).mp hyaNv
      have hvyb : G.Adj v yb := (mem_neighborFinset G v yb).mp hybNv
      have hyaV : ya ∈ closedV := mem_insert_of_mem hyaNv
      have hybV : yb ∈ closedV := mem_insert_of_mem hybNv
      have hyb_ne_r : yb ≠ r := hv_eq_r ▸ hvyb.ne.symm
      have hdyb : 3 ≤ (G.neighborFinset yb).card := by simpa using hdeg yb hyb_ne_r
      -- yb cannot be adjacent to m3 or m4 (else C4 with v)
      have hno_yb3 : ¬ G.Adj yb m₃ := fun h =>
        hno4 v ya m₃ yb hvya h3ya.symm h.symm hvyb.symm (ne_VM v hvV m₃ hm₃M) hyne
      have hno_yb4 : ¬ G.Adj yb m₄ := fun h =>
        hno4 v ya m₄ yb hvya h4ya.symm h.symm hvyb.symm (ne_VM v hvV m₄ hm₄M) hyne
      -- Every neighbor of yb is in {v, ya, ma, mb}
      have hyb_sub : G.neighborFinset yb ⊆ {v, ya, ma, mb} := by
        intro z hz
        have hyz : G.Adj yb z := (mem_neighborFinset G yb z).mp hz
        by_cases hzU : z ∈ closedU
        · rcases mem_insert.mp hzU with rfl | hzNu
          · have := hdist (.cons hyz.symm (.cons hvyb.symm .nil)); simp at this
          · exact False.elim (hno_edge_Nu_closedV z hzNu yb hybV hyz.symm)
        · by_cases hzV : z ∈ closedV
          · rcases mem_insert.mp hzV with rfl | hzNv
            · simp
            · rw [hNv_set, ← hypair] at hzNv
              simp only [mem_insert, mem_singleton] at hzNv ⊢
              rcases hzNv with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact False.elim (hyz.ne rfl)
          · have hzM : z ∈ M := mem_sdiff.mpr ⟨mem_univ z, by simp [hzU, hzV]⟩
            rw [hM_set] at hzM
            simp only [mem_insert, mem_singleton] at hzM ⊢
            rcases hzM with h | h | h | h
            · subst z; have h1 : m₁ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_self m₁ {m₂}
              simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
            · subst z; have h2 : m₂ ∈ ({ma, mb} : Finset V) := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self m₂)
              simp only [mem_insert, mem_singleton] at h2
              rcases h2 with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
            · subst z; exact False.elim (hno_yb3 hyz)
            · subst z; exact False.elim (hno_yb4 hyz)
      have hyb_m : G.Adj yb ma ∨ G.Adj yb mb := by
        by_contra h
        push Not at h
        have hsub2 : G.neighborFinset yb ⊆ {v, ya} := by
          intro z hz
          have hz4 := hyb_sub hz
          simp only [mem_insert, mem_singleton] at hz4 ⊢
          rcases hz4 with hz_eq | hz_eq | hz_eq | hz_eq
          · exact Or.inl hz_eq
          · exact Or.inr hz_eq
          · subst z; exact False.elim (h.1 ((mem_neighborFinset G yb ma).mp hz))
          · subst z; exact False.elim (h.2 ((mem_neighborFinset G yb mb).mp hz))
        have hle := card_le_card hsub2
        have h2 : ({v, ya} : Finset V).card ≤ 2 := card_le_two
        omega
      rcases hyb_m with hyb_a | hyb_b
      · -- C8: x2 - x1 - m3 - ma - yb - v - ya - m4 - x2
        refine no_c8_of_no_pow2_cycle hno hx₁₂.symm hx₁m₃ hm₃a hyb_a.symm hvyb.symm hvya h4ya.symm hx₂m₄.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hx₁_ne_x₂.symm, ne_UM x₂ hx₂U m₃ hm₃M, ne_UM x₂ hx₂U ma hmaM, ne_UV x₂ hx₂U yb hybV,
            ne_UV x₂ hx₂U v hvV, ne_UV x₂ hx₂U ya hyaV, ne_UM x₂ hx₂U m₄ hm₄M⟩,
          ⟨ne_UM x₁ hx₁U m₃ hm₃M, ne_UM x₁ hx₁U ma hmaM, ne_UV x₁ hx₁U yb hybV,
            ne_UV x₁ hx₁U v hvV, ne_UV x₁ hx₁U ya hyaV, ne_UM x₁ hx₁U m₄ hm₄M⟩,
          ⟨hma_ne3.symm, (ne_VM yb hybV m₃ hm₃M).symm, (ne_VM v hvV m₃ hm₃M).symm,
            (ne_VM ya hyaV m₃ hm₃M).symm, hm₃_ne_m₄⟩,
          ⟨(ne_VM yb hybV ma hmaM).symm, (ne_VM v hvV ma hmaM).symm,
            (ne_VM ya hyaV ma hmaM).symm, hma_ne4⟩,
          ⟨hvyb.ne.symm, hyne.symm, ne_VM yb hybV m₄ hm₄M⟩,
          ⟨hvya.ne, ne_VM v hvV m₄ hm₄M⟩,
          ne_VM ya hyaV m₄ hm₄M⟩
      · -- C8: x1 - x2 - m4 - mb - yb - v - ya - m3 - x1
        refine no_c8_of_no_pow2_cycle hno hx₁₂ hx₂m₄ hm₄b hyb_b.symm hvyb.symm hvya h3ya.symm hx₁m₃.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hx₁_ne_x₂, ne_UM x₁ hx₁U m₄ hm₄M, ne_UM x₁ hx₁U mb hmbM, ne_UV x₁ hx₁U yb hybV,
            ne_UV x₁ hx₁U v hvV, ne_UV x₁ hx₁U ya hyaV, ne_UM x₁ hx₁U m₃ hm₃M⟩,
          ⟨ne_UM x₂ hx₂U m₄ hm₄M, ne_UM x₂ hx₂U mb hmbM, ne_UV x₂ hx₂U yb hybV,
            ne_UV x₂ hx₂U v hvV, ne_UV x₂ hx₂U ya hyaV, ne_UM x₂ hx₂U m₃ hm₃M⟩,
          ⟨hmb_ne4.symm, (ne_VM yb hybV m₄ hm₄M).symm, (ne_VM v hvV m₄ hm₄M).symm,
            (ne_VM ya hyaV m₄ hm₄M).symm, hm₃_ne_m₄.symm⟩,
          ⟨(ne_VM yb hybV mb hmbM).symm, (ne_VM v hvV mb hmbM).symm,
            (ne_VM ya hyaV mb hmbM).symm, hmb_ne3⟩,
          ⟨hvyb.ne.symm, hyne.symm, ne_VM yb hybV m₃ hm₃M⟩,
          ⟨hvya.ne, ne_VM v hvV m₃ hm₃M⟩,
          ne_VM ya hyaV m₃ hm₃M⟩
    rcases hm₃_nbrs.2 with h3y₁ | h3y₂ <;> rcases hm₄_nbrs.2 with h4y₁ | h4y₂
    · exact case_same_y rfl hy₁_ne_y₂ h3y₁ h4y₁
    · -- Subcase B1: C8 u - x1 - m3 - y1 - v - y2 - m4 - x2 - u
      refine no_c8_of_no_pow2_cycle hno hux₁ hx₁m₃ h3y₁ hvy₁.symm hvy₂ h4y₂.symm hx₂m₄.symm hux₂.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hux₁.ne, ne_UM u huU m₃ hm₃M, ne_UV u huU y₁ hy₁V, ne_UV u huU v hvV,
          ne_UV u huU y₂ hy₂V, ne_UM u huU m₄ hm₄M, hux₂.ne⟩,
        ⟨ne_UM x₁ hx₁U m₃ hm₃M, ne_UV x₁ hx₁U y₁ hy₁V, ne_UV x₁ hx₁U v hvV,
          ne_UV x₁ hx₁U y₂ hy₂V, ne_UM x₁ hx₁U m₄ hm₄M, hx₁_ne_x₂⟩,
        ⟨(ne_VM y₁ hy₁V m₃ hm₃M).symm, (ne_VM v hvV m₃ hm₃M).symm, (ne_VM y₂ hy₂V m₃ hm₃M).symm,
          hm₃_ne_m₄, (ne_UM x₂ hx₂U m₃ hm₃M).symm⟩,
        ⟨hvy₁.ne.symm, hy₁_ne_y₂, ne_VM y₁ hy₁V m₄ hm₄M, (ne_UV x₂ hx₂U y₁ hy₁V).symm⟩,
        ⟨hvy₂.ne, ne_VM v hvV m₄ hm₄M, (ne_UV x₂ hx₂U v hvV).symm⟩,
        ⟨ne_VM y₂ hy₂V m₄ hm₄M, (ne_UV x₂ hx₂U y₂ hy₂V).symm⟩,
        (ne_UM x₂ hx₂U m₄ hm₄M).symm⟩
    · -- Subcase B1 swapped: C8 u - x1 - m3 - y2 - v - y1 - m4 - x2 - u
      refine no_c8_of_no_pow2_cycle hno hux₁ hx₁m₃ h3y₂ hvy₂.symm hvy₁ h4y₁.symm hx₂m₄.symm hux₂.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hux₁.ne, ne_UM u huU m₃ hm₃M, ne_UV u huU y₂ hy₂V, ne_UV u huU v hvV,
          ne_UV u huU y₁ hy₁V, ne_UM u huU m₄ hm₄M, hux₂.ne⟩,
        ⟨ne_UM x₁ hx₁U m₃ hm₃M, ne_UV x₁ hx₁U y₂ hy₂V, ne_UV x₁ hx₁U v hvV,
          ne_UV x₁ hx₁U y₁ hy₁V, ne_UM x₁ hx₁U m₄ hm₄M, hx₁_ne_x₂⟩,
        ⟨(ne_VM y₂ hy₂V m₃ hm₃M).symm, (ne_VM v hvV m₃ hm₃M).symm, (ne_VM y₁ hy₁V m₃ hm₃M).symm,
          hm₃_ne_m₄, (ne_UM x₂ hx₂U m₃ hm₃M).symm⟩,
        ⟨hvy₂.ne.symm, hy₁_ne_y₂.symm, ne_VM y₂ hy₂V m₄ hm₄M, (ne_UV x₂ hx₂U y₂ hy₂V).symm⟩,
        ⟨hvy₁.ne, ne_VM v hvV m₄ hm₄M, (ne_UV x₂ hx₂U v hvV).symm⟩,
        ⟨ne_VM y₁ hy₁V m₄ hm₄M, (ne_UV x₂ hx₂U y₁ hy₁V).symm⟩,
        (ne_UM x₂ hx₂U m₄ hm₄M).symm⟩
    · exact case_same_y (Finset.pair_comm y₂ y₁) hy₁_ne_y₂.symm h3y₂ h4y₂
  -- Final dispatch on m3, m4's neighbors in {m1, m2}
  rcases hm₃_nbrs.1 with h3m₁ | h3m₂ <;> rcases hm₄_nbrs.1 with h4m₁ | h4m₂
  · exact case_same_m rfl hm₁_ne_m₂ h3m₁ h4m₁
  · exact case_diff_m rfl hm₁_ne_m₂ h3m₁ h4m₂
  · exact case_diff_m (Finset.pair_comm m₂ m₁) hm₁_ne_m₂.symm h3m₂ h4m₁
  · exact case_same_m (Finset.pair_comm m₂ m₁) hm₁_ne_m₂.symm h3m₂ h4m₂


set_option maxHeartbeats 4000000 in
private lemma core_11_diam3 {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {r : V}
    (hcard : Fintype.card V = 11)
    (hdegr : G.degree r = 2)
    (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hdist_le3 : ∀ w : V, ∃ p : G.Walk r w, p.length ≤ 3) : False := by
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun _ _ _ _ => no_c4_of_no_pow2_cycle hno
  let D1 : Finset V := G.neighborFinset r
  have hD1_card : D1.card = 2 := by simpa [D1] using hdegr
  rcases Finset.card_eq_two.mp hD1_card with ⟨y₁, y₂, hy₁_ne_y₂, hD1_set⟩
  have hy₁D1 : y₁ ∈ D1 := hD1_set ▸ mem_insert_self y₁ {y₂}
  have hy₂D1 : y₂ ∈ D1 := hD1_set ▸ mem_insert_of_mem (mem_singleton_self y₂)
  have hry₁ : G.Adj r y₁ := (mem_neighborFinset G r y₁).mp hy₁D1
  have hry₂ : G.Adj r y₂ := (mem_neighborFinset G r y₂).mp hy₂D1
  -- Prove ¬ G.Adj y₁ y₂ (else |V| ≤ 1 + 2 + 2 + 4 = 9 < 11)
  have hno_y12 : ¬ G.Adj y₁ y₂ := by
    intro hy12
    let A0 : Finset V := (G.neighborFinset y₁).erase r |>.erase y₂
    let B0 : Finset V := (G.neighborFinset y₂).erase r |>.erase y₁
    have hA0_le : A0.card ≤ 1 := by
      dsimp only [A0]
      have h1 : (G.neighborFinset y₁).card = 3 := by simpa using hdeg3 y₁ hry₁.ne.symm
      rw [card_erase_of_mem (mem_erase.mpr ⟨hry₂.ne.symm, (mem_neighborFinset G y₁ y₂).mpr hy12⟩),
          card_erase_of_mem ((mem_neighborFinset G y₁ r).mpr hry₁.symm), h1]
    have hB0_le : B0.card ≤ 1 := by
      dsimp only [B0]
      have h1 : (G.neighborFinset y₂).card = 3 := by simpa using hdeg3 y₂ hry₂.ne.symm
      rw [card_erase_of_mem (mem_erase.mpr ⟨hry₁.ne.symm, (mem_neighborFinset G y₂ y₁).mpr hy12.symm⟩),
          card_erase_of_mem ((mem_neighborFinset G y₂ r).mpr hry₂.symm), h1]
    let L2 : Finset V := A0 ∪ B0
    have hL2_le : L2.card ≤ 2 := by dsimp only [L2]; have := card_union_le A0 B0; omega
    let L3 : Finset V := L2.biUnion (fun z => G.neighborFinset z)
    have hL3_le : L3.card ≤ 6 := by
      calc L3.card ≤ ∑ z ∈ L2, (G.neighborFinset z).card := card_biUnion_le
        _ ≤ ∑ _z ∈ L2, 3 := Finset.sum_le_sum fun z _ => by
              by_cases hzr : z = r
              · subst z; have : (G.neighborFinset r).card = 2 := by simpa using hdegr
                omega
              · have : (G.neighborFinset z).card = 3 := by simpa using hdeg3 z hzr
                omega
        _ = L2.card * 3 := by simp
        _ ≤ 6 := by omega
    have hcover : (univ : Finset V) ⊆ insert r D1 ∪ (L2 ∪ L3) := by
      intro w _; rcases hdist_le3 w with ⟨p, hp⟩
      cases p with
      | nil => exact mem_union_left _ (mem_insert_self r D1)
      | @cons _ w1 _ h1 p1 =>
        cases p1 with
        | nil => exact mem_union_left _ (mem_insert_of_mem ((mem_neighborFinset G r w).mpr h1))
        | @cons _ w2 _ h2 p2 =>
          cases p2 with
          | nil =>
            by_cases hwr : w = r
            · subst w; exact mem_union_left _ (mem_insert_self r D1)
            · by_cases hwD1 : w ∈ D1
              · exact mem_union_left _ (mem_insert_of_mem hwD1)
              · have hw1D1 : w1 ∈ D1 := (mem_neighborFinset G r w1).mpr h1
                rw [hD1_set] at hw1D1; simp only [mem_insert, mem_singleton] at hw1D1
                refine mem_union_right _ (mem_union_left _ ?_)
                rcases hw1D1 with hw1a | hw1b <;> subst w1
                · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hwD1 (h ▸ hy₂D1), mem_erase.mpr ⟨hwr, (mem_neighborFinset G y₁ w).mpr h2⟩⟩)
                · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hwD1 (h ▸ hy₁D1), mem_erase.mpr ⟨hwr, (mem_neighborFinset G y₂ w).mpr h2⟩⟩)
          | @cons _ w3 _ h3 p3 =>
            cases p3 with
            | nil =>
              by_cases hw2r : w2 = r
              · subst w2; exact mem_union_left _ (mem_insert_of_mem ((mem_neighborFinset G r w).mpr h3))
              · by_cases hw2D1 : w2 ∈ D1
                · by_cases hwr : w = r
                  · subst w; exact mem_union_left _ (mem_insert_self r D1)
                  · by_cases hwD1 : w ∈ D1
                    · exact mem_union_left _ (mem_insert_of_mem hwD1)
                    · rw [hD1_set] at hw2D1; simp only [mem_insert, mem_singleton] at hw2D1
                      refine mem_union_right _ (mem_union_left _ ?_)
                      rcases hw2D1 with hw2a | hw2b <;> subst w2
                      · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hwD1 (h ▸ hy₂D1), mem_erase.mpr ⟨hwr, (mem_neighborFinset G y₁ w).mpr h3⟩⟩)
                      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hwD1 (h ▸ hy₁D1), mem_erase.mpr ⟨hwr, (mem_neighborFinset G y₂ w).mpr h3⟩⟩)
                · have hw2L2 : w2 ∈ L2 := by
                    have hw1D1 : w1 ∈ D1 := (mem_neighborFinset G r w1).mpr h1
                    rw [hD1_set] at hw1D1; simp only [mem_insert, mem_singleton] at hw1D1
                    rcases hw1D1 with hw1a | hw1b <;> subst w1
                    · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hw2D1 (h ▸ hy₂D1), mem_erase.mpr ⟨hw2r, (mem_neighborFinset G y₁ w2).mpr h2⟩⟩)
                    · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hw2D1 (h ▸ hy₁D1), mem_erase.mpr ⟨hw2r, (mem_neighborFinset G y₂ w2).mpr h2⟩⟩)
                  exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨w2, hw2L2, (mem_neighborFinset G w2 w).mpr h3⟩))
            | cons _ _ => simp at hp; omega
    have h1 := card_le_card hcover
    have h2 := card_union_le (insert r D1) (L2 ∪ L3)
    have h3 := card_union_le L2 L3
    have h4 : (insert r D1).card = 3 := by rw [card_insert_of_notMem (by simp [D1]), hD1_card]
    have h5 : (univ : Finset V).card = 11 := by rw [card_univ, hcard]
    -- Wait: 3 + 2 + 6 = 11, so tighten L3 by erasing y₁, y₂ from neighborFinset z (each z ∈ L2 is adj to y₁ or y₂!)
    have hL3_le4 : (L3 \ insert r D1).card ≤ 4 := by
      have hsub3 : L3 \ insert r D1 ⊆ L2.biUnion (fun z => (G.neighborFinset z).filter (fun w => w ∉ D1)) := by
        intro w hw; rcases mem_biUnion.mp (mem_sdiff.mp hw).1 with ⟨z, hzL2, hzw⟩
        exact mem_biUnion.mpr ⟨z, hzL2, mem_filter.mpr ⟨hzw, fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem h)⟩⟩
      calc (L3 \ insert r D1).card
          ≤ (L2.biUnion (fun z => (G.neighborFinset z).filter (fun w => w ∉ D1))).card := card_le_card hsub3
        _ ≤ ∑ z ∈ L2, ((G.neighborFinset z).filter (fun w => w ∉ D1)).card := card_biUnion_le
        _ ≤ ∑ _z ∈ L2, 2 := Finset.sum_le_sum fun z hz => by
              have hzr : z ≠ r := by
                rcases mem_union.mp hz with h | h <;> exact (mem_erase.mp (mem_erase.mp h).2).1
              have hdz : (G.neighborFinset z).card = 3 := by simpa using hdeg3 z hzr
              have hexD1 : ∃ y ∈ D1, G.Adj z y := by
                rcases mem_union.mp hz with h | h
                · exact ⟨y₁, hy₁D1, ((mem_neighborFinset G y₁ z).mp (mem_of_mem_erase (mem_of_mem_erase h))).symm⟩
                · exact ⟨y₂, hy₂D1, ((mem_neighborFinset G y₂ z).mp (mem_of_mem_erase (mem_of_mem_erase h))).symm⟩
              rcases hexD1 with ⟨y, hyD1, hzy⟩
              have hsubz : (G.neighborFinset z).filter (fun w => w ∉ D1) ⊆ (G.neighborFinset z).erase y := by
                intro w hw; exact mem_erase.mpr ⟨fun h => (mem_filter.mp hw).2 (h ▸ hyD1), (mem_filter.mp hw).1⟩
              have := card_le_card hsubz
              rw [card_erase_of_mem ((mem_neighborFinset G z y).mpr hzy), hdz] at this; omega
        _ = L2.card * 2 := by simp
        _ ≤ 4 := by omega
    have hcover2 : (univ : Finset V) ⊆ insert r D1 ∪ (L2 ∪ (L3 \ insert r D1)) := by
      intro w hw; have := hcover hw
      by_cases hwU : w ∈ insert r D1
      · exact mem_union_left _ hwU
      · rcases mem_union.mp this with h | h
        · exact mem_union_left _ h
        · rcases mem_union.mp h with h | h
          · exact mem_union_right _ (mem_union_left _ h)
          · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h, hwU⟩))
    have h6 := card_le_card hcover2
    have h7 := card_union_le (insert r D1) (L2 ∪ (L3 \ insert r D1))
    have h8 := card_union_le L2 (L3 \ insert r D1)
    omega
  -- Now y₁ ≁ y₂! Build A = N(y₁)  {r}, B = N(y₂)  {r}, D2 = A ∪ B (card 4), M = univ  (insert r D1 ∪ D2) (card 4).
  let A : Finset V := (G.neighborFinset y₁).erase r
  let B : Finset V := (G.neighborFinset y₂).erase r
  have hA_card : A.card = 2 := by
    rw [card_erase_of_mem ((mem_neighborFinset G y₁ r).mpr hry₁.symm)]
    have : (G.neighborFinset y₁).card = 3 := by simpa using hdeg3 y₁ hry₁.ne.symm
    omega
  have hB_card : B.card = 2 := by
    rw [card_erase_of_mem ((mem_neighborFinset G y₂ r).mpr hry₂.symm)]
    have : (G.neighborFinset y₂).card = 3 := by simpa using hdeg3 y₂ hry₂.ne.symm
    omega
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    exact hno4 r y₁ z y₂ hry₁ ((mem_neighborFinset G y₁ z).mp (mem_of_mem_erase hzA))
      ((mem_neighborFinset G y₂ z).mp (mem_of_mem_erase hzB)).symm hry₂.symm
      (mem_erase.mp hzA).1.symm hy₁_ne_y₂
  let D2 : Finset V := A ∪ B
  have hD2_card : D2.card = 4 := by rw [card_union_of_disjoint hAB_disj, hA_card, hB_card]
  have hD2_disj_U : Disjoint D2 (insert r D1) := by
    rw [Finset.disjoint_left]; intro z hzD2 hzU
    rcases mem_insert.mp hzU with hzr | hzD1
    · subst z; rcases mem_union.mp hzD2 with h | h <;> exact notMem_erase r _ h
    · rw [hD1_set] at hzD1; simp only [mem_insert, mem_singleton] at hzD1
      rcases mem_union.mp hzD2 with h | h <;> rcases hzD1 with hz1 | hz2 <;> subst z
      · exact ((mem_neighborFinset G y₁ y₁).mp (mem_of_mem_erase h)).ne rfl
      · exact hno_y12 ((mem_neighborFinset G y₁ y₂).mp (mem_of_mem_erase h))
      · exact hno_y12 ((mem_neighborFinset G y₂ y₁).mp (mem_of_mem_erase h)).symm
      · exact ((mem_neighborFinset G y₂ y₂).mp (mem_of_mem_erase h)).ne rfl
  let S : Finset V := insert r D1 ∪ D2
  have hS_card : S.card = 7 := by
    rw [card_union_of_disjoint hD2_disj_U.symm, card_insert_of_notMem (by simp [D1]), hD1_card, hD2_card]
  let M : Finset V := univ \ S
  have hM_card : M.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, hcard, hS_card]
  have hM_disj_S : Disjoint M S := sdiff_disjoint
  have ne_MS : ∀ m ∈ M, ∀ s ∈ S, m ≠ s := fun m hm s hs h => Finset.disjoint_left.mp hM_disj_S hm (h ▸ hs)
  have ne_D2_U : ∀ d ∈ D2, ∀ u ∈ insert r D1, d ≠ u := fun d hd u hu h => Finset.disjoint_left.mp hD2_disj_U hd (h ▸ hu)
  have hrU : r ∈ insert r D1 := mem_insert_self r D1
  have hy₁U : y₁ ∈ insert r D1 := mem_insert_of_mem hy₁D1
  have hy₂U : y₂ ∈ insert r D1 := mem_insert_of_mem hy₂D1
  -- No edges between M and insert r D1
  have hno_M_U : ∀ m ∈ M, ∀ z ∈ insert r D1, ¬ G.Adj m z := by
    intro m hm z hz hmz
    rcases mem_insert.mp hz with hzr | hzD1
    · subst z; exact ne_MS m hm m (mem_union_left D2 (mem_insert_of_mem ((mem_neighborFinset G r m).mpr hmz.symm))) rfl
    · rw [hD1_set] at hzD1; simp only [mem_insert, mem_singleton] at hzD1
      have hmr : m ≠ r := ne_MS m hm r (mem_union_left D2 hrU)
      rcases hzD1 with hz1 | hz2
      · subst z; exact ne_MS m hm m (mem_union_right _ (mem_union_left B (mem_erase.mpr ⟨hmr, (mem_neighborFinset G y₁ m).mpr hmz.symm⟩))) rfl
      · subst z; exact ne_MS m hm m (mem_union_right _ (mem_union_right A (mem_erase.mpr ⟨hmr, (mem_neighborFinset G y₂ m).mpr hmz.symm⟩))) rfl
  -- Every m ∈ M has at least 1 neighbor in D2 (by hdist_le3)
  have hm_D2_pos : ∀ m ∈ M, 0 < (G.neighborFinset m ∩ D2).card := by
    intro m hm; have hm_ne_r : m ≠ r := ne_MS m hm r (mem_union_left D2 hrU)
    rcases hdist_le3 m with ⟨p, hp⟩
    cases p with
    | nil => exact False.elim (hm_ne_r rfl)
    | @cons _ w1 _ h1 p1 =>
      cases p1 with
      | nil => exact False.elim (hno_M_U m hm r hrU h1.symm)
      | @cons _ w2 _ h2 p2 =>
        cases p2 with
        | nil => exact False.elim (hno_M_U m hm w1 (mem_insert_of_mem ((mem_neighborFinset G r w1).mpr h1)) h2.symm)
        | @cons _ w3 _ h3 p3 =>
          cases p3 with
          | nil =>
            have hw2D2 : w2 ∈ D2 := by
              by_cases hw2U : w2 ∈ insert r D1
              · exact False.elim (hno_M_U m hm w2 hw2U h3.symm)
              · have hw1D1 : w1 ∈ D1 := (mem_neighborFinset G r w1).mpr h1
                rw [hD1_set] at hw1D1; simp only [mem_insert, mem_singleton] at hw1D1
                have hw2r : w2 ≠ r := fun h => hw2U (h ▸ hrU)
                rcases hw1D1 with hw1a | hw1b
                · subst w1; exact mem_union_left B (mem_erase.mpr ⟨hw2r, (mem_neighborFinset G y₁ w2).mpr h2⟩)
                · subst w1; exact mem_union_right A (mem_erase.mpr ⟨hw2r, (mem_neighborFinset G y₂ w2).mpr h2⟩)
            exact Finset.card_pos.mpr ⟨w2, mem_inter.mpr ⟨(mem_neighborFinset G m w2).mpr h3.symm, hw2D2⟩⟩
          | cons _ _ => simp at hp; omega
  -- Degree splits for m ∈ M and d ∈ D2
  have hm_split : ∀ m ∈ M, (G.neighborFinset m ∩ D2).card + (G.neighborFinset m ∩ M).card = 3 := by
    intro m hm
    have hdm : (G.neighborFinset m).card = 3 := by simpa using hdeg3 m (ne_MS m hm r (mem_union_left D2 hrU))
    have hdisj : Disjoint (G.neighborFinset m ∩ D2) (G.neighborFinset m ∩ M) :=
      Finset.disjoint_left.mpr fun z h1 h2 => ne_MS z (mem_inter.mp h2).2 z (mem_union_right _ (mem_inter.mp h1).2) rfl
    have hunion : G.neighborFinset m = (G.neighborFinset m ∩ D2) ∪ (G.neighborFinset m ∩ M) := by
      ext z; simp only [mem_union, mem_inter]; constructor
      · intro hz
        by_cases hzM : z ∈ M
        · exact Or.inr ⟨hz, hzM⟩
        · have hzS : z ∈ S := by by_contra h; exact hzM (mem_sdiff.mpr ⟨mem_univ z, h⟩)
          rcases mem_union.mp hzS with hzU | hzD2
          · exact False.elim (hno_M_U m hm z hzU ((mem_neighborFinset G m z).mp hz))
          · exact Or.inl ⟨hz, hzD2⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    calc (G.neighborFinset m ∩ D2).card + (G.neighborFinset m ∩ M).card
        = ((G.neighborFinset m ∩ D2) ∪ (G.neighborFinset m ∩ M)).card := (card_union_of_disjoint hdisj).symm
      _ = (G.neighborFinset m).card := (congrArg Finset.card hunion).symm
      _ = 3 := hdm
  have hd_split : ∀ d ∈ D2, 1 + (G.neighborFinset d ∩ D2).card + (G.neighborFinset d ∩ M).card = 3 := by
    intro d hd
    have hdd : (G.neighborFinset d).card = 3 := by simpa using hdeg3 d (ne_D2_U d hd r hrU)
    have hex_y : ∃ y ∈ D1, G.neighborFinset d ∩ insert r D1 = {y} := by
      rcases mem_union.mp hd with hdA | hdB
      · refine ⟨y₁, hy₁D1, ?_⟩; ext z; rw [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hz, hzU⟩
          have hdz := (mem_neighborFinset G d z).mp hz
          rcases mem_insert.mp hzU with hzr | hzD1
          · subst z; exact False.elim (ne_D2_U d hd d (mem_insert_of_mem ((mem_neighborFinset G r d).mpr hdz.symm)) rfl)
          · rw [hD1_set] at hzD1; simp only [mem_insert, mem_singleton] at hzD1
            rcases hzD1 with hz1 | hz2
            · exact hz1
            · subst z; exact False.elim (Finset.disjoint_left.mp hAB_disj hdA (mem_erase.mpr ⟨ne_D2_U d hd r hrU, (mem_neighborFinset G y₂ d).mpr hdz.symm⟩))
        · intro hz1; subst z; exact ⟨(mem_neighborFinset G d y₁).mpr ((mem_neighborFinset G y₁ d).mp (mem_of_mem_erase hdA)).symm, hy₁U⟩
      · refine ⟨y₂, hy₂D1, ?_⟩; ext z; rw [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hz, hzU⟩
          have hdz := (mem_neighborFinset G d z).mp hz
          rcases mem_insert.mp hzU with hzr | hzD1
          · subst z; exact False.elim (ne_D2_U d hd d (mem_insert_of_mem ((mem_neighborFinset G r d).mpr hdz.symm)) rfl)
          · rw [hD1_set] at hzD1; simp only [mem_insert, mem_singleton] at hzD1
            rcases hzD1 with hz1 | hz2
            · subst z; exact False.elim (Finset.disjoint_left.mp hAB_disj (mem_erase.mpr ⟨ne_D2_U d hd r hrU, (mem_neighborFinset G y₁ d).mpr hdz.symm⟩) hdB)
            · exact hz2
        · intro hz2; subst z; exact ⟨(mem_neighborFinset G d y₂).mpr ((mem_neighborFinset G y₂ d).mp (mem_of_mem_erase hdB)).symm, hy₂U⟩
    rcases hex_y with ⟨y, _, hy_eq⟩
    have hdisj1 : Disjoint (G.neighborFinset d ∩ insert r D1) (G.neighborFinset d ∩ D2) :=
      Finset.disjoint_left.mpr fun z h1 h2 => ne_D2_U z (mem_inter.mp h2).2 z (mem_inter.mp h1).2 rfl
    have hdisj2 : Disjoint ((G.neighborFinset d ∩ insert r D1) ∪ (G.neighborFinset d ∩ D2)) (G.neighborFinset d ∩ M) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases mem_union.mp h1 with ha | hb
        · exact ne_MS z (mem_inter.mp h2).2 z (mem_union_left D2 (mem_inter.mp ha).2) rfl
        · exact ne_MS z (mem_inter.mp h2).2 z (mem_union_right _ (mem_inter.mp hb).2) rfl
    have hunion : G.neighborFinset d = ((G.neighborFinset d ∩ insert r D1) ∪ (G.neighborFinset d ∩ D2)) ∪ (G.neighborFinset d ∩ M) := by
      ext z; simp only [mem_union, mem_inter]; constructor
      · intro hz
        by_cases hzM : z ∈ M
        · exact Or.inr ⟨hz, hzM⟩
        · have hzS : z ∈ S := by by_contra h; exact hzM (mem_sdiff.mpr ⟨mem_univ z, h⟩)
          rcases mem_union.mp hzS with hzU | hzD2
          · exact Or.inl (Or.inl ⟨hz, hzU⟩)
          · exact Or.inl (Or.inr ⟨hz, hzD2⟩)
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hc1 : (G.neighborFinset d ∩ insert r D1).card = 1 := by rw [hy_eq, card_singleton]
    have hc : 3 = 1 + (G.neighborFinset d ∩ D2).card + (G.neighborFinset d ∩ M).card := by
      calc 3 = (G.neighborFinset d).card := hdd.symm
        _ = (((G.neighborFinset d ∩ insert r D1) ∪ (G.neighborFinset d ∩ D2)) ∪ (G.neighborFinset d ∩ M)).card := congrArg Finset.card hunion
        _ = (G.neighborFinset d ∩ insert r D1).card + (G.neighborFinset d ∩ D2).card + (G.neighborFinset d ∩ M).card := by
              rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1]
        _ = 1 + (G.neighborFinset d ∩ D2).card + (G.neighborFinset d ∩ M).card := by rw [hc1]
    omega
  -- Each m ∈ M has ≤ 1 neighbor in A and ≤ 1 in B
  have hm_A_le1 : ∀ m ∈ M, (G.neighborFinset m ∩ A).card ≤ 1 := by
    intro m hm; rw [Finset.card_le_one]; intro z1 h1 z2 h2; by_contra hne
    exact hno4 y₁ z1 m z2 ((mem_neighborFinset G y₁ z1).mp (mem_of_mem_erase (mem_inter.mp h1).2))
      ((mem_neighborFinset G m z1).mp (mem_inter.mp h1).1).symm
      ((mem_neighborFinset G m z2).mp (mem_inter.mp h2).1)
      ((mem_neighborFinset G y₁ z2).mp (mem_of_mem_erase (mem_inter.mp h2).2)).symm
      (ne_MS m hm y₁ (mem_union_left D2 hy₁U)).symm hne
  have hm_B_le1 : ∀ m ∈ M, (G.neighborFinset m ∩ B).card ≤ 1 := by
    intro m hm; rw [Finset.card_le_one]; intro z1 h1 z2 h2; by_contra hne
    exact hno4 y₂ z1 m z2 ((mem_neighborFinset G y₂ z1).mp (mem_of_mem_erase (mem_inter.mp h1).2))
      ((mem_neighborFinset G m z1).mp (mem_inter.mp h1).1).symm
      ((mem_neighborFinset G m z2).mp (mem_inter.mp h2).1)
      ((mem_neighborFinset G y₂ z2).mp (mem_of_mem_erase (mem_inter.mp h2).2)).symm
      (ne_MS m hm y₂ (mem_union_left D2 hy₂U)).symm hne
  -- Count sum of internal degrees in D2: sD2 = 2 * e(D2) ∈ {0, 2} (cannot be ≥ 4 else G[M] is 2-regular = C4!)
  let sD2 : ℕ := ∑ d ∈ D2, (G.neighborFinset d ∩ D2).card
  let eDM : ℕ := ∑ d ∈ D2, (G.neighborFinset d ∩ M).card
  let sM : ℕ := ∑ m ∈ M, (G.neighborFinset m ∩ M).card
  have heDM_eq : eDM = ∑ m ∈ M, (G.neighborFinset m ∩ D2).card := by
    have hL : eDM = ∑ d ∈ D2, ∑ m ∈ M, if G.Adj d m then 1 else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.card_filter]; congr 1; ext m; simp [mem_inter, mem_neighborFinset, and_comm]
    have hR : ∑ m ∈ M, (G.neighborFinset m ∩ D2).card = ∑ m ∈ M, ∑ d ∈ D2, if G.Adj d m then 1 else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.card_filter]; congr 1; ext d; simp [mem_inter, mem_neighborFinset, and_comm, adj_comm]
    rw [hL, Finset.sum_comm, ← hR]
  have hsD2_even : Even sD2 := by
    let H : SimpleGraph D2 := G.induce (D2 : Set V)
    have hsum' : sD2 = ∑ d : D2, H.degree d := by
      change ∑ d ∈ D2, (G.neighborFinset d ∩ D2).card = _
      rw [← Finset.sum_attach D2]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [SimpleGraph.degree]; refine Finset.card_bij (fun z hz => ⟨z, (mem_inter.mp hz).2⟩) ?_ ?_ ?_
      · intro z hz; simp only [mem_inter, mem_neighborFinset] at hz; simp [H, hz.1]
      · intro z₁ _ z₂ _ h; exact congrArg Subtype.val h
      · intro z hz; simp only [mem_neighborFinset, H, induce_adj] at hz
        exact ⟨z.1, by simp [mem_inter, mem_neighborFinset, hz, z.2], rfl⟩
    rw [hsum', H.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
  have hsum_D2 : 4 + sD2 + eDM = 12 := by
    have h1 := Finset.sum_congr (s₁ := D2) (s₂ := D2) rfl (fun d hd => hd_split d hd)
    simp only [sum_const, smul_eq_mul, sum_add_distrib, mul_one, hD2_card] at h1
    change 4 + sD2 + eDM = 4 * 3 at h1; omega
  have hsum_M : eDM + sM = 12 := by
    have h1 := Finset.sum_congr (s₁ := M) (s₂ := M) rfl (fun m hm => hm_split m hm)
    simp only [sum_const, smul_eq_mul, sum_add_distrib, hM_card] at h1
    rw [← heDM_eq] at h1; change eDM + sM = 4 * 3 at h1; omega
  have hm_M_le2 : ∀ m ∈ M, (G.neighborFinset m ∩ M).card ≤ 2 := fun m hm => by
    have := hm_split m hm; have := hm_D2_pos m hm; omega
  have hsM_le8 : sM ≤ 8 := by
    calc sM = ∑ m ∈ M, (G.neighborFinset m ∩ M).card := rfl
      _ ≤ ∑ _m ∈ M, 2 := Finset.sum_le_sum hm_M_le2
      _ = 8 := by simp [hM_card]
  have hsD2_lt4 : sD2 < 4 := by
    by_contra hge4
    have hsM_eq8 : sM = 8 := by omega
    have hm_M_eq2 : ∀ m ∈ M, (G.neighborFinset m ∩ M).card = 2 := by
      intro m hm; have hle := hm_M_le2 m hm; by_contra hne
      have hlt : sM < 8 := by
        calc sM = (G.neighborFinset m ∩ M).card + ∑ z ∈ M.erase m, (G.neighborFinset z ∩ M).card :=
              (Finset.add_sum_erase M (fun z => (G.neighborFinset z ∩ M).card) hm).symm
          _ ≤ 1 + ∑ _z ∈ M.erase m, 2 := Nat.add_le_add (by omega) (Finset.sum_le_sum fun z hz => hm_M_le2 z (mem_of_mem_erase hz))
          _ = 7 := by simp [card_erase_of_mem hm, hM_card]
          _ < 8 := by omega
      omega
    -- 2-regular graph on 4 vertices is a C4!
    rcases Finset.card_pos.mp (by omega : 0 < M.card) with ⟨m₁, hm₁M⟩
    rcases Finset.card_eq_two.mp (hm_M_eq2 m₁ hm₁M) with ⟨m₂, m₃, hm₂_ne_m₃, hm₁_nbr⟩
    have hm₂_mem : m₂ ∈ G.neighborFinset m₁ ∩ M := hm₁_nbr ▸ mem_insert_self m₂ {m₃}
    have hm₃_mem : m₃ ∈ G.neighborFinset m₁ ∩ M := hm₁_nbr ▸ mem_insert_of_mem (mem_singleton_self m₃)
    have hm₁₂ : G.Adj m₁ m₂ := (mem_neighborFinset G m₁ m₂).mp (mem_inter.mp hm₂_mem).1
    have hm₁₃ : G.Adj m₁ m₃ := (mem_neighborFinset G m₁ m₃).mp (mem_inter.mp hm₃_mem).1
    have hm₂M : m₂ ∈ M := (mem_inter.mp hm₂_mem).2; have hm₃M : m₃ ∈ M := (mem_inter.mp hm₃_mem).2
    have hrem1 : (((M.erase m₁).erase m₂).erase m₃).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hm₂_ne_m₃.symm, mem_erase.mpr ⟨hm₁₃.ne.symm, hm₃M⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hm₁₂.ne.symm, hm₂M⟩), card_erase_of_mem hm₁M, hM_card]
    rcases Finset.card_eq_one.mp hrem1 with ⟨m₄, hm₄eq⟩
    have hm₄_mem : m₄ ∈ ((M.erase m₁).erase m₂).erase m₃ := hm₄eq ▸ mem_singleton_self m₄
    have hm₄M : m₄ ∈ M := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hm₄_mem))
    have hm₄_ne3 : m₄ ≠ m₃ := (mem_erase.mp hm₄_mem).1
    have hm₄_ne2 : m₄ ≠ m₂ := (mem_erase.mp (mem_erase.mp hm₄_mem).2).1
    have hm₄_ne1 : m₄ ≠ m₁ := (mem_erase.mp (mem_erase.mp (mem_erase.mp hm₄_mem).2).2).1
    have hM_set : M = {m₁, m₂, m₃, m₄} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton, hM_card]
        · simp [hm₄_ne3.symm]
        · simp [hm₂_ne_m₃, hm₄_ne2.symm]
        · simp [hm₁₂.ne, hm₁₃.ne, hm₄_ne1.symm]
    have hm₄_sub : G.neighborFinset m₄ ∩ M ⊆ {m₂, m₃} := by
      intro z hz; have hmz := (mem_neighborFinset G m₄ z).mp (mem_inter.mp hz).1
      have hzM := (mem_inter.mp hz).2; rw [hM_set] at hzM; simp only [mem_insert, mem_singleton] at hzM ⊢
      rcases hzM with h | h | h | h
      · subst z
        have : m₄ ∈ ({m₂, m₃} : Finset V) := hm₁_nbr ▸ mem_inter.mpr ⟨(mem_neighborFinset G m₁ m₄).mpr hmz.symm, hm₄M⟩
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact False.elim (hm₄_ne2 rfl); exact False.elim (hm₄_ne3 rfl)
      · exact Or.inl h
      · exact Or.inr h
      · subst z; exact False.elim (hmz.ne rfl)
    have hm₄_eq23 : G.neighborFinset m₄ ∩ M = {m₂, m₃} :=
      Finset.eq_of_subset_of_card_le hm₄_sub (by rw [card_insert_of_notMem (by simp [hm₂_ne_m₃]), card_singleton, hm_M_eq2 m₄ hm₄M])
    have hm₄₂ : G.Adj m₄ m₂ := (mem_neighborFinset G m₄ m₂).mp (mem_inter.mp (hm₄_eq23 ▸ mem_insert_self m₂ {m₃})).1
    have hm₄₃ : G.Adj m₄ m₃ := (mem_neighborFinset G m₄ m₃).mp (mem_inter.mp (hm₄_eq23 ▸ mem_insert_of_mem (mem_singleton_self m₃))).1
    exact hno4 m₁ m₂ m₄ m₃ hm₁₂ hm₄₂.symm hm₄₃ hm₁₃.symm hm₄_ne1.symm hm₂_ne_m₃
  -- Extract A = {a₁, a₂}, B = {b₁, b₂}
  rcases Finset.card_eq_two.mp hA_card with ⟨a₁, a₂, ha₁_ne_a₂, hA_set⟩
  rcases Finset.card_eq_two.mp hB_card with ⟨b₁, b₂, hb₁_ne_b₂, hB_set⟩
  have ha₁A : a₁ ∈ A := hA_set ▸ mem_insert_self a₁ {a₂}
  have ha₂A : a₂ ∈ A := hA_set ▸ mem_insert_of_mem (mem_singleton_self a₂)
  have hb₁B : b₁ ∈ B := hB_set ▸ mem_insert_self b₁ {b₂}
  have hb₂B : b₂ ∈ B := hB_set ▸ mem_insert_of_mem (mem_singleton_self b₂)
  have hy₁a₁ : G.Adj y₁ a₁ := (mem_neighborFinset G y₁ a₁).mp (mem_of_mem_erase ha₁A)
  have hy₁a₂ : G.Adj y₁ a₂ := (mem_neighborFinset G y₁ a₂).mp (mem_of_mem_erase ha₂A)
  have hy₂b₁ : G.Adj y₂ b₁ := (mem_neighborFinset G y₂ b₁).mp (mem_of_mem_erase hb₁B)
  have hy₂b₂ : G.Adj y₂ b₂ := (mem_neighborFinset G y₂ b₂).mp (mem_of_mem_erase hb₂B)
  have ne_AB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
  -- Since sD2 is even and < 4, sD2 = 0 or sD2 = 2!
  have hsD2_02 : sD2 = 0 ∨ sD2 = 2 := by rcases hsD2_even with ⟨t, ht⟩; change sD2 = t + t at ht; omega
  rcases hsD2_02 with hs0 | hs2
  · -- Case A: sD2 = 0 (no edges in D2, eDM = 8, sM = 4, G[M] is a perfect matching!)
    have hd_M2 : ∀ d ∈ D2, (G.neighborFinset d ∩ M).card = 2 := by
      intro d hd
      have h0 : (G.neighborFinset d ∩ D2).card = 0 := by
        have hle := Finset.single_le_sum (f := fun z => (G.neighborFinset z ∩ D2).card) (fun _ _ => Nat.zero_le _) hd
        change (G.neighborFinset d ∩ D2).card ≤ sD2 at hle; omega
      have := hd_split d hd; omega
    have hm_M1 : ∀ m ∈ M, (G.neighborFinset m ∩ M).card = 1 := by
      intro m hm
      have hAB_sum : (G.neighborFinset m ∩ D2).card = (G.neighborFinset m ∩ A).card + (G.neighborFinset m ∩ B).card := by
        have hdisj : Disjoint (G.neighborFinset m ∩ A) (G.neighborFinset m ∩ B) :=
          Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
        rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left]
      have h1 := hm_A_le1 m hm; have h2 := hm_B_le1 m hm; have h3 := hm_split m hm
      have hge1 : 1 ≤ (G.neighborFinset m ∩ M).card := by omega
      by_contra hne
      have hgt : 4 < sM := by
        calc 4 = 2 + 2 := by omega
          _ < (G.neighborFinset m ∩ M).card + ∑ _z ∈ M.erase m, 1 := by simp [card_erase_of_mem hm, hM_card]; omega
          _ ≤ (G.neighborFinset m ∩ M).card + ∑ z ∈ M.erase m, (G.neighborFinset z ∩ M).card := by
                refine Nat.add_le_add_left (Finset.sum_le_sum fun z hz => ?_) _
                have hzs := hm_split z (mem_of_mem_erase hz)
                have hzd : (G.neighborFinset z ∩ D2).card ≤ 2 := by
                  have hdisj : Disjoint (G.neighborFinset z ∩ A) (G.neighborFinset z ∩ B) :=
                    Finset.disjoint_left.mpr fun w h1 h2 => Finset.disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
                  have : (G.neighborFinset z ∩ D2).card = (G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ B).card := by
                    rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left]
                  have := hm_A_le1 z (mem_of_mem_erase hz); have := hm_B_le1 z (mem_of_mem_erase hz); omega
                omega
          _ = sM := Finset.add_sum_erase M (fun z => (G.neighborFinset z ∩ M).card) hm
      omega
    -- Partition M = {m₁, m₂} (neighbors of a₁) ∪ {m₃, m₄} (neighbors of a₂)
    rcases Finset.card_eq_two.mp (hd_M2 a₁ (mem_union_left B ha₁A)) with ⟨m₁, m₂, hm₁_ne_m₂, ha₁M_eq⟩
    rcases Finset.card_eq_two.mp (hd_M2 a₂ (mem_union_left B ha₂A)) with ⟨m₃, m₄, hm₃_ne_m₄, ha₂M_eq⟩
    have hm₁_in : m₁ ∈ G.neighborFinset a₁ ∩ M := ha₁M_eq ▸ mem_insert_self m₁ {m₂}
    have hm₂_in : m₂ ∈ G.neighborFinset a₁ ∩ M := ha₁M_eq ▸ mem_insert_of_mem (mem_singleton_self m₂)
    have hm₃_in : m₃ ∈ G.neighborFinset a₂ ∩ M := ha₂M_eq ▸ mem_insert_self m₃ {m₄}
    have hm₄_in : m₄ ∈ G.neighborFinset a₂ ∩ M := ha₂M_eq ▸ mem_insert_of_mem (mem_singleton_self m₄)
    have ha₁m₁ : G.Adj a₁ m₁ := (mem_neighborFinset G a₁ m₁).mp (mem_inter.mp hm₁_in).1
    have ha₁m₂ : G.Adj a₁ m₂ := (mem_neighborFinset G a₁ m₂).mp (mem_inter.mp hm₂_in).1
    have ha₂m₃ : G.Adj a₂ m₃ := (mem_neighborFinset G a₂ m₃).mp (mem_inter.mp hm₃_in).1
    have ha₂m₄ : G.Adj a₂ m₄ := (mem_neighborFinset G a₂ m₄).mp (mem_inter.mp hm₄_in).1
    have hm₁M : m₁ ∈ M := (mem_inter.mp hm₁_in).2; have hm₂M : m₂ ∈ M := (mem_inter.mp hm₂_in).2
    have hm₃M : m₃ ∈ M := (mem_inter.mp hm₃_in).2; have hm₄M : m₄ ∈ M := (mem_inter.mp hm₄_in).2
    have uniq_A : ∀ m ∈ M, ∀ x ∈ A, ∀ y ∈ A, G.Adj m x → G.Adj m y → x = y := fun m hm x hx y hy hmx hmy =>
      Finset.card_le_one.mp (hm_A_le1 m hm) x (mem_inter.mpr ⟨(mem_neighborFinset G m x).mpr hmx, hx⟩)
        y (mem_inter.mpr ⟨(mem_neighborFinset G m y).mpr hmy, hy⟩)
    have hm₁_ne_m₃ : m₁ ≠ m₃ := fun h => ha₁_ne_a₂ (uniq_A m₁ hm₁M a₁ ha₁A a₂ ha₂A ha₁m₁.symm (h ▸ ha₂m₃.symm))
    have hm₁_ne_m₄ : m₁ ≠ m₄ := fun h => ha₁_ne_a₂ (uniq_A m₁ hm₁M a₁ ha₁A a₂ ha₂A ha₁m₁.symm (h ▸ ha₂m₄.symm))
    have hm₂_ne_m₃ : m₂ ≠ m₃ := fun h => ha₁_ne_a₂ (uniq_A m₂ hm₂M a₁ ha₁A a₂ ha₂A ha₁m₂.symm (h ▸ ha₂m₃.symm))
    have hm₂_ne_m₄ : m₂ ≠ m₄ := fun h => ha₁_ne_a₂ (uniq_A m₂ hm₂M a₁ ha₁A a₂ ha₂A ha₁m₂.symm (h ▸ ha₂m₄.symm))
    have hM_set : M = {m₁, m₂, m₃, m₄} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton, hM_card]
        · simp [hm₃_ne_m₄]
        · simp [hm₂_ne_m₃, hm₂_ne_m₄]
        · simp [hm₁_ne_m₂, hm₁_ne_m₃, hm₁_ne_m₄]
    -- Every m ∈ M has exactly 1 neighbor in B; furthermore m₁, m₂ have distinct B-neighbors (else C4 with a₁), and m₃, m₄ have distinct B-neighbors!
    have hm_B1 : ∀ m ∈ M, (G.neighborFinset m ∩ B).card = 1 := by
      intro m hm
      have hdisj : Disjoint (G.neighborFinset m ∩ A) (G.neighborFinset m ∩ B) :=
        Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have hsum : (G.neighborFinset m ∩ D2).card = (G.neighborFinset m ∩ A).card + (G.neighborFinset m ∩ B).card := by
        rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left]
      have := hm_split m hm; have := hm_M1 m hm; have := hm_A_le1 m hm; have := hm_B_le1 m hm; omega
    -- WLOG helper: given bA, bB ∈ B with bA ≠ bB, m1 ~ bA, m2 ~ bB, m3 ~ bA, m4 ~ bB -> kill all 3 matchings!
    have kill_e0 : ∀ {p₁ p₂ q₁ q₂ bA bB : V},
        p₁ ∈ M → p₂ ∈ M → q₁ ∈ M → q₂ ∈ M →
        p₁ ≠ p₂ → p₁ ≠ q₁ → p₁ ≠ q₂ → p₂ ≠ q₁ → p₂ ≠ q₂ → q₁ ≠ q₂ →
        M = {p₁, p₂, q₁, q₂} →
        bA ∈ B → bB ∈ B → bA ≠ bB →
        G.Adj a₁ p₁ → G.Adj a₁ p₂ → G.Adj a₂ q₁ → G.Adj a₂ q₂ →
        G.Adj bA p₁ → G.Adj bA q₁ → G.Adj bB p₂ → G.Adj bB q₂ → False := by
      intro p₁ p₂ q₁ q₂ bA bB hp₁M hp₂M hq₁M hq₂M h12 h13 h14 h23 h24 h34 hM4 hbA hbB hbne
        ha1p1 ha1p2 ha2q1 ha2q2 hbAp1 hbAq1 hbBp2 hbBq2
      have hy₂bA : G.Adj y₂ bA := (mem_neighborFinset G y₂ bA).mp (mem_of_mem_erase hbA)
      have hy₂bB : G.Adj y₂ bB := (mem_neighborFinset G y₂ bB).mp (mem_of_mem_erase hbB)
      have ha₁D2 : a₁ ∈ D2 := mem_union_left B ha₁A; have ha₂D2 : a₂ ∈ D2 := mem_union_left B ha₂A
      have hbAD2 : bA ∈ D2 := mem_union_right A hbA; have hbBD2 : bB ∈ D2 := mem_union_right A hbB
      rcases Finset.card_eq_one.mp (hm_M1 p₁ hp₁M) with ⟨z, hz⟩
      have hp₁z : G.Adj p₁ z := (mem_neighborFinset G p₁ z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
      have hzM : z ∈ M := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
      rw [hM4] at hzM; simp only [mem_insert, mem_singleton] at hzM
      rcases hzM with h | h | h | h
      · subst z; exact hp₁z.ne rfl
      · subst z -- p₁ ~ p₂, so q₁ ~ q₂ (since q₁'s unique M-neighbor cannot be p₁ or p₂!)
        rcases Finset.card_eq_one.mp (hm_M1 q₁ hq₁M) with ⟨w, hw⟩
        have hq₁w : G.Adj q₁ w := (mem_neighborFinset G q₁ w).mp (mem_inter.mp (hw ▸ mem_singleton_self w)).1
        have hwM : w ∈ M := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
        have hq₁q₂ : G.Adj q₁ q₂ := by
          rw [hM4] at hwM; simp only [mem_insert, mem_singleton] at hwM
          rcases hwM with hw1 | hw2 | hw3 | hw4
          · subst w
            have : q₁ = p₂ := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨(mem_neighborFinset G p₁ q₁).mpr hq₁w.symm, hq₁M⟩)
            exact False.elim (h23 this.symm)
          · subst w
            have h2 := Finset.card_le_one.mp (hm_M1 p₂ hp₂M).le
              p₁ (mem_inter.mpr ⟨(mem_neighborFinset G p₂ p₁).mpr hp₁z.symm, hp₁M⟩)
              q₁ (mem_inter.mpr ⟨(mem_neighborFinset G p₂ q₁).mpr hq₁w.symm, hq₁M⟩)
            exact False.elim (h13 h2)
          · subst w; exact False.elim (hq₁w.ne rfl)
          · subst w; exact hq₁w
        -- C8: y₁ - a₁ - p₁ - p₂ - bB - q₂ - q₁ - a₂ - y₁
        refine no_c8_of_no_pow2_cycle hno hy₁a₁ ha1p1 hp₁z hbBp2.symm hbBq2 hq₁q₂.symm ha2q1.symm hy₁a₂.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(ne_D2_U a₁ ha₁D2 y₁ hy₁U).symm, (ne_MS p₁ hp₁M y₁ (mem_union_left D2 hy₁U)).symm,
            (ne_MS p₂ hp₂M y₁ (mem_union_left D2 hy₁U)).symm, (ne_D2_U bB hbBD2 y₁ hy₁U).symm,
            (ne_MS q₂ hq₂M y₁ (mem_union_left D2 hy₁U)).symm, (ne_MS q₁ hq₁M y₁ (mem_union_left D2 hy₁U)).symm,
            (ne_D2_U a₂ ha₂D2 y₁ hy₁U).symm⟩,
          ⟨(ne_MS p₁ hp₁M a₁ (mem_union_right _ ha₁D2)).symm, (ne_MS p₂ hp₂M a₁ (mem_union_right _ ha₁D2)).symm,
            ne_AB a₁ ha₁A bB hbB, (ne_MS q₂ hq₂M a₁ (mem_union_right _ ha₁D2)).symm,
            (ne_MS q₁ hq₁M a₁ (mem_union_right _ ha₁D2)).symm, ha₁_ne_a₂⟩,
          ⟨h12, ne_MS p₁ hp₁M bB (mem_union_right _ hbBD2), h14, h13, ne_MS p₁ hp₁M a₂ (mem_union_right _ ha₂D2)⟩,
          ⟨ne_MS p₂ hp₂M bB (mem_union_right _ hbBD2), h24, h23, ne_MS p₂ hp₂M a₂ (mem_union_right _ ha₂D2)⟩,
          ⟨(ne_MS q₂ hq₂M bB (mem_union_right _ hbBD2)).symm, (ne_MS q₁ hq₁M bB (mem_union_right _ hbBD2)).symm,
            (ne_AB a₂ ha₂A bB hbB).symm⟩,
          ⟨h34.symm, ne_MS q₂ hq₂M a₂ (mem_union_right _ ha₂D2)⟩, ne_MS q₁ hq₁M a₂ (mem_union_right _ ha₂D2)⟩
      · subst z -- p₁ ~ q₁, so p₂ ~ q₂!
        rcases Finset.card_eq_one.mp (hm_M1 p₂ hp₂M) with ⟨w, hw⟩
        have hp₂w : G.Adj p₂ w := (mem_neighborFinset G p₂ w).mp (mem_inter.mp (hw ▸ mem_singleton_self w)).1
        have hwM : w ∈ M := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
        have hp₂q₂ : G.Adj p₂ q₂ := by
          rw [hM4] at hwM; simp only [mem_insert, mem_singleton] at hwM
          rcases hwM with hw1 | hw2 | hw3 | hw4
          · subst w
            have : p₂ = q₁ := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨(mem_neighborFinset G p₁ p₂).mpr hp₂w.symm, hp₂M⟩)
            exact False.elim (h23 this)
          · subst w; exact False.elim (hp₂w.ne rfl)
          · subst w
            have h2 := Finset.card_le_one.mp (hm_M1 q₁ hq₁M).le
              p₁ (mem_inter.mpr ⟨(mem_neighborFinset G q₁ p₁).mpr hp₁z.symm, hp₁M⟩)
              p₂ (mem_inter.mpr ⟨(mem_neighborFinset G q₁ p₂).mpr hp₂w.symm, hp₂M⟩)
            exact False.elim (h12 h2)
          · subst w; exact hp₂w
        -- C8: y₂ - bA - p₁ - q₁ - a₂ - q₂ - p₂ - bB - y₂
        refine no_c8_of_no_pow2_cycle hno hy₂bA hbAp1 hp₁z ha2q1.symm ha2q2 hp₂q₂.symm hbBp2.symm hy₂bB.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(ne_D2_U bA hbAD2 y₂ hy₂U).symm, (ne_MS p₁ hp₁M y₂ (mem_union_left D2 hy₂U)).symm,
            (ne_MS q₁ hq₁M y₂ (mem_union_left D2 hy₂U)).symm, (ne_D2_U a₂ ha₂D2 y₂ hy₂U).symm,
            (ne_MS q₂ hq₂M y₂ (mem_union_left D2 hy₂U)).symm, (ne_MS p₂ hp₂M y₂ (mem_union_left D2 hy₂U)).symm,
            (ne_D2_U bB hbBD2 y₂ hy₂U).symm⟩,
          ⟨(ne_MS p₁ hp₁M bA (mem_union_right _ hbAD2)).symm, (ne_MS q₁ hq₁M bA (mem_union_right _ hbAD2)).symm,
            (ne_AB a₂ ha₂A bA hbA).symm, (ne_MS q₂ hq₂M bA (mem_union_right _ hbAD2)).symm,
            (ne_MS p₂ hp₂M bA (mem_union_right _ hbAD2)).symm, hbne⟩,
          ⟨h13, ne_MS p₁ hp₁M a₂ (mem_union_right _ ha₂D2), h14, h12, ne_MS p₁ hp₁M bB (mem_union_right _ hbBD2)⟩,
          ⟨ne_MS q₁ hq₁M a₂ (mem_union_right _ ha₂D2), h34, h23.symm, ne_MS q₁ hq₁M bB (mem_union_right _ hbBD2)⟩,
          ⟨(ne_MS q₂ hq₂M a₂ (mem_union_right _ ha₂D2)).symm, (ne_MS p₂ hp₂M a₂ (mem_union_right _ ha₂D2)).symm,
            ne_AB a₂ ha₂A bB hbB⟩,
          ⟨h24.symm, ne_MS q₂ hq₂M bB (mem_union_right _ hbBD2)⟩, ne_MS p₂ hp₂M bB (mem_union_right _ hbBD2)⟩
      · subst z -- p₁ ~ q₂, so p₂ ~ q₁!
        rcases Finset.card_eq_one.mp (hm_M1 p₂ hp₂M) with ⟨w, hw⟩
        have hp₂w : G.Adj p₂ w := (mem_neighborFinset G p₂ w).mp (mem_inter.mp (hw ▸ mem_singleton_self w)).1
        have hwM : w ∈ M := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
        have hp₂q₁ : G.Adj p₂ q₁ := by
          rw [hM4] at hwM; simp only [mem_insert, mem_singleton] at hwM
          rcases hwM with hw1 | hw2 | hw3 | hw4
          · subst w
            have : p₂ = q₂ := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨(mem_neighborFinset G p₁ p₂).mpr hp₂w.symm, hp₂M⟩)
            exact False.elim (h24 this)
          · subst w; exact False.elim (hp₂w.ne rfl)
          · subst w; exact hp₂w
          · subst w
            have h2 := Finset.card_le_one.mp (hm_M1 q₂ hq₂M).le
              p₁ (mem_inter.mpr ⟨(mem_neighborFinset G q₂ p₁).mpr hp₁z.symm, hp₁M⟩)
              p₂ (mem_inter.mpr ⟨(mem_neighborFinset G q₂ p₂).mpr hp₂w.symm, hp₂M⟩)
            exact False.elim (h12 h2)
        -- C8: y₁ - a₁ - p₁ - q₂ - bB - p₂ - q₁ - a₂ - y₁
        refine no_c8_of_no_pow2_cycle hno hy₁a₁ ha1p1 hp₁z hbBq2.symm hbBp2 hp₂q₁ ha2q1.symm hy₁a₂.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(ne_D2_U a₁ ha₁D2 y₁ hy₁U).symm, (ne_MS p₁ hp₁M y₁ (mem_union_left D2 hy₁U)).symm,
            (ne_MS q₂ hq₂M y₁ (mem_union_left D2 hy₁U)).symm, (ne_D2_U bB hbBD2 y₁ hy₁U).symm,
            (ne_MS p₂ hp₂M y₁ (mem_union_left D2 hy₁U)).symm, (ne_MS q₁ hq₁M y₁ (mem_union_left D2 hy₁U)).symm,
            (ne_D2_U a₂ ha₂D2 y₁ hy₁U).symm⟩,
          ⟨(ne_MS p₁ hp₁M a₁ (mem_union_right _ ha₁D2)).symm, (ne_MS q₂ hq₂M a₁ (mem_union_right _ ha₁D2)).symm,
            ne_AB a₁ ha₁A bB hbB, (ne_MS p₂ hp₂M a₁ (mem_union_right _ ha₁D2)).symm,
            (ne_MS q₁ hq₁M a₁ (mem_union_right _ ha₁D2)).symm, ha₁_ne_a₂⟩,
          ⟨h14, ne_MS p₁ hp₁M bB (mem_union_right _ hbBD2), h12, h13, ne_MS p₁ hp₁M a₂ (mem_union_right _ ha₂D2)⟩,
          ⟨ne_MS q₂ hq₂M bB (mem_union_right _ hbBD2), h24.symm, h34.symm, ne_MS q₂ hq₂M a₂ (mem_union_right _ ha₂D2)⟩,
          ⟨(ne_MS p₂ hp₂M bB (mem_union_right _ hbBD2)).symm, (ne_MS q₁ hq₁M bB (mem_union_right _ hbBD2)).symm,
            (ne_AB a₂ ha₂A bB hbB).symm⟩,
          ⟨h23, ne_MS p₂ hp₂M a₂ (mem_union_right _ ha₂D2)⟩, ne_MS q₁ hq₁M a₂ (mem_union_right _ ha₂D2)⟩
    -- Extract the unique B-neighbors of m₁, m₂, m₃, m₄ and dispatch to kill_e0
    rcases Finset.card_eq_one.mp (hm_B1 m₁ hm₁M) with ⟨bm1, hbm1⟩
    rcases Finset.card_eq_one.mp (hm_B1 m₂ hm₂M) with ⟨bm2, hbm2⟩
    rcases Finset.card_eq_one.mp (hm_B1 m₃ hm₃M) with ⟨bm3, hbm3⟩
    rcases Finset.card_eq_one.mp (hm_B1 m₄ hm₄M) with ⟨bm4, hbm4⟩
    have hm₁b : G.Adj m₁ bm1 := (mem_neighborFinset G m₁ bm1).mp (mem_inter.mp (hbm1 ▸ mem_singleton_self bm1)).1
    have hm₂b : G.Adj m₂ bm2 := (mem_neighborFinset G m₂ bm2).mp (mem_inter.mp (hbm2 ▸ mem_singleton_self bm2)).1
    have hm₃b : G.Adj m₃ bm3 := (mem_neighborFinset G m₃ bm3).mp (mem_inter.mp (hbm3 ▸ mem_singleton_self bm3)).1
    have hm₄b : G.Adj m₄ bm4 := (mem_neighborFinset G m₄ bm4).mp (mem_inter.mp (hbm4 ▸ mem_singleton_self bm4)).1
    have hbm1B : bm1 ∈ B := (mem_inter.mp (hbm1 ▸ mem_singleton_self bm1)).2
    have hbm2B : bm2 ∈ B := (mem_inter.mp (hbm2 ▸ mem_singleton_self bm2)).2
    have hbm3B : bm3 ∈ B := (mem_inter.mp (hbm3 ▸ mem_singleton_self bm3)).2
    have hbm4B : bm4 ∈ B := (mem_inter.mp (hbm4 ▸ mem_singleton_self bm4)).2
    have h12b : bm1 ≠ bm2 := fun h => hno4 a₁ m₁ bm1 m₂ ha₁m₁ hm₁b (h ▸ hm₂b.symm) ha₁m₂.symm (ne_AB a₁ ha₁A bm1 hbm1B) hm₁_ne_m₂
    have h34b : bm3 ≠ bm4 := fun h => hno4 a₂ m₃ bm3 m₄ ha₂m₃ hm₃b (h ▸ hm₄b.symm) ha₂m₄.symm (ne_AB a₂ ha₂A bm3 hbm3B) hm₃_ne_m₄
    have hB_pair : B = {bm1, bm2} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [h12b]), card_singleton, hB_card]
    have hbm3_in : bm3 = bm1 ∨ bm3 = bm2 := by
      have := hB_pair ▸ hbm3B; simp only [mem_insert, mem_singleton] at this; exact this
    have hbm4_in : bm4 = bm1 ∨ bm4 = bm2 := by
      have := hB_pair ▸ hbm4B; simp only [mem_insert, mem_singleton] at this; exact this
    rcases hbm3_in with h3 | h3
    · have h4 : bm4 = bm2 := by rcases hbm4_in with h4 | h4; exact False.elim (h34b (h3.trans h4.symm)); exact h4
      exact kill_e0 hm₁M hm₂M hm₃M hm₄M hm₁_ne_m₂ hm₁_ne_m₃ hm₁_ne_m₄ hm₂_ne_m₃ hm₂_ne_m₄ hm₃_ne_m₄ hM_set
        hbm1B hbm2B h12b ha₁m₁ ha₁m₂ ha₂m₃ ha₂m₄ hm₁b.symm (h3 ▸ hm₃b.symm) hm₂b.symm (h4 ▸ hm₄b.symm)
    · have h4 : bm4 = bm1 := by rcases hbm4_in with h4 | h4; exact h4; exact False.elim (h34b (h3.trans h4.symm))
      have hM_swap : M = {m₁, m₂, m₄, m₃} := by rw [hM_set]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      exact kill_e0 hm₁M hm₂M hm₄M hm₃M hm₁_ne_m₂ hm₁_ne_m₄ hm₁_ne_m₃ hm₂_ne_m₄ hm₂_ne_m₃ hm₃_ne_m₄.symm hM_swap
        hbm1B hbm2B h12b ha₁m₁ ha₁m₂ ha₂m₄ ha₂m₃ hm₁b.symm (h4 ▸ hm₄b.symm) hm₂b.symm (h3 ▸ hm₃b.symm)
  · -- Case B: sD2 = 2 (unique edge inside D2, eDM = 6, sM = 6)
    have hex_edge : ∃ d₁ ∈ D2, ∃ d₂ ∈ D2, G.Adj d₁ d₂ := by
      by_contra h; push Not at h
      have h0 : sD2 = 0 := Finset.sum_eq_zero fun d hd => by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
        exact h d hd z (mem_inter.mp hz).2 ((mem_neighborFinset G d z).mp (mem_inter.mp hz).1)
      omega
    rcases hex_edge with ⟨d₁, hd₁D2, d₂, hd₂D2, hd₁₂⟩
    -- Helper for Subcase B1: internal edge inside A (or symmetrically inside B!)
    have kill_B1 : ∀ {yA yB : V} {AA BB : Finset V} {p₁ p₂ q₁ q₂ : V},
        yA ∈ D1 → yB ∈ D1 → yA ≠ yB →
        AA = (G.neighborFinset yA).erase r → BB = (G.neighborFinset yB).erase r →
        AA ∪ BB = D2 → Disjoint AA BB →
        AA = {p₁, p₂} → p₁ ≠ p₂ → BB = {q₁, q₂} → q₁ ≠ q₂ →
        G.Adj p₁ p₂ → False := by
      intro yA yB AA BB p₁ p₂ q₁ q₂ hyA hyB hyne hAA hBB hABu hABd hAA2 hpne hBB2 hqne hp12
      have hp₁AA : p₁ ∈ AA := hAA2 ▸ mem_insert_self p₁ {p₂}
      have hp₂AA : p₂ ∈ AA := hAA2 ▸ mem_insert_of_mem (mem_singleton_self p₂)
      have hq₁BB : q₁ ∈ BB := hBB2 ▸ mem_insert_self q₁ {q₂}
      have hq₂BB : q₂ ∈ BB := hBB2 ▸ mem_insert_of_mem (mem_singleton_self q₂)
      have hp₁D2 : p₁ ∈ D2 := hABu ▸ mem_union_left BB hp₁AA
      have hp₂D2 : p₂ ∈ D2 := hABu ▸ mem_union_left BB hp₂AA
      have hq₁D2 : q₁ ∈ D2 := hABu ▸ mem_union_right AA hq₁BB
      have hq₂D2 : q₂ ∈ D2 := hABu ▸ mem_union_right AA hq₂BB
      have hyAp₁ : G.Adj yA p₁ := (mem_neighborFinset G yA p₁).mp (mem_of_mem_erase (hAA ▸ hp₁AA))
      have hyAp₂ : G.Adj yA p₂ := (mem_neighborFinset G yA p₂).mp (mem_of_mem_erase (hAA ▸ hp₂AA))
      have hyBq₁ : G.Adj yB q₁ := (mem_neighborFinset G yB q₁).mp (mem_of_mem_erase (hBB ▸ hq₁BB))
      have hyBq₂ : G.Adj yB q₂ := (mem_neighborFinset G yB q₂).mp (mem_of_mem_erase (hBB ▸ hq₂BB))
      have hyAU : yA ∈ insert r D1 := mem_insert_of_mem hyA
      have hyBU : yB ∈ insert r D1 := mem_insert_of_mem hyB
      have ne_AABB : ∀ a ∈ AA, ∀ b ∈ BB, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hABd ha (h ▸ hb)
      -- Since sD2 = 2 and p₁ ~ p₂ already contributes 1 + 1 = 2, p₁, p₂ have deg_D2 = 1 and q₁, q₂ have deg_D2 = 0!
      have hD2_set : D2 = {p₁, p₂, q₁, q₂} := by rw [← hABu, hAA2, hBB2, Finset.insert_union, Finset.singleton_union]
      have hsD2_expand : sD2 = (G.neighborFinset p₁ ∩ D2).card + (G.neighborFinset p₂ ∩ D2).card +
          (G.neighborFinset q₁ ∩ D2).card + (G.neighborFinset q₂ ∩ D2).card := by
        change ∑ d ∈ D2, (G.neighborFinset d ∩ D2).card = _
        rw [hD2_set, sum_insert, sum_insert, sum_insert, sum_singleton]
        · omega
        · simp [hqne]
        · simp [ne_AABB p₂ hp₂AA q₁ hq₁BB, ne_AABB p₂ hp₂AA q₂ hq₂BB]
        · simp [hpne, ne_AABB p₁ hp₁AA q₁ hq₁BB, ne_AABB p₁ hp₁AA q₂ hq₂BB]
      have hp1_D2_ge : 1 ≤ (G.neighborFinset p₁ ∩ D2).card :=
        Finset.card_pos.mpr ⟨p₂, mem_inter.mpr ⟨(mem_neighborFinset G p₁ p₂).mpr hp12, hp₂D2⟩⟩
      have hp2_D2_ge : 1 ≤ (G.neighborFinset p₂ ∩ D2).card :=
        Finset.card_pos.mpr ⟨p₁, mem_inter.mpr ⟨(mem_neighborFinset G p₂ p₁).mpr hp12.symm, hp₁D2⟩⟩
      have hp1_M1 : (G.neighborFinset p₁ ∩ M).card = 1 := by have := hd_split p₁ hp₁D2; omega
      have hp2_M1 : (G.neighborFinset p₂ ∩ M).card = 1 := by have := hd_split p₂ hp₂D2; omega
      have hq1_M2 : (G.neighborFinset q₁ ∩ M).card = 2 := by have := hd_split q₁ hq₁D2; omega
      have hq2_M2 : (G.neighborFinset q₂ ∩ M).card = 2 := by have := hd_split q₂ hq₂D2; omega
      rcases Finset.card_eq_one.mp hp1_M1 with ⟨m₁, hm₁eq⟩
      rcases Finset.card_eq_one.mp hp2_M1 with ⟨m₂, hm₂eq⟩
      have hp₁m₁ : G.Adj p₁ m₁ := (mem_neighborFinset G p₁ m₁).mp (mem_inter.mp (hm₁eq ▸ mem_singleton_self m₁)).1
      have hp₂m₂ : G.Adj p₂ m₂ := (mem_neighborFinset G p₂ m₂).mp (mem_inter.mp (hm₂eq ▸ mem_singleton_self m₂)).1
      have hm₁M : m₁ ∈ M := (mem_inter.mp (hm₁eq ▸ mem_singleton_self m₁)).2
      have hm₂M : m₂ ∈ M := (mem_inter.mp (hm₂eq ▸ mem_singleton_self m₂)).2
      have hm₁_ne_m₂ : m₁ ≠ m₂ := fun h => hno4 yA p₁ m₁ p₂ hyAp₁ hp₁m₁ (h ▸ hp₂m₂.symm) hyAp₂.symm
        (ne_MS m₁ hm₁M yA (mem_union_left D2 hyAU)).symm hpne
      -- Each m ∈ M has ≤ 1 neighbor in BB (else C4 with yB) and ∑_{q ∈ BB} |N(q)∩M| = 4 -> every m ∈ M has EXACTLY 1 neighbor in BB!
      have hm_BB_le1 : ∀ m ∈ M, (G.neighborFinset m ∩ BB).card ≤ 1 := by
        intro m hm; rw [Finset.card_le_one]; intro z1 h1 z2 h2; by_contra hne
        exact hno4 yB z1 m z2 ((mem_neighborFinset G yB z1).mp (mem_of_mem_erase (hBB ▸ (mem_inter.mp h1).2)))
          ((mem_neighborFinset G m z1).mp (mem_inter.mp h1).1).symm
          ((mem_neighborFinset G m z2).mp (mem_inter.mp h2).1)
          ((mem_neighborFinset G yB z2).mp (mem_of_mem_erase (hBB ▸ (mem_inter.mp h2).2))).symm
          (ne_MS m hm yB (mem_union_left D2 hyBU)).symm hne
      have hBB_sum4 : ∑ m ∈ M, (G.neighborFinset m ∩ BB).card = 4 := by
        have hL : ∑ q ∈ BB, (G.neighborFinset q ∩ M).card = 4 := by
          rw [hBB2, sum_insert (by simp [hqne]), sum_singleton, hq1_M2, hq2_M2]
        have hswap : ∑ q ∈ BB, (G.neighborFinset q ∩ M).card = ∑ m ∈ M, (G.neighborFinset m ∩ BB).card := by
          have h1 : ∑ q ∈ BB, (G.neighborFinset q ∩ M).card = ∑ q ∈ BB, ∑ m ∈ M, if G.Adj q m then 1 else 0 :=
            Finset.sum_congr rfl fun q _ => by rw [← Finset.card_filter]; congr 1; ext m; simp [mem_inter, mem_neighborFinset, and_comm]
          have h2 : ∑ m ∈ M, (G.neighborFinset m ∩ BB).card = ∑ m ∈ M, ∑ q ∈ BB, if G.Adj q m then 1 else 0 :=
            Finset.sum_congr rfl fun m _ => by rw [← Finset.card_filter]; congr 1; ext q; simp [mem_inter, mem_neighborFinset, and_comm, adj_comm]
          rw [h1, Finset.sum_comm, ← h2]
        omega
      have hm_BB1 : ∀ m ∈ M, (G.neighborFinset m ∩ BB).card = 1 := by
        intro m hm; have hle := hm_BB_le1 m hm; by_contra hne
        have hlt : ∑ z ∈ M, (G.neighborFinset z ∩ BB).card < 4 := by
          calc ∑ z ∈ M, (G.neighborFinset z ∩ BB).card
              = (G.neighborFinset m ∩ BB).card + ∑ z ∈ M.erase m, (G.neighborFinset z ∩ BB).card :=
                (Finset.add_sum_erase M (fun z => (G.neighborFinset z ∩ BB).card) hm).symm
            _ ≤ 0 + ∑ _z ∈ M.erase m, 1 := Nat.add_le_add (by omega) (Finset.sum_le_sum fun z hz => hm_BB_le1 z (mem_of_mem_erase hz))
            _ = 3 := by simp [card_erase_of_mem hm, hM_card]
            _ < 4 := by omega
        omega
      rcases Finset.card_eq_one.mp (hm_BB1 m₁ hm₁M) with ⟨bm1, hbm1⟩
      rcases Finset.card_eq_one.mp (hm_BB1 m₂ hm₂M) with ⟨bm2, hbm2⟩
      have hm₁b : G.Adj m₁ bm1 := (mem_neighborFinset G m₁ bm1).mp (mem_inter.mp (hbm1 ▸ mem_singleton_self bm1)).1
      have hm₂b : G.Adj m₂ bm2 := (mem_neighborFinset G m₂ bm2).mp (mem_inter.mp (hbm2 ▸ mem_singleton_self bm2)).1
      have hbm1BB : bm1 ∈ BB := (mem_inter.mp (hbm1 ▸ mem_singleton_self bm1)).2
      have hbm2BB : bm2 ∈ BB := (mem_inter.mp (hbm2 ▸ mem_singleton_self bm2)).2
      have hyBbm1 : G.Adj yB bm1 := (mem_neighborFinset G yB bm1).mp (mem_of_mem_erase (hBB ▸ hbm1BB))
      have hyBbm2 : G.Adj yB bm2 := (mem_neighborFinset G yB bm2).mp (mem_of_mem_erase (hBB ▸ hbm2BB))
      have hbm1D2 : bm1 ∈ D2 := hABu ▸ mem_union_right AA hbm1BB
      have hbm2D2 : bm2 ∈ D2 := hABu ▸ mem_union_right AA hbm2BB
      by_cases h12b : bm1 = bm2
      · subst bm2
        -- Same B-neighbor bm1! Pick the other vertex bO ∈ BB  {bm1}; both m₃, m₄ ∈ M  {m₁, m₂} connect to bO!
        have hremM : ((M.erase m₁).erase m₂).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hm₁_ne_m₂.symm, hm₂M⟩), card_erase_of_mem hm₁M, hM_card]
        rcases Finset.card_eq_two.mp hremM with ⟨m₃, m₄, hm₃_ne_m₄, hm₃₄eq⟩
        have hm₃_mem : m₃ ∈ (M.erase m₁).erase m₂ := hm₃₄eq ▸ mem_insert_self m₃ {m₄}
        have hm₄_mem : m₄ ∈ (M.erase m₁).erase m₂ := hm₃₄eq ▸ mem_insert_of_mem (mem_singleton_self m₄)
        have hm₃M : m₃ ∈ M := mem_of_mem_erase (mem_of_mem_erase hm₃_mem)
        have hm₄M : m₄ ∈ M := mem_of_mem_erase (mem_of_mem_erase hm₄_mem)
        have hm₃_ne2 : m₃ ≠ m₂ := (mem_erase.mp hm₃_mem).1
        have hm₃_ne1 : m₃ ≠ m₁ := (mem_erase.mp (mem_erase.mp hm₃_mem).2).1
        have hm₄_ne2 : m₄ ≠ m₂ := (mem_erase.mp hm₄_mem).1
        have hm₄_ne1 : m₄ ≠ m₁ := (mem_erase.mp (mem_erase.mp hm₄_mem).2).1
        have hM_set : M = {m₁, m₂, m₃, m₄} := by
          symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
          · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton, hM_card]
            · simp [hm₃_ne_m₄]
            · simp [hm₃_ne2.symm, hm₄_ne2.symm]
            · simp [hm₁_ne_m₂, hm₃_ne1.symm, hm₄_ne1.symm]
        -- m₁ has 1 neighbor in AA (p₁) and 1 in BB (bm1) -> deg_M(m₁) = 1! And m₁ ≁ m₂ (else triangle? Wait: if m₁ ~ m₂, C4? No, triangle bm1-m₁-m₂! Wait: can m₁ ~ m₂? If m₁ ~ m₂, m₃ and m₄ have deg_M = 2 inside {m₃, m₄}, IMPOSSIBLE!)
        have hm₁_M1 : (G.neighborFinset m₁ ∩ M).card = 1 := by
          have hdisj : Disjoint (G.neighborFinset m₁ ∩ AA) (G.neighborFinset m₁ ∩ BB) :=
            Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hABd (mem_inter.mp h1).2 (mem_inter.mp h2).2
          have hsum : (G.neighborFinset m₁ ∩ D2).card = (G.neighborFinset m₁ ∩ AA).card + (G.neighborFinset m₁ ∩ BB).card := by
            rw [← hABu, inter_union_distrib_left, card_union_of_disjoint hdisj]
          have hp1_in : 1 ≤ (G.neighborFinset m₁ ∩ AA).card :=
            Finset.card_pos.mpr ⟨p₁, mem_inter.mpr ⟨(mem_neighborFinset G m₁ p₁).mpr hp₁m₁.symm, hp₁AA⟩⟩
          have hAA_le : (G.neighborFinset m₁ ∩ AA).card ≤ 1 := by
            rw [Finset.card_le_one]; intro z1 h1 z2 h2; by_contra hne
            exact hno4 yA z1 m₁ z2 ((mem_neighborFinset G yA z1).mp (mem_of_mem_erase (hAA ▸ (mem_inter.mp h1).2)))
              ((mem_neighborFinset G m₁ z1).mp (mem_inter.mp h1).1).symm
              ((mem_neighborFinset G m₁ z2).mp (mem_inter.mp h2).1)
              ((mem_neighborFinset G yA z2).mp (mem_of_mem_erase (hAA ▸ (mem_inter.mp h2).2))).symm
              (ne_MS m₁ hm₁M yA (mem_union_left D2 hyAU)).symm hne
          have := hm_split m₁ hm₁M; have := hm_BB1 m₁ hm₁M; omega
        have hm₃_M2 : (G.neighborFinset m₃ ∩ M).card = 2 := by
          have hdisj : Disjoint (G.neighborFinset m₃ ∩ AA) (G.neighborFinset m₃ ∩ BB) :=
            Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hABd (mem_inter.mp h1).2 (mem_inter.mp h2).2
          have hsum : (G.neighborFinset m₃ ∩ D2).card = (G.neighborFinset m₃ ∩ AA).card + (G.neighborFinset m₃ ∩ BB).card := by
            rw [← hABu, inter_union_distrib_left, card_union_of_disjoint hdisj]
          have hAA0 : (G.neighborFinset m₃ ∩ AA).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
            have hzAA := (mem_inter.mp hz).2; have hmz := (mem_neighborFinset G m₃ z).mp (mem_inter.mp hz).1
            rw [hAA2] at hzAA; simp only [mem_insert, mem_singleton] at hzAA
            rcases hzAA with hza | hzb <;> subst z
            · exact hm₃_ne1 (mem_singleton.mp (hm₁eq ▸ mem_inter.mpr ⟨(mem_neighborFinset G p₁ m₃).mpr hmz.symm, hm₃M⟩))
            · exact hm₃_ne2 (mem_singleton.mp (hm₂eq ▸ mem_inter.mpr ⟨(mem_neighborFinset G p₂ m₃).mpr hmz.symm, hm₃M⟩))
          have := hm_split m₃ hm₃M; have := hm_BB1 m₃ hm₃M; omega
        have hm₂_M1 : (G.neighborFinset m₂ ∩ M).card = 1 := by
          have hdisj : Disjoint (G.neighborFinset m₂ ∩ AA) (G.neighborFinset m₂ ∩ BB) :=
            Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hABd (mem_inter.mp h1).2 (mem_inter.mp h2).2
          have hsum : (G.neighborFinset m₂ ∩ D2).card = (G.neighborFinset m₂ ∩ AA).card + (G.neighborFinset m₂ ∩ BB).card := by
            rw [← hABu, inter_union_distrib_left, card_union_of_disjoint hdisj]
          have hp2_in : 1 ≤ (G.neighborFinset m₂ ∩ AA).card :=
            Finset.card_pos.mpr ⟨p₂, mem_inter.mpr ⟨(mem_neighborFinset G m₂ p₂).mpr hp₂m₂.symm, hp₂AA⟩⟩
          have hAA_le : (G.neighborFinset m₂ ∩ AA).card ≤ 1 := by
            rw [Finset.card_le_one]; intro z1 h1 z2 h2; by_contra hne
            exact hno4 yA z1 m₂ z2 ((mem_neighborFinset G yA z1).mp (mem_of_mem_erase (hAA ▸ (mem_inter.mp h1).2)))
              ((mem_neighborFinset G m₂ z1).mp (mem_inter.mp h1).1).symm
              ((mem_neighborFinset G m₂ z2).mp (mem_inter.mp h2).1)
              ((mem_neighborFinset G yA z2).mp (mem_of_mem_erase (hAA ▸ (mem_inter.mp h2).2))).symm
              (ne_MS m₂ hm₂M yA (mem_union_left D2 hyAU)).symm hne
          have := hm_split m₂ hm₂M; have := hm_BB1 m₂ hm₂M; omega
        -- m₁ cannot be adj to m₂ (else m₃ has ≤ 1 neighbor in M, namely m₄!)
        rcases Finset.card_eq_one.mp hm₁_M1 with ⟨mz, hmz_eq⟩
        have hm₁z : G.Adj m₁ mz := (mem_neighborFinset G m₁ mz).mp (mem_inter.mp (hmz_eq ▸ mem_singleton_self mz)).1
        have hmzM : mz ∈ M := (mem_inter.mp (hmz_eq ▸ mem_singleton_self mz)).2
        have hmz_ne1 : mz ≠ m₁ := hm₁z.ne.symm
        have hmz_ne2 : mz ≠ m₂ := by
          intro h; subst mz
          have hsub3 : G.neighborFinset m₃ ∩ M ⊆ {m₄} := by
            intro w hw; have hmw := (mem_neighborFinset G m₃ w).mp (mem_inter.mp hw).1
            have hwM := (mem_inter.mp hw).2; rw [hM_set] at hwM; simp only [mem_insert, mem_singleton] at hwM ⊢
            rcases hwM with hw1 | hw2 | hw3 | hw4
            · subst w
              exact False.elim (hm₃_ne2 (mem_singleton.mp (hmz_eq ▸ mem_inter.mpr ⟨(mem_neighborFinset G m₁ m₃).mpr hmw.symm, hm₃M⟩)))
            · subst w
              have := Finset.card_le_one.mp hm₂_M1.le
                m₁ (mem_inter.mpr ⟨(mem_neighborFinset G m₂ m₁).mpr hm₁z.symm, hm₁M⟩)
                m₃ (mem_inter.mpr ⟨(mem_neighborFinset G m₂ m₃).mpr hmw.symm, hm₃M⟩)
              exact False.elim (hm₃_ne1 this.symm)
            · subst w; exact False.elim (hmw.ne rfl)
            · exact hw4
          have := card_le_card hsub3; rw [hm₃_M2, card_singleton] at this; omega
        -- So mz ∈ {m₃, m₄}! Its unique B-neighbor bO cannot be bm1 (since bm1 already has 2 M-neighbors m₁, m₂!)
        rcases Finset.card_eq_one.mp (hm_BB1 mz hmzM) with ⟨bO, hbO⟩
        have hmzbO : G.Adj mz bO := (mem_neighborFinset G mz bO).mp (mem_inter.mp (hbO ▸ mem_singleton_self bO)).1
        have hbOBB : bO ∈ BB := (mem_inter.mp (hbO ▸ mem_singleton_self bO)).2
        have hbOD2 : bO ∈ D2 := hABu ▸ mem_union_right AA hbOBB
        have hyBbO : G.Adj yB bO := (mem_neighborFinset G yB bO).mp (mem_of_mem_erase (hBB ▸ hbOBB))
        have hbO_ne_bm1 : bO ≠ bm1 := by
          intro h; subst bO
          have hbm1_M2 : (G.neighborFinset bm1 ∩ M).card = 2 := by
            rw [hBB2] at hbm1BB; simp only [mem_insert, mem_singleton] at hbm1BB
            rcases hbm1BB with rfl | rfl <;> assumption
          have hsub : ({m₁, m₂, mz} : Finset V) ⊆ G.neighborFinset bm1 ∩ M := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw1 | hw2 | hw3 <;> subst w
            · exact mem_inter.mpr ⟨(mem_neighborFinset G bm1 m₁).mpr hm₁b.symm, hm₁M⟩
            · exact mem_inter.mpr ⟨(mem_neighborFinset G bm1 m₂).mpr hm₂b.symm, hm₂M⟩
            · exact mem_inter.mpr ⟨(mem_neighborFinset G bm1 mz).mpr hmzbO.symm, hmzM⟩
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hm₁_ne_m₂, hmz_ne1.symm]),
              card_insert_of_notMem (by simp [hmz_ne2.symm]), card_singleton, hbm1_M2] at hc; omega
        -- C8: p₂ - p₁ - m₁ - mz - bO - yB - bm1 - m₂ - p₂!
        refine no_c8_of_no_pow2_cycle hno hp12.symm hp₁m₁ hm₁z hmzbO hyBbO.symm hyBbm1 hm₂b.symm hp₂m₂.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hpne.symm, (ne_MS m₁ hm₁M p₂ (mem_union_right _ hp₂D2)).symm, (ne_MS mz hmzM p₂ (mem_union_right _ hp₂D2)).symm,
            ne_AABB p₂ hp₂AA bO hbOBB, ne_D2_U p₂ hp₂D2 yB hyBU, ne_AABB p₂ hp₂AA bm1 hbm1BB,
            (ne_MS m₂ hm₂M p₂ (mem_union_right _ hp₂D2)).symm⟩,
          ⟨(ne_MS m₁ hm₁M p₁ (mem_union_right _ hp₁D2)).symm, (ne_MS mz hmzM p₁ (mem_union_right _ hp₁D2)).symm,
            ne_AABB p₁ hp₁AA bO hbOBB, ne_D2_U p₁ hp₁D2 yB hyBU, ne_AABB p₁ hp₁AA bm1 hbm1BB,
            (ne_MS m₂ hm₂M p₁ (mem_union_right _ hp₁D2)).symm⟩,
          ⟨hmz_ne1.symm, ne_MS m₁ hm₁M bO (mem_union_right _ hbOD2), ne_MS m₁ hm₁M yB (mem_union_left D2 hyBU),
            ne_MS m₁ hm₁M bm1 (mem_union_right _ hbm1D2), hm₁_ne_m₂⟩,
          ⟨ne_MS mz hmzM bO (mem_union_right _ hbOD2), ne_MS mz hmzM yB (mem_union_left D2 hyBU),
            ne_MS mz hmzM bm1 (mem_union_right _ hbm1D2), hmz_ne2⟩,
          ⟨ne_D2_U bO hbOD2 yB hyBU, hbO_ne_bm1, (ne_MS m₂ hm₂M bO (mem_union_right _ hbOD2)).symm⟩,
          ⟨(ne_D2_U bm1 hbm1D2 yB hyBU).symm, (ne_MS m₂ hm₂M yB (mem_union_left D2 hyBU)).symm⟩,
          (ne_MS m₂ hm₂M bm1 (mem_union_right _ hbm1D2)).symm⟩
      · -- Different B-neighbors bm1 ≠ bm2 -> immediate C8: yA - p₁ - m₁ - bm1 - yB - bm2 - m₂ - p₂ - yA!
        refine no_c8_of_no_pow2_cycle hno hyAp₁ hp₁m₁ hm₁b hyBbm1.symm hyBbm2 hm₂b.symm hp₂m₂.symm hyAp₂.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(ne_D2_U p₁ hp₁D2 yA hyAU).symm, (ne_MS m₁ hm₁M yA (mem_union_left D2 hyAU)).symm,
            (ne_D2_U bm1 hbm1D2 yA hyAU).symm, hyne, (ne_D2_U bm2 hbm2D2 yA hyAU).symm,
            (ne_MS m₂ hm₂M yA (mem_union_left D2 hyAU)).symm, (ne_D2_U p₂ hp₂D2 yA hyAU).symm⟩,
          ⟨(ne_MS m₁ hm₁M p₁ (mem_union_right _ hp₁D2)).symm, ne_AABB p₁ hp₁AA bm1 hbm1BB,
            ne_D2_U p₁ hp₁D2 yB hyBU, ne_AABB p₁ hp₁AA bm2 hbm2BB,
            (ne_MS m₂ hm₂M p₁ (mem_union_right _ hp₁D2)).symm, hpne⟩,
          ⟨ne_MS m₁ hm₁M bm1 (mem_union_right _ hbm1D2), ne_MS m₁ hm₁M yB (mem_union_left D2 hyBU),
            ne_MS m₁ hm₁M bm2 (mem_union_right _ hbm2D2), hm₁_ne_m₂, ne_MS m₁ hm₁M p₂ (mem_union_right _ hp₂D2)⟩,
          ⟨ne_D2_U bm1 hbm1D2 yB hyBU, h12b, (ne_MS m₂ hm₂M bm1 (mem_union_right _ hbm1D2)).symm,
            (ne_AABB p₂ hp₂AA bm1 hbm1BB).symm⟩,
          ⟨(ne_D2_U bm2 hbm2D2 yB hyBU).symm, (ne_MS m₂ hm₂M yB (mem_union_left D2 hyBU)).symm,
            (ne_D2_U p₂ hp₂D2 yB hyBU).symm⟩,
          ⟨(ne_MS m₂ hm₂M bm2 (mem_union_right _ hbm2D2)).symm, (ne_AABB p₂ hp₂AA bm2 hbm2BB).symm⟩,
          ne_MS m₂ hm₂M p₂ (mem_union_right _ hp₂D2)⟩
    -- Helper for Subcase B2: cross edge between A and B (p₁ ~ q₁ where A = {p₁, p₂}, B = {q₁, q₂})
    have kill_B2 : ∀ {p₁ p₂ q₁ q₂ : V},
        A = {p₁, p₂} → p₁ ≠ p₂ → B = {q₁, q₂} → q₁ ≠ q₂ → G.Adj p₁ q₁ → False := by
      intro p₁ p₂ q₁ q₂ hAA2 hpne hBB2 hqne hp1q1
      have hp₁A : p₁ ∈ A := hAA2 ▸ mem_insert_self p₁ {p₂}
      have hp₂A : p₂ ∈ A := hAA2 ▸ mem_insert_of_mem (mem_singleton_self p₂)
      have hq₁B : q₁ ∈ B := hBB2 ▸ mem_insert_self q₁ {q₂}
      have hq₂B : q₂ ∈ B := hBB2 ▸ mem_insert_of_mem (mem_singleton_self q₂)
      have hp₁D2 : p₁ ∈ D2 := mem_union_left B hp₁A
      have hp₂D2 : p₂ ∈ D2 := mem_union_left B hp₂A
      have hq₁D2 : q₁ ∈ D2 := mem_union_right A hq₁B
      have hq₂D2 : q₂ ∈ D2 := mem_union_right A hq₂B
      have hy₁p₁ : G.Adj y₁ p₁ := (mem_neighborFinset G y₁ p₁).mp (mem_of_mem_erase hp₁A)
      have hy₁p₂ : G.Adj y₁ p₂ := (mem_neighborFinset G y₁ p₂).mp (mem_of_mem_erase hp₂A)
      have hy₂q₁ : G.Adj y₂ q₁ := (mem_neighborFinset G y₂ q₁).mp (mem_of_mem_erase hq₁B)
      have hy₂q₂ : G.Adj y₂ q₂ := (mem_neighborFinset G y₂ q₂).mp (mem_of_mem_erase hq₂B)
      have hD2_set : D2 = {p₁, p₂, q₁, q₂} := by
        change A ∪ B = _; rw [hAA2, hBB2, Finset.insert_union, Finset.singleton_union]
      have hsD2_expand : sD2 = (G.neighborFinset p₁ ∩ D2).card + (G.neighborFinset p₂ ∩ D2).card +
          (G.neighborFinset q₁ ∩ D2).card + (G.neighborFinset q₂ ∩ D2).card := by
        change ∑ d ∈ D2, (G.neighborFinset d ∩ D2).card = _
        rw [hD2_set, sum_insert, sum_insert, sum_insert, sum_singleton]
        · omega
        · simp [hqne]
        · simp [ne_AB p₂ hp₂A q₁ hq₁B, ne_AB p₂ hp₂A q₂ hq₂B]
        · simp [hpne, ne_AB p₁ hp₁A q₁ hq₁B, ne_AB p₁ hp₁A q₂ hq₂B]
      have hp1_D2_ge : 1 ≤ (G.neighborFinset p₁ ∩ D2).card :=
        Finset.card_pos.mpr ⟨q₁, mem_inter.mpr ⟨(mem_neighborFinset G p₁ q₁).mpr hp1q1, hq₁D2⟩⟩
      have hq1_D2_ge : 1 ≤ (G.neighborFinset q₁ ∩ D2).card :=
        Finset.card_pos.mpr ⟨p₁, mem_inter.mpr ⟨(mem_neighborFinset G q₁ p₁).mpr hp1q1.symm, hp₁D2⟩⟩
      have hp1_M1 : (G.neighborFinset p₁ ∩ M).card = 1 := by have := hd_split p₁ hp₁D2; omega
      have hp2_M2 : (G.neighborFinset p₂ ∩ M).card = 2 := by have := hd_split p₂ hp₂D2; omega
      have hq1_M1 : (G.neighborFinset q₁ ∩ M).card = 1 := by have := hd_split q₁ hq₁D2; omega
      have hq2_M2 : (G.neighborFinset q₂ ∩ M).card = 2 := by have := hd_split q₂ hq₂D2; omega
      -- Sum of |N(m) ∩ A| = 3, sum of |N(m) ∩ B| = 3 -> unique mA0 ∈ M with 0 A-neighbors, unique mB0 ∈ M with 0 B-neighbors!
      have hA_sum3 : ∑ m ∈ M, (G.neighborFinset m ∩ A).card = 3 := by
        have h1 : ∑ a ∈ A, (G.neighborFinset a ∩ M).card = 3 := by rw [hAA2, sum_insert (by simp [hpne]), sum_singleton, hp1_M1, hp2_M2]
        have h2 : ∑ a ∈ A, (G.neighborFinset a ∩ M).card = ∑ m ∈ M, (G.neighborFinset m ∩ A).card := by
          have hL : ∑ a ∈ A, (G.neighborFinset a ∩ M).card = ∑ a ∈ A, ∑ m ∈ M, if G.Adj a m then 1 else 0 :=
            Finset.sum_congr rfl fun a _ => by rw [← Finset.card_filter]; congr 1; ext m; simp [mem_inter, mem_neighborFinset, and_comm]
          have hR : ∑ m ∈ M, (G.neighborFinset m ∩ A).card = ∑ m ∈ M, ∑ a ∈ A, if G.Adj a m then 1 else 0 :=
            Finset.sum_congr rfl fun m _ => by rw [← Finset.card_filter]; congr 1; ext a; simp [mem_inter, mem_neighborFinset, and_comm, adj_comm]
          rw [hL, Finset.sum_comm, ← hR]
        omega
      have hB_sum3 : ∑ m ∈ M, (G.neighborFinset m ∩ B).card = 3 := by
        have h1 : ∑ b ∈ B, (G.neighborFinset b ∩ M).card = 3 := by rw [hBB2, sum_insert (by simp [hqne]), sum_singleton, hq1_M1, hq2_M2]
        have h2 : ∑ b ∈ B, (G.neighborFinset b ∩ M).card = ∑ m ∈ M, (G.neighborFinset m ∩ B).card := by
          have hL : ∑ b ∈ B, (G.neighborFinset b ∩ M).card = ∑ b ∈ B, ∑ m ∈ M, if G.Adj b m then 1 else 0 :=
            Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]; congr 1; ext m; simp [mem_inter, mem_neighborFinset, and_comm]
          have hR : ∑ m ∈ M, (G.neighborFinset m ∩ B).card = ∑ m ∈ M, ∑ b ∈ B, if G.Adj b m then 1 else 0 :=
            Finset.sum_congr rfl fun m _ => by rw [← Finset.card_filter]; congr 1; ext b; simp [mem_inter, mem_neighborFinset, and_comm, adj_comm]
          rw [hL, Finset.sum_comm, ← hR]
        omega
      have hex_mA0 : ∃ mA0 ∈ M, (G.neighborFinset mA0 ∩ A).card = 0 := by
        by_contra h; push Not at h
        have hge4 : 4 ≤ ∑ m ∈ M, (G.neighborFinset m ∩ A).card := by
          calc 4 = ∑ _m ∈ M, 1 := by simp [hM_card]
            _ ≤ ∑ m ∈ M, (G.neighborFinset m ∩ A).card := Finset.sum_le_sum fun m hm => Nat.pos_of_ne_zero (h m hm)
        omega
      have hex_mB0 : ∃ mB0 ∈ M, (G.neighborFinset mB0 ∩ B).card = 0 := by
        by_contra h; push Not at h
        have hge4 : 4 ≤ ∑ m ∈ M, (G.neighborFinset m ∩ B).card := by
          calc 4 = ∑ _m ∈ M, 1 := by simp [hM_card]
            _ ≤ ∑ m ∈ M, (G.neighborFinset m ∩ B).card := Finset.sum_le_sum fun m hm => Nat.pos_of_ne_zero (h m hm)
        omega
      rcases hex_mA0 with ⟨mA0, hmA0M, hmA0_A0⟩
      rcases hex_mB0 with ⟨mB0, hmB0M, hmB0_B0⟩
      have hm_D2_AB : ∀ m ∈ M, (G.neighborFinset m ∩ D2).card = (G.neighborFinset m ∩ A).card + (G.neighborFinset m ∩ B).card := by
        intro m _
        have hdisj : Disjoint (G.neighborFinset m ∩ A) (G.neighborFinset m ∩ B) :=
          Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hAB_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
        rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left]
      have hmA0_ne_mB0 : mA0 ≠ mB0 := by
        intro h; subst h
        have := hm_D2_pos mA0 hmA0M; have := hm_D2_AB mA0 hmA0M; omega
      have hmA0_B1 : (G.neighborFinset mA0 ∩ B).card = 1 := by
        have := hm_D2_pos mA0 hmA0M; have := hm_D2_AB mA0 hmA0M; have := hm_B_le1 mA0 hmA0M; omega
      have hmB0_A1 : (G.neighborFinset mB0 ∩ A).card = 1 := by
        have := hm_D2_pos mB0 hmB0M; have := hm_D2_AB mB0 hmB0M; have := hm_A_le1 mB0 hmB0M; omega
      have hmA0_M2 : (G.neighborFinset mA0 ∩ M).card = 2 := by
        have := hm_split mA0 hmA0M; have := hm_D2_AB mA0 hmA0M; omega
      have hmB0_M2 : (G.neighborFinset mB0 ∩ M).card = 2 := by
        have := hm_split mB0 hmB0M; have := hm_D2_AB mB0 hmB0M; omega
      -- Remaining 2 vertices of M: mp, mq, each have 1 A-neighbor, 1 B-neighbor, and deg_M = 1!
      have hremM : ((M.erase mA0).erase mB0).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hmA0_ne_mB0.symm, hmB0M⟩), card_erase_of_mem hmA0M, hM_card]
      rcases Finset.card_eq_two.mp hremM with ⟨mp, mq, hmp_ne_mq, hmpq_eq⟩
      have hmp_mem : mp ∈ (M.erase mA0).erase mB0 := hmpq_eq ▸ mem_insert_self mp {mq}
      have hmq_mem : mq ∈ (M.erase mA0).erase mB0 := hmpq_eq ▸ mem_insert_of_mem (mem_singleton_self mq)
      have hmpM : mp ∈ M := mem_of_mem_erase (mem_of_mem_erase hmp_mem)
      have hmqM : mq ∈ M := mem_of_mem_erase (mem_of_mem_erase hmq_mem)
      have hmp_neB : mp ≠ mB0 := (mem_erase.mp hmp_mem).1
      have hmp_neA : mp ≠ mA0 := (mem_erase.mp (mem_erase.mp hmp_mem).2).1
      have hmq_neB : mq ≠ mB0 := (mem_erase.mp hmq_mem).1
      have hmq_neA : mq ≠ mA0 := (mem_erase.mp (mem_erase.mp hmq_mem).2).1
      have hM_set : M = {mA0, mB0, mp, mq} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton, hM_card]
          · simp [hmp_ne_mq]
          · simp [hmp_neB.symm, hmq_neB.symm]
          · simp [hmA0_ne_mB0, hmp_neA.symm, hmq_neA.symm]
      have hmpq_A1 : (G.neighborFinset mp ∩ A).card = 1 ∧ (G.neighborFinset mq ∩ A).card = 1 := by
        have hsum : (G.neighborFinset mA0 ∩ A).card + (G.neighborFinset mB0 ∩ A).card +
            (G.neighborFinset mp ∩ A).card + (G.neighborFinset mq ∩ A).card = 3 := by
          rw [← hA_sum3, hM_set, sum_insert, sum_insert, sum_insert, sum_singleton]
          · omega
          · simp [hmp_ne_mq]
          · simp [hmp_neB.symm, hmq_neB.symm]
          · simp [hmA0_ne_mB0, hmp_neA.symm, hmq_neA.symm]
        have := hm_A_le1 mp hmpM; have := hm_A_le1 mq hmqM; omega
      have hmpq_B1 : (G.neighborFinset mp ∩ B).card = 1 ∧ (G.neighborFinset mq ∩ B).card = 1 := by
        have hsum : (G.neighborFinset mA0 ∩ B).card + (G.neighborFinset mB0 ∩ B).card +
            (G.neighborFinset mp ∩ B).card + (G.neighborFinset mq ∩ B).card = 3 := by
          rw [← hB_sum3, hM_set, sum_insert, sum_insert, sum_insert, sum_singleton]
          · omega
          · simp [hmp_ne_mq]
          · simp [hmp_neB.symm, hmq_neB.symm]
          · simp [hmA0_ne_mB0, hmp_neA.symm, hmq_neA.symm]
        have := hm_B_le1 mp hmpM; have := hm_B_le1 mq hmqM; omega
      have hmp_M1 : (G.neighborFinset mp ∩ M).card = 1 := by have := hm_split mp hmpM; have := hm_D2_AB mp hmpM; omega
      have hmq_M1 : (G.neighborFinset mq ∩ M).card = 1 := by have := hm_split mq hmqM; have := hm_D2_AB mq hmqM; omega
      -- Since deg_M(mA0) = 2, deg_M(mB0) = 2, deg_M(mp) = 1, deg_M(mq) = 1, G[M] MUST be a P4 with mA0 ~ mB0!
      have hmA0_mB0 : G.Adj mA0 mB0 := by
        by_contra hnoAB
        have hsubA : G.neighborFinset mA0 ∩ M ⊆ {mp, mq} := by
          intro z hz; have hmz := (mem_neighborFinset G mA0 z).mp (mem_inter.mp hz).1
          have hzM := (mem_inter.mp hz).2; rw [hM_set] at hzM; simp only [mem_insert, mem_singleton] at hzM ⊢
          rcases hzM with h | h | h | h
          · subst z; exact False.elim (hmz.ne rfl)
          · subst z; exact False.elim (hnoAB hmz)
          · exact Or.inl h
          · exact Or.inr h
        have hsubB : G.neighborFinset mB0 ∩ M ⊆ {mp, mq} := by
          intro z hz; have hmz := (mem_neighborFinset G mB0 z).mp (mem_inter.mp hz).1
          have hzM := (mem_inter.mp hz).2; rw [hM_set] at hzM; simp only [mem_insert, mem_singleton] at hzM ⊢
          rcases hzM with h | h | h | h
          · subst z; exact False.elim (hnoAB hmz.symm)
          · subst z; exact False.elim (hmz.ne rfl)
          · exact Or.inl h
          · exact Or.inr h
        have heqA : G.neighborFinset mA0 ∩ M = {mp, mq} :=
          Finset.eq_of_subset_of_card_le hsubA (by rw [card_insert_of_notMem (by simp [hmp_ne_mq]), card_singleton, hmA0_M2])
        have heqB : G.neighborFinset mB0 ∩ M = {mp, mq} :=
          Finset.eq_of_subset_of_card_le hsubB (by rw [card_insert_of_notMem (by simp [hmp_ne_mq]), card_singleton, hmB0_M2])
        have hAp := (mem_neighborFinset G mA0 mp).mp (mem_inter.mp (heqA ▸ mem_insert_self mp {mq})).1
        have hBp := (mem_neighborFinset G mB0 mp).mp (mem_inter.mp (heqB ▸ mem_insert_self mp {mq})).1
        have := Finset.card_le_one.mp hmp_M1.le
          mA0 (mem_inter.mpr ⟨(mem_neighborFinset G mp mA0).mpr hAp.symm, hmA0M⟩)
          mB0 (mem_inter.mpr ⟨(mem_neighborFinset G mp mB0).mpr hBp.symm, hmB0M⟩)
        exact hmA0_ne_mB0 this
      -- Extract unique B-neighbor of mA0 and unique A-neighbor of mB0
      rcases Finset.card_eq_one.mp hmA0_B1 with ⟨bA0, hbA0⟩
      rcases Finset.card_eq_one.mp hmB0_A1 with ⟨aB0, haB0⟩
      have hmA0_b : G.Adj mA0 bA0 := (mem_neighborFinset G mA0 bA0).mp (mem_inter.mp (hbA0 ▸ mem_singleton_self bA0)).1
      have hmB0_a : G.Adj mB0 aB0 := (mem_neighborFinset G mB0 aB0).mp (mem_inter.mp (haB0 ▸ mem_singleton_self aB0)).1
      have hbA0B : bA0 ∈ B := (mem_inter.mp (hbA0 ▸ mem_singleton_self bA0)).2
      have haB0A : aB0 ∈ A := (mem_inter.mp (haB0 ▸ mem_singleton_self aB0)).2
      rw [hBB2] at hbA0B; simp only [mem_insert, mem_singleton] at hbA0B
      rw [hAA2] at haB0A; simp only [mem_insert, mem_singleton] at haB0A
      -- Also extract the P4 endpoints: mA0 has a neighbor in {mp, mq} and mB0 has the other!
      have hex_p4 : ∃ u1 u2 : V, u1 ∈ M ∧ u2 ∈ M ∧ u1 ≠ u2 ∧ u1 ≠ mA0 ∧ u1 ≠ mB0 ∧ u2 ≠ mA0 ∧ u2 ≠ mB0 ∧
          M = {mA0, mB0, u1, u2} ∧ G.Adj mA0 u1 ∧ G.Adj mB0 u2 ∧
          (G.neighborFinset u1 ∩ A).card = 1 ∧ (G.neighborFinset u2 ∩ A).card = 1 ∧
          (G.neighborFinset u1 ∩ B).card = 1 ∧ (G.neighborFinset u2 ∩ B).card = 1 := by
        have hremA : ((G.neighborFinset mA0 ∩ M).erase mB0).card = 1 := by
          rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G mA0 mB0).mpr hmA0_mB0, hmB0M⟩), hmA0_M2]
        rcases Finset.card_eq_one.mp hremA with ⟨u1, hu1⟩
        have hu1_mem := hu1 ▸ mem_singleton_self u1
        have hu1M : u1 ∈ M := (mem_inter.mp (mem_of_mem_erase hu1_mem)).2
        have hAu1 : G.Adj mA0 u1 := (mem_neighborFinset G mA0 u1).mp (mem_inter.mp (mem_of_mem_erase hu1_mem)).1
        have hu1_neB : u1 ≠ mB0 := (mem_erase.mp hu1_mem).1
        have hu1_neA : u1 ≠ mA0 := hAu1.ne.symm
        have hremB : ((G.neighborFinset mB0 ∩ M).erase mA0).card = 1 := by
          rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G mB0 mA0).mpr hmA0_mB0.symm, hmA0M⟩), hmB0_M2]
        rcases Finset.card_eq_one.mp hremB with ⟨u2, hu2⟩
        have hu2_mem := hu2 ▸ mem_singleton_self u2
        have hu2M : u2 ∈ M := (mem_inter.mp (mem_of_mem_erase hu2_mem)).2
        have hBu2 : G.Adj mB0 u2 := (mem_neighborFinset G mB0 u2).mp (mem_inter.mp (mem_of_mem_erase hu2_mem)).1
        have hu2_neA : u2 ≠ mA0 := (mem_erase.mp hu2_mem).1
        have hu2_neB : u2 ≠ mB0 := hBu2.ne.symm
        have hu1_in : u1 = mp ∨ u1 = mq := by
          have := hM_set ▸ hu1M; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | h | h; exact False.elim (hu1_neA rfl); exact False.elim (hu1_neB rfl); exact Or.inl h; exact Or.inr h
        have hu2_in : u2 = mp ∨ u2 = mq := by
          have := hM_set ▸ hu2M; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | h | h; exact False.elim (hu2_neA rfl); exact False.elim (hu2_neB rfl); exact Or.inl h; exact Or.inr h
        have hu1_ne_u2 : u1 ≠ u2 := by
          intro h; subst h
          have h1 : (G.neighborFinset u1 ∩ M).card = 1 := by rcases hu1_in with rfl | rfl <;> assumption
          exact hmA0_ne_mB0 (Finset.card_le_one.mp h1.le
            mA0 (mem_inter.mpr ⟨(mem_neighborFinset G u1 mA0).mpr hAu1.symm, hmA0M⟩)
            mB0 (mem_inter.mpr ⟨(mem_neighborFinset G u1 mB0).mpr hBu2.symm, hmB0M⟩))
        have hM_u : M = {mA0, mB0, u1, u2} := by
          symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
          · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton, hM_card]
            · simp [hu1_ne_u2]
            · simp [hu1_neB.symm, hu2_neB.symm]
            · simp [hmA0_ne_mB0, hu1_neA.symm, hu2_neA.symm]
        refine ⟨u1, u2, hu1M, hu2M, hu1_ne_u2, hu1_neA, hu1_neB, hu2_neA, hu2_neB, hM_u, hAu1, hBu2, ?_, ?_, ?_, ?_⟩
        · rcases hu1_in with rfl | rfl; exact hmpq_A1.1; exact hmpq_A1.2
        · rcases hu2_in with rfl | rfl; exact hmpq_A1.1; exact hmpq_A1.2
        · rcases hu1_in with rfl | rfl; exact hmpq_B1.1; exact hmpq_B1.2
        · rcases hu2_in with rfl | rfl; exact hmpq_B1.1; exact hmpq_B1.2
      rcases hex_p4 with ⟨u1, u2, hu1M, hu2M, hu12, hu1A, hu1B, hu2A, hu2B, _, hAu1, hBu2, hu1_A1, hu2_A1, hu1_B1, hu2_B1⟩
      -- Dispatch on (aB0 ∈ {p₁, p₂}) × (bA0 ∈ {q₁, q₂})!
      rcases haB0A with haB | haB <;> rcases hbA0B with hbA | hbA
      · -- (p₁, q₁): then u1, u2 BOTH connect to p₂ AND BOTH connect to q₂ -> C4 p₂ - u1 - q₂ - u2 - p₂!
        subst aB0; subst bA0
        have hu_p2 : ∀ u ∈ ({u1, u2} : Finset V), u ∈ M → (G.neighborFinset u ∩ A).card = 1 → G.Adj u p₂ := by
          intro u hu huM huA1
          rcases Finset.card_eq_one.mp huA1 with ⟨z, hz⟩
          have huz := (mem_neighborFinset G u z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
          have hzA := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
          rw [hAA2] at hzA; simp only [mem_insert, mem_singleton] at hzA
          rcases hzA with hz1 | hz2 <;> subst z
          · have heq := Finset.card_le_one.mp hp1_M1.le
              u (mem_inter.mpr ⟨(mem_neighborFinset G p₁ u).mpr huz.symm, huM⟩)
              mB0 (mem_inter.mpr ⟨(mem_neighborFinset G p₁ mB0).mpr hmB0_a.symm, hmB0M⟩)
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl; exact False.elim (hu1B heq); exact False.elim (hu2B heq)
          · exact huz
        have hu_q2 : ∀ u ∈ ({u1, u2} : Finset V), u ∈ M → (G.neighborFinset u ∩ B).card = 1 → G.Adj u q₂ := by
          intro u hu huM huB1
          rcases Finset.card_eq_one.mp huB1 with ⟨z, hz⟩
          have huz := (mem_neighborFinset G u z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
          have hzB := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
          rw [hBB2] at hzB; simp only [mem_insert, mem_singleton] at hzB
          rcases hzB with hz1 | hz2 <;> subst z
          · have heq := Finset.card_le_one.mp hq1_M1.le
              u (mem_inter.mpr ⟨(mem_neighborFinset G q₁ u).mpr huz.symm, huM⟩)
              mA0 (mem_inter.mpr ⟨(mem_neighborFinset G q₁ mA0).mpr hmA0_b.symm, hmA0M⟩)
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl; exact False.elim (hu1A heq); exact False.elim (hu2A heq)
          · exact huz
        have hu1p2 := hu_p2 u1 (mem_insert_self u1 {u2}) hu1M hu1_A1
        have hu2p2 := hu_p2 u2 (mem_insert_of_mem (mem_singleton_self u2)) hu2M hu2_A1
        have hu1q2 := hu_q2 u1 (mem_insert_self u1 {u2}) hu1M hu1_B1
        have hu2q2 := hu_q2 u2 (mem_insert_of_mem (mem_singleton_self u2)) hu2M hu2_B1
        exact hno4 p₂ u1 q₂ u2 hu1p2.symm hu1q2 hu2q2.symm hu2p2 (ne_AB p₂ hp₂A q₂ hq₂B) hu12
      · -- (p₁, q₂): u1, u2 both connect to p₂; check u1's B-neighbor (q₁ or q₂) -> explicit C8!
        subst aB0; subst bA0
        have hu_p2 : ∀ u, u ∈ M → u ≠ mB0 → (G.neighborFinset u ∩ A).card = 1 → G.Adj u p₂ := by
          intro u huM hne huA1
          rcases Finset.card_eq_one.mp huA1 with ⟨z, hz⟩
          have huz := (mem_neighborFinset G u z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
          have hzA := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
          rw [hAA2] at hzA; simp only [mem_insert, mem_singleton] at hzA
          rcases hzA with hz1 | hz2 <;> subst z
          · exact False.elim (hne (Finset.card_le_one.mp hp1_M1.le
              u (mem_inter.mpr ⟨(mem_neighborFinset G p₁ u).mpr huz.symm, huM⟩)
              mB0 (mem_inter.mpr ⟨(mem_neighborFinset G p₁ mB0).mpr hmB0_a.symm, hmB0M⟩)))
          · exact huz
        have hu1p2 := hu_p2 u1 hu1M hu1B hu1_A1
        have hu2p2 := hu_p2 u2 hu2M hu2B hu2_A1
        rcases Finset.card_eq_one.mp hu1_B1 with ⟨bu1, hbu1⟩
        have hu1b := (mem_neighborFinset G u1 bu1).mp (mem_inter.mp (hbu1 ▸ mem_singleton_self bu1)).1
        have hbu1B := (mem_inter.mp (hbu1 ▸ mem_singleton_self bu1)).2
        rw [hBB2] at hbu1B; simp only [mem_insert, mem_singleton] at hbu1B
        rcases hbu1B with hb1 | hb1
        · subst bu1 -- u1 ~ q₁, so u2 ~ q₂ (since q₁ has only 1 M-neighbor u1)!
          have hu2q2 : G.Adj u2 q₂ := by
            rcases Finset.card_eq_one.mp hu2_B1 with ⟨z, hz⟩
            have huz := (mem_neighborFinset G u2 z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
            have hzB := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
            rw [hBB2] at hzB; simp only [mem_insert, mem_singleton] at hzB
            rcases hzB with hz1 | hz2 <;> subst z
            · exact False.elim (hu12 (Finset.card_le_one.mp hq1_M1.le
                u1 (mem_inter.mpr ⟨(mem_neighborFinset G q₁ u1).mpr hu1b.symm, hu1M⟩)
                u2 (mem_inter.mpr ⟨(mem_neighborFinset G q₁ u2).mpr huz.symm, hu2M⟩)))
            · exact huz
          -- C8: y₁ - p₁ - q₁ - u1 - mA0 - q₂ - u2 - p₂ - y₁!
          refine no_c8_of_no_pow2_cycle hno hy₁p₁ hp1q1 hu1b.symm hAu1.symm hmA0_b hu2q2.symm hu2p2 hy₁p₂.symm ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(ne_D2_U p₁ hp₁D2 y₁ hy₁U).symm, (ne_D2_U q₁ hq₁D2 y₁ hy₁U).symm, (ne_MS u1 hu1M y₁ (mem_union_left D2 hy₁U)).symm,
              (ne_MS mA0 hmA0M y₁ (mem_union_left D2 hy₁U)).symm, (ne_D2_U q₂ hq₂D2 y₁ hy₁U).symm,
              (ne_MS u2 hu2M y₁ (mem_union_left D2 hy₁U)).symm, (ne_D2_U p₂ hp₂D2 y₁ hy₁U).symm⟩,
            ⟨ne_AB p₁ hp₁A q₁ hq₁B, (ne_MS u1 hu1M p₁ (mem_union_right _ hp₁D2)).symm,
              (ne_MS mA0 hmA0M p₁ (mem_union_right _ hp₁D2)).symm, ne_AB p₁ hp₁A q₂ hq₂B,
              (ne_MS u2 hu2M p₁ (mem_union_right _ hp₁D2)).symm, hpne⟩,
            ⟨(ne_MS u1 hu1M q₁ (mem_union_right _ hq₁D2)).symm, (ne_MS mA0 hmA0M q₁ (mem_union_right _ hq₁D2)).symm,
              hqne, (ne_MS u2 hu2M q₁ (mem_union_right _ hq₁D2)).symm, (ne_AB p₂ hp₂A q₁ hq₁B).symm⟩,
            ⟨hu1A, ne_MS u1 hu1M q₂ (mem_union_right _ hq₂D2), hu12, ne_MS u1 hu1M p₂ (mem_union_right _ hp₂D2)⟩,
            ⟨ne_MS mA0 hmA0M q₂ (mem_union_right _ hq₂D2), hu2A.symm, ne_MS mA0 hmA0M p₂ (mem_union_right _ hp₂D2)⟩,
            ⟨(ne_MS u2 hu2M q₂ (mem_union_right _ hq₂D2)).symm, (ne_AB p₂ hp₂A q₂ hq₂B).symm⟩,
            ne_MS u2 hu2M p₂ (mem_union_right _ hp₂D2)⟩
        · subst bu1 -- u1 ~ q₂, so u2 ~ q₁ (since q₂ already has 2 M-neighbors mA0 and u1)!
          have hu2q1 : G.Adj u2 q₁ := by
            rcases Finset.card_eq_one.mp hu2_B1 with ⟨z, hz⟩
            have huz := (mem_neighborFinset G u2 z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
            have hzB := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
            rw [hBB2] at hzB; simp only [mem_insert, mem_singleton] at hzB
            rcases hzB with hz1 | hz2 <;> subst z
            · exact huz
            · have hsub : ({mA0, u1, u2} : Finset V) ⊆ G.neighborFinset q₂ ∩ M := by
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with hw1 | hw2 | hw3 <;> subst w
                · exact mem_inter.mpr ⟨(mem_neighborFinset G q₂ mA0).mpr hmA0_b.symm, hmA0M⟩
                · exact mem_inter.mpr ⟨(mem_neighborFinset G q₂ u1).mpr hu1b.symm, hu1M⟩
                · exact mem_inter.mpr ⟨(mem_neighborFinset G q₂ u2).mpr huz.symm, hu2M⟩
              have hc := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hu1A.symm, hu2A.symm]),
                  card_insert_of_notMem (by simp [hu12]), card_singleton, hq2_M2] at hc; omega
          -- C8: y₁ - p₁ - q₁ - u2 - mB0 - mA0 - u1 - p₂ - y₁!
          refine no_c8_of_no_pow2_cycle hno hy₁p₁ hp1q1 hu2q1.symm hBu2.symm hmA0_mB0.symm hAu1 hu1p2 hy₁p₂.symm ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(ne_D2_U p₁ hp₁D2 y₁ hy₁U).symm, (ne_D2_U q₁ hq₁D2 y₁ hy₁U).symm, (ne_MS u2 hu2M y₁ (mem_union_left D2 hy₁U)).symm,
              (ne_MS mB0 hmB0M y₁ (mem_union_left D2 hy₁U)).symm, (ne_MS mA0 hmA0M y₁ (mem_union_left D2 hy₁U)).symm,
              (ne_MS u1 hu1M y₁ (mem_union_left D2 hy₁U)).symm, (ne_D2_U p₂ hp₂D2 y₁ hy₁U).symm⟩,
            ⟨ne_AB p₁ hp₁A q₁ hq₁B, (ne_MS u2 hu2M p₁ (mem_union_right _ hp₁D2)).symm,
              (ne_MS mB0 hmB0M p₁ (mem_union_right _ hp₁D2)).symm, (ne_MS mA0 hmA0M p₁ (mem_union_right _ hp₁D2)).symm,
              (ne_MS u1 hu1M p₁ (mem_union_right _ hp₁D2)).symm, hpne⟩,
            ⟨(ne_MS u2 hu2M q₁ (mem_union_right _ hq₁D2)).symm, (ne_MS mB0 hmB0M q₁ (mem_union_right _ hq₁D2)).symm,
              (ne_MS mA0 hmA0M q₁ (mem_union_right _ hq₁D2)).symm, (ne_MS u1 hu1M q₁ (mem_union_right _ hq₁D2)).symm,
              (ne_AB p₂ hp₂A q₁ hq₁B).symm⟩,
            ⟨hu2B, hu2A, hu12.symm, ne_MS u2 hu2M p₂ (mem_union_right _ hp₂D2)⟩,
            ⟨hmA0_ne_mB0.symm, hu1B.symm, ne_MS mB0 hmB0M p₂ (mem_union_right _ hp₂D2)⟩,
            ⟨hu1A.symm, ne_MS mA0 hmA0M p₂ (mem_union_right _ hp₂D2)⟩,
            ne_MS u1 hu1M p₂ (mem_union_right _ hp₂D2)⟩
      · -- (p₂, q₁): symmetric to (p₁, q₂)! u1, u2 both connect to q₂; check u2's A-neighbor!
        subst aB0; subst bA0
        have hu_q2 : ∀ u, u ∈ M → u ≠ mA0 → (G.neighborFinset u ∩ B).card = 1 → G.Adj u q₂ := by
          intro u huM hne huB1
          rcases Finset.card_eq_one.mp huB1 with ⟨z, hz⟩
          have huz := (mem_neighborFinset G u z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
          have hzB := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
          rw [hBB2] at hzB; simp only [mem_insert, mem_singleton] at hzB
          rcases hzB with hz1 | hz2 <;> subst z
          · exact False.elim (hne (Finset.card_le_one.mp hq1_M1.le
              u (mem_inter.mpr ⟨(mem_neighborFinset G q₁ u).mpr huz.symm, huM⟩)
              mA0 (mem_inter.mpr ⟨(mem_neighborFinset G q₁ mA0).mpr hmA0_b.symm, hmA0M⟩)))
          · exact huz
        have hu1q2 := hu_q2 u1 hu1M hu1A hu1_B1
        have hu2q2 := hu_q2 u2 hu2M hu2A hu2_B1
        rcases Finset.card_eq_one.mp hu2_A1 with ⟨au2, hau2⟩
        have hu2a := (mem_neighborFinset G u2 au2).mp (mem_inter.mp (hau2 ▸ mem_singleton_self au2)).1
        have hau2A := (mem_inter.mp (hau2 ▸ mem_singleton_self au2)).2
        rw [hAA2] at hau2A; simp only [mem_insert, mem_singleton] at hau2A
        rcases hau2A with ha1 | ha1
        · subst au2 -- u2 ~ p₁, so u1 ~ p₂!
          have hu1p2 : G.Adj u1 p₂ := by
            rcases Finset.card_eq_one.mp hu1_A1 with ⟨z, hz⟩
            have huz := (mem_neighborFinset G u1 z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
            have hzA := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
            rw [hAA2] at hzA; simp only [mem_insert, mem_singleton] at hzA
            rcases hzA with hz1 | hz2 <;> subst z
            · exact False.elim (hu12 (Finset.card_le_one.mp hp1_M1.le
                u1 (mem_inter.mpr ⟨(mem_neighborFinset G p₁ u1).mpr huz.symm, hu1M⟩)
                u2 (mem_inter.mpr ⟨(mem_neighborFinset G p₁ u2).mpr hu2a.symm, hu2M⟩)))
            · exact huz
          -- C8: y₂ - q₁ - p₁ - u2 - mB0 - p₂ - u1 - q₂ - y₂!
          refine no_c8_of_no_pow2_cycle hno hy₂q₁ hp1q1.symm hu2a.symm hBu2.symm hmB0_a hu1p2.symm hu1q2 hy₂q₂.symm ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(ne_D2_U q₁ hq₁D2 y₂ hy₂U).symm, (ne_D2_U p₁ hp₁D2 y₂ hy₂U).symm, (ne_MS u2 hu2M y₂ (mem_union_left D2 hy₂U)).symm,
              (ne_MS mB0 hmB0M y₂ (mem_union_left D2 hy₂U)).symm, (ne_D2_U p₂ hp₂D2 y₂ hy₂U).symm,
              (ne_MS u1 hu1M y₂ (mem_union_left D2 hy₂U)).symm, (ne_D2_U q₂ hq₂D2 y₂ hy₂U).symm⟩,
            ⟨(ne_AB p₁ hp₁A q₁ hq₁B).symm, (ne_MS u2 hu2M q₁ (mem_union_right _ hq₁D2)).symm,
              (ne_MS mB0 hmB0M q₁ (mem_union_right _ hq₁D2)).symm, (ne_AB p₂ hp₂A q₁ hq₁B).symm,
              (ne_MS u1 hu1M q₁ (mem_union_right _ hq₁D2)).symm, hqne⟩,
            ⟨(ne_MS u2 hu2M p₁ (mem_union_right _ hp₁D2)).symm, (ne_MS mB0 hmB0M p₁ (mem_union_right _ hp₁D2)).symm,
              hpne, (ne_MS u1 hu1M p₁ (mem_union_right _ hp₁D2)).symm, ne_AB p₁ hp₁A q₂ hq₂B⟩,
            ⟨hu2B, ne_MS u2 hu2M p₂ (mem_union_right _ hp₂D2), hu12.symm, ne_MS u2 hu2M q₂ (mem_union_right _ hq₂D2)⟩,
            ⟨ne_MS mB0 hmB0M p₂ (mem_union_right _ hp₂D2), hu1B.symm, ne_MS mB0 hmB0M q₂ (mem_union_right _ hq₂D2)⟩,
            ⟨(ne_MS u1 hu1M p₂ (mem_union_right _ hp₂D2)).symm, ne_AB p₂ hp₂A q₂ hq₂B⟩,
            ne_MS u1 hu1M q₂ (mem_union_right _ hq₂D2)⟩
        · subst au2 -- u2 ~ p₂, so u1 ~ p₁!
          have hu1p1 : G.Adj u1 p₁ := by
            rcases Finset.card_eq_one.mp hu1_A1 with ⟨z, hz⟩
            have huz := (mem_neighborFinset G u1 z).mp (mem_inter.mp (hz ▸ mem_singleton_self z)).1
            have hzA := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
            rw [hAA2] at hzA; simp only [mem_insert, mem_singleton] at hzA
            rcases hzA with hz1 | hz2 <;> subst z
            · exact huz
            · have hsub : ({mB0, u1, u2} : Finset V) ⊆ G.neighborFinset p₂ ∩ M := by
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with hw1 | hw2 | hw3 <;> subst w
                · exact mem_inter.mpr ⟨(mem_neighborFinset G p₂ mB0).mpr hmB0_a.symm, hmB0M⟩
                · exact mem_inter.mpr ⟨(mem_neighborFinset G p₂ u1).mpr huz.symm, hu1M⟩
                · exact mem_inter.mpr ⟨(mem_neighborFinset G p₂ u2).mpr hu2a.symm, hu2M⟩
              have hc := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hu1B.symm, hu2B.symm]),
                  card_insert_of_notMem (by simp [hu12]), card_singleton, hp2_M2] at hc; omega
          -- C8: y₂ - q₁ - p₁ - u1 - mA0 - mB0 - u2 - q₂ - y₂!
          refine no_c8_of_no_pow2_cycle hno hy₂q₁ hp1q1.symm hu1p1.symm hAu1.symm hmA0_mB0 hBu2 hu2q2 hy₂q₂.symm ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(ne_D2_U q₁ hq₁D2 y₂ hy₂U).symm, (ne_D2_U p₁ hp₁D2 y₂ hy₂U).symm, (ne_MS u1 hu1M y₂ (mem_union_left D2 hy₂U)).symm,
              (ne_MS mA0 hmA0M y₂ (mem_union_left D2 hy₂U)).symm, (ne_MS mB0 hmB0M y₂ (mem_union_left D2 hy₂U)).symm,
              (ne_MS u2 hu2M y₂ (mem_union_left D2 hy₂U)).symm, (ne_D2_U q₂ hq₂D2 y₂ hy₂U).symm⟩,
            ⟨(ne_AB p₁ hp₁A q₁ hq₁B).symm, (ne_MS u1 hu1M q₁ (mem_union_right _ hq₁D2)).symm,
              (ne_MS mA0 hmA0M q₁ (mem_union_right _ hq₁D2)).symm, (ne_MS mB0 hmB0M q₁ (mem_union_right _ hq₁D2)).symm,
              (ne_MS u2 hu2M q₁ (mem_union_right _ hq₁D2)).symm, hqne⟩,
            ⟨(ne_MS u1 hu1M p₁ (mem_union_right _ hp₁D2)).symm, (ne_MS mA0 hmA0M p₁ (mem_union_right _ hp₁D2)).symm,
              (ne_MS mB0 hmB0M p₁ (mem_union_right _ hp₁D2)).symm, (ne_MS u2 hu2M p₁ (mem_union_right _ hp₁D2)).symm,
              ne_AB p₁ hp₁A q₂ hq₂B⟩,
            ⟨hu1A, hu1B, hu12, ne_MS u1 hu1M q₂ (mem_union_right _ hq₂D2)⟩,
            ⟨hmA0_ne_mB0, hu2A.symm, ne_MS mA0 hmA0M q₂ (mem_union_right _ hq₂D2)⟩,
            ⟨hu2B.symm, ne_MS mB0 hmB0M q₂ (mem_union_right _ hq₂D2)⟩,
            ne_MS u2 hu2M q₂ (mem_union_right _ hq₂D2)⟩
      · -- (p₂, q₂): immediate C8: y₁ - p₁ - q₁ - y₂ - q₂ - mA0 - mB0 - p₂ - y₁!
        subst aB0; subst bA0
        refine no_c8_of_no_pow2_cycle hno hy₁p₁ hp1q1 hy₂q₁.symm hy₂q₂ hmA0_b.symm hmA0_mB0 hmB0_a hy₁p₂.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(ne_D2_U p₁ hp₁D2 y₁ hy₁U).symm, (ne_D2_U q₁ hq₁D2 y₁ hy₁U).symm, hy₁_ne_y₂,
            (ne_D2_U q₂ hq₂D2 y₁ hy₁U).symm, (ne_MS mA0 hmA0M y₁ (mem_union_left D2 hy₁U)).symm,
            (ne_MS mB0 hmB0M y₁ (mem_union_left D2 hy₁U)).symm, (ne_D2_U p₂ hp₂D2 y₁ hy₁U).symm⟩,
          ⟨ne_AB p₁ hp₁A q₁ hq₁B, ne_D2_U p₁ hp₁D2 y₂ hy₂U, ne_AB p₁ hp₁A q₂ hq₂B,
            (ne_MS mA0 hmA0M p₁ (mem_union_right _ hp₁D2)).symm, (ne_MS mB0 hmB0M p₁ (mem_union_right _ hp₁D2)).symm, hpne⟩,
          ⟨ne_D2_U q₁ hq₁D2 y₂ hy₂U, hqne, (ne_MS mA0 hmA0M q₁ (mem_union_right _ hq₁D2)).symm,
            (ne_MS mB0 hmB0M q₁ (mem_union_right _ hq₁D2)).symm, (ne_AB p₂ hp₂A q₁ hq₁B).symm⟩,
          ⟨(ne_D2_U q₂ hq₂D2 y₂ hy₂U).symm, (ne_MS mA0 hmA0M y₂ (mem_union_left D2 hy₂U)).symm,
            (ne_MS mB0 hmB0M y₂ (mem_union_left D2 hy₂U)).symm, (ne_D2_U p₂ hp₂D2 y₂ hy₂U).symm⟩,
          ⟨(ne_MS mA0 hmA0M q₂ (mem_union_right _ hq₂D2)).symm, (ne_MS mB0 hmB0M q₂ (mem_union_right _ hq₂D2)).symm,
            (ne_AB p₂ hp₂A q₂ hq₂B).symm⟩,
          ⟨hmA0_ne_mB0, ne_MS mA0 hmA0M p₂ (mem_union_right _ hp₂D2)⟩,
          ne_MS mB0 hmB0M p₂ (mem_union_right _ hp₂D2)⟩
    -- Dispatch on where the edge d₁ ~ d₂ lies in D2 = A ∪ B
    rcases mem_union.mp hd₁D2 with hd₁A | hd₁B <;> rcases mem_union.mp hd₂D2 with hd₂A | hd₂B
    · -- Both in A -> a₁ ~ a₂
      rw [hA_set] at hd₁A hd₂A; simp only [mem_insert, mem_singleton] at hd₁A hd₂A
      rcases hd₁A with h1 | h1 <;> (subst d₁; rcases hd₂A with h2 | h2 <;> subst d₂)
      · exact hd₁₂.ne rfl
      · exact kill_B1 hy₁D1 hy₂D1 hy₁_ne_y₂ rfl rfl rfl hAB_disj hA_set ha₁_ne_a₂ hB_set hb₁_ne_b₂ hd₁₂
      · exact kill_B1 hy₁D1 hy₂D1 hy₁_ne_y₂ rfl rfl rfl hAB_disj hA_set ha₁_ne_a₂ hB_set hb₁_ne_b₂ hd₁₂.symm
      · exact hd₁₂.ne rfl
    · -- d₁ ∈ A, d₂ ∈ B -> cross edge
      rw [hA_set] at hd₁A; rw [hB_set] at hd₂B; simp only [mem_insert, mem_singleton] at hd₁A hd₂B
      rcases hd₁A with h1 | h1 <;> (subst d₁; rcases hd₂B with h2 | h2 <;> subst d₂)
      · exact kill_B2 hA_set ha₁_ne_a₂ hB_set hb₁_ne_b₂ hd₁₂
      · exact kill_B2 hA_set ha₁_ne_a₂ (hB_set.trans (Finset.pair_comm b₁ b₂)) hb₁_ne_b₂.symm hd₁₂
      · exact kill_B2 (hA_set.trans (Finset.pair_comm a₁ a₂)) ha₁_ne_a₂.symm hB_set hb₁_ne_b₂ hd₁₂
      · exact kill_B2 (hA_set.trans (Finset.pair_comm a₁ a₂)) ha₁_ne_a₂.symm (hB_set.trans (Finset.pair_comm b₁ b₂)) hb₁_ne_b₂.symm hd₁₂
    · -- d₁ ∈ B, d₂ ∈ A -> cross edge
      rw [hB_set] at hd₁B; rw [hA_set] at hd₂A; simp only [mem_insert, mem_singleton] at hd₁B hd₂A
      rcases hd₂A with h1 | h1 <;> (subst d₂; rcases hd₁B with h2 | h2 <;> subst d₁)
      · exact kill_B2 hA_set ha₁_ne_a₂ hB_set hb₁_ne_b₂ hd₁₂.symm
      · exact kill_B2 hA_set ha₁_ne_a₂ (hB_set.trans (Finset.pair_comm b₁ b₂)) hb₁_ne_b₂.symm hd₁₂.symm
      · exact kill_B2 (hA_set.trans (Finset.pair_comm a₁ a₂)) ha₁_ne_a₂.symm hB_set hb₁_ne_b₂ hd₁₂.symm
      · exact kill_B2 (hA_set.trans (Finset.pair_comm a₁ a₂)) ha₁_ne_a₂.symm (hB_set.trans (Finset.pair_comm b₁ b₂)) hb₁_ne_b₂.symm hd₁₂.symm
    · -- Both in B -> b₁ ~ b₂
      rw [hB_set] at hd₁B hd₂B; simp only [mem_insert, mem_singleton] at hd₁B hd₂B
      rcases hd₁B with h1 | h1 <;> (subst d₁; rcases hd₂B with h2 | h2 <;> subst d₂)
      · exact hd₁₂.ne rfl
      · exact kill_B1 hy₂D1 hy₁D1 hy₁_ne_y₂.symm rfl rfl (union_comm B A) hAB_disj.symm hB_set hb₁_ne_b₂ hA_set ha₁_ne_a₂ hd₁₂
      · exact kill_B1 hy₂D1 hy₁D1 hy₁_ne_y₂.symm rfl rfl (union_comm B A) hAB_disj.symm hB_set hb₁_ne_b₂ hA_set ha₁_ne_a₂ hd₁₂.symm
      · exact hd₁₂.ne rfl

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ r hcard10 hcard12 hdegr hdeg _ _ _ _ hdeg3 hodd
  classical
  have h11 : Fintype.card V = 11 := by
    rcases hodd with ⟨k, hk⟩; omega
  by_contra hno
  by_cases hdist3 : ∀ w : V, ∃ p : G.Walk r w, p.length ≤ 3
  · exact core_11_diam3 h11 hdegr hdeg3 hno hdist3
  · push Not at hdist3
    rcases hdist3 with ⟨u, hu⟩
    have hdist : ∀ p : G.Walk u r, 4 ≤ p.length := fun p => by
      have := hu p.reverse; simp at this; omega
    have hr_not_U : r ∉ insert u (G.neighborFinset u) := by
      intro hrU
      rcases Finset.mem_insert.mp hrU with rfl | h
      · have := hdist .nil; simp at this
      · have := hdist (.cons ((SimpleGraph.mem_neighborFinset G u r).mp h) .nil); simp at this
    exact core_11 h11 hdegr hdeg hdist hr_not_U hno
