import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Proof of H1 for Erdos64.erdos_64.R3.H2.R2.H2.R1.H2.R1.H2.R1 (10 < |V| ≤ 12):
Every 2-connected graph on 11 or 12 vertices with deg(r) = 2, deg(x) ≥ 3 for x ≠ r,
high-degree vertices independent, N(r) all deg 3, and ∃ x ≠ r with deg(x) ≥ 4 contains
a cycle of length 2^k (k ≥ 2), specifically a C4 or C8.
Pure structural proof; no native_decide, no sorry, no axiom.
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

set_option maxHeartbeats 1200000 in
private lemma kill_m2 {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {r : V} {R W1 W2 : Finset V}
    (hW1_sub : W1 ⊆ R) (hW2_sub : W2 ⊆ R) (hW12_disj : Disjoint W1 W2)
    (hW1_card : W1.card = 2) (hW2_card : W2.card = 2)
    (hR_le : R.card ≤ 7)
    (hdegW1 : ∀ w ∈ W1, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card)
    (hdegW2 : ∀ w ∈ W2, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card)
    (hdegZ_d4 : (R \ (W1 ∪ W2)).card = 3 →
      (∀ z ∈ R \ (W1 ∪ W2), (z ≠ r → 3 ≤ (G.neighborFinset z ∩ R).card) ∧ 2 ≤ (G.neighborFinset z ∩ R).card) ∧
      (∀ S : Finset V, S ⊆ R → W1 ⊆ S → Disjoint S W2 → ∃ s ∈ S, ∃ t ∈ R \ S, G.Adj s t))
    (hZ2_or_d4 : ∀ z1 ∈ R \ (W1 ∪ W2), ∀ z2 ∈ R \ (W1 ∪ W2), z1 ≠ z2 →
      (∃ w1 ∈ W1, G.Adj w1 z1) → (∃ w2 ∈ W2, G.Adj w2 z2) →
      (R \ (W1 ∪ W2)).card = 2 →
      (((∀ z ∈ R \ (W1 ∪ W2), (z ≠ r → 3 ≤ (G.neighborFinset z ∩ R).card) ∧ 2 ≤ (G.neighborFinset z ∩ R).card) ∧
        (∀ S : Finset V, S ⊆ R → W1 ⊆ S → Disjoint S W2 → ∃ s ∈ S, ∃ t ∈ R \ S, G.Adj s t)) ∨ False))
    (hno2 : ∀ w1 ∈ W1, ∀ a ∈ R, ∀ w2 ∈ W2, w1 ≠ a → a ≠ w2 → G.Adj w1 a → G.Adj a w2 → False)
    (hno3 : ∀ w1 ∈ W1, ∀ a ∈ R, ∀ b ∈ R, ∀ w2 ∈ W2, w1 ≠ a → w1 ≠ b → a ≠ b → a ≠ w2 → b ≠ w2 →
      G.Adj w1 a → G.Adj a b → G.Adj b w2 → False)
    (hno4 : ∀ w1 ∈ W1, ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ w2 ∈ W2,
      w1 ≠ a → w1 ≠ b → w1 ≠ c → a ≠ b → a ≠ c → a ≠ w2 → b ≠ c → b ≠ w2 → c ≠ w2 →
      G.Adj w1 a → G.Adj a b → G.Adj b c → G.Adj c w2 → False) : False := by
  let Z : Finset V := R \ (W1 ∪ W2)
  have hZ_le3 : Z.card ≤ 3 := by
    dsimp only [Z]
    rw [card_sdiff_of_subset (union_subset hW1_sub hW2_sub), card_union_of_disjoint hW12_disj, hW1_card, hW2_card]
    omega
  have ne_W12 : ∀ a ∈ W1, ∀ b ∈ W2, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hW12_disj ha (h ▸ hb)
  have ne_ZW1 : ∀ z ∈ Z, ∀ w ∈ W1, z ≠ w := fun z hz w hw h => (mem_sdiff.mp hz).2 (mem_union_left W2 (h ▸ hw))
  have ne_ZW2 : ∀ z ∈ Z, ∀ w ∈ W2, z ≠ w := fun z hz w hw h => (mem_sdiff.mp hz).2 (mem_union_right W1 (h ▸ hw))
  let Z1a : Finset V := Z.filter (fun z => ∃ w ∈ W1, G.Adj w z)
  let Z1 : Finset V := Z.filter (fun z => z ∈ Z1a ∨ ∃ y ∈ Z1a, G.Adj y z)
  let Z2a : Finset V := Z.filter (fun z => ∃ w ∈ W2, G.Adj w z)
  let Z2 : Finset V := Z.filter (fun z => z ∈ Z2a ∨ ∃ y ∈ Z2a, G.Adj y z)
  have hZ1_no_W2 : ∀ z ∈ Z1, ∀ w2 ∈ W2, ¬ G.Adj z w2 := by
    intro z hz w2 hw2 hzw
    have hzZ : z ∈ Z := (mem_filter.mp hz).1
    have hzR : z ∈ R := (mem_sdiff.mp hzZ).1
    rcases (mem_filter.mp hz).2 with h1 | ⟨y, hy1, hyz⟩
    · rcases (mem_filter.mp h1).2 with ⟨w1, hw1, hw1z⟩
      exact hno2 w1 hw1 z hzR w2 hw2 (ne_ZW1 z hzZ w1 hw1).symm (ne_ZW2 z hzZ w2 hw2) hw1z hzw
    · have hyZ : y ∈ Z := (mem_filter.mp hy1).1
      have hyR : y ∈ R := (mem_sdiff.mp hyZ).1
      rcases (mem_filter.mp hy1).2 with ⟨w1, hw1, hw1y⟩
      exact hno3 w1 hw1 y hyR z hzR w2 hw2 (ne_ZW1 y hyZ w1 hw1).symm (ne_ZW1 z hzZ w1 hw1).symm
        hyz.ne (ne_ZW2 y hyZ w2 hw2) (ne_ZW2 z hzZ w2 hw2) hw1y hyz hzw
  have hZ12_disj : Disjoint Z1 Z2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzZ : z ∈ Z := (mem_filter.mp hz1).1
    have hzR : z ∈ R := (mem_sdiff.mp hzZ).1
    rcases (mem_filter.mp hz2).2 with h2a | ⟨y2, hy2a, hy2z⟩
    · rcases (mem_filter.mp h2a).2 with ⟨w2, hw2, hw2z⟩
      exact hZ1_no_W2 z hz1 w2 hw2 hw2z.symm
    · have hy2Z : y2 ∈ Z := (mem_filter.mp hy2a).1
      have hy2R : y2 ∈ R := (mem_sdiff.mp hy2Z).1
      rcases (mem_filter.mp hy2a).2 with ⟨w2, hw2, hw2y2⟩
      rcases (mem_filter.mp hz1).2 with h1a | ⟨y1, hy1a, hy1z⟩
      · rcases (mem_filter.mp h1a).2 with ⟨w1, hw1, hw1z⟩
        exact hno3 w1 hw1 z hzR y2 hy2R w2 hw2 (ne_ZW1 z hzZ w1 hw1).symm (ne_ZW1 y2 hy2Z w1 hw1).symm
          hy2z.ne.symm (ne_ZW2 z hzZ w2 hw2) (ne_ZW2 y2 hy2Z w2 hw2) hw1z hy2z.symm hw2y2.symm
      · have hy1Z : y1 ∈ Z := (mem_filter.mp hy1a).1
        have hy1R : y1 ∈ R := (mem_sdiff.mp hy1Z).1
        rcases (mem_filter.mp hy1a).2 with ⟨w1, hw1, hw1y1⟩
        by_cases hy12 : y1 = y2
        · subst y2; exact hno2 w1 hw1 y1 hy1R w2 hw2 (ne_ZW1 y1 hy1Z w1 hw1).symm (ne_ZW2 y1 hy1Z w2 hw2) hw1y1 hw2y2.symm
        · exact hno4 w1 hw1 y1 hy1R z hzR y2 hy2R w2 hw2
            (ne_ZW1 y1 hy1Z w1 hw1).symm (ne_ZW1 z hzZ w1 hw1).symm (ne_ZW1 y2 hy2Z w1 hw1).symm
            hy1z.ne hy12 (ne_ZW2 y1 hy1Z w2 hw2) hy2z.ne.symm (ne_ZW2 z hzZ w2 hw2) (ne_ZW2 y2 hy2Z w2 hw2)
            hw1y1 hy1z hy2z.symm hw2y2.symm
  have kill_no_Z_nbrs : ∀ (WA WB : Finset V),
      WA ⊆ R → WB ⊆ R → Disjoint WA WB → WA.card = 2 → WB.card = 2 →
      (∀ w ∈ WA, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card) →
      (∀ w ∈ WA, ∀ z ∈ R \ (WA ∪ WB), ¬ G.Adj w z) →
      (∀ w1 ∈ WA, ∀ a ∈ R, ∀ w2 ∈ WB, w1 ≠ a → a ≠ w2 → G.Adj w1 a → G.Adj a w2 → False) →
      (∀ w1 ∈ WA, ∀ a ∈ R, ∀ b ∈ R, ∀ w2 ∈ WB, w1 ≠ a → w1 ≠ b → a ≠ b → a ≠ w2 → b ≠ w2 →
        G.Adj w1 a → G.Adj a b → G.Adj b w2 → False) → False := by
    intro WA WB hWA hWB hWAB hWAc hWBc hdegA hnoZ h2 h3
    have ne_AB : ∀ a ∈ WA, ∀ b ∈ WB, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWAB ha (h ▸ hb)
    rcases Finset.card_eq_two.mp hWAc with ⟨u1, u2, hu12, hWA_eq⟩
    rcases Finset.card_eq_two.mp hWBc with ⟨v1, v2, hv12, hWB_eq⟩
    have hu1A : u1 ∈ WA := hWA_eq ▸ mem_insert_self u1 {u2}
    have hu2A : u2 ∈ WA := hWA_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
    have hv1B : v1 ∈ WB := hWB_eq ▸ mem_insert_self v1 {v2}
    have hv2B : v2 ∈ WB := hWB_eq ▸ mem_insert_of_mem (mem_singleton_self v2)
    have hnbr_sub : ∀ u ∈ WA, G.neighborFinset u ∩ R ⊆ WA ∪ WB := by
      intro u hu z hz
      have hzR := (mem_inter.mp hz).2
      by_contra hnot
      exact hnoZ u hu z (mem_sdiff.mpr ⟨hzR, hnot⟩) ((mem_neighborFinset G u z).mp (mem_inter.mp hz).1)
    have hex_edge : ∃ u ∈ WA, ∃ v ∈ WB, G.Adj u v := by
      by_cases h1r : u1 = r
      · have h2r : u2 ≠ r := fun h => hu12 (h1r.trans h.symm)
        have hge2 := (hdegA u2 hu2A).1 h2r
        have hnot_sub : ¬ G.neighborFinset u2 ∩ R ⊆ {u1} := by
          intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
        rcases Finset.not_subset.mp hnot_sub with ⟨v, hv, hv_ne⟩
        have hvAB := hnbr_sub u2 hu2A hv
        have huv : G.Adj u2 v := (mem_neighborFinset G u2 v).mp (mem_inter.mp hv).1
        rcases mem_union.mp hvAB with hvA | hvB
        · rw [hWA_eq] at hvA; simp only [mem_insert, mem_singleton] at hvA
          rcases hvA with h | h; exact False.elim (hv_ne (mem_singleton.mpr h)); exact False.elim (huv.ne h.symm)
        · exact ⟨u2, hu2A, v, hvB, huv⟩
      · have hge2 := (hdegA u1 hu1A).1 h1r
        have hnot_sub : ¬ G.neighborFinset u1 ∩ R ⊆ {u2} := by
          intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
        rcases Finset.not_subset.mp hnot_sub with ⟨v, hv, hv_ne⟩
        have hvAB := hnbr_sub u1 hu1A hv
        have huv : G.Adj u1 v := (mem_neighborFinset G u1 v).mp (mem_inter.mp hv).1
        rcases mem_union.mp hvAB with hvA | hvB
        · rw [hWA_eq] at hvA; simp only [mem_insert, mem_singleton] at hvA
          rcases hvA with h | h; exact False.elim (huv.ne h.symm); exact False.elim (hv_ne (mem_singleton.mpr h))
        · exact ⟨u1, hu1A, v, hvB, huv⟩
    rcases hex_edge with ⟨u, huA, v, hvB, huv⟩
    have hno_u12 : ¬ G.Adj u1 u2 := by
      intro h12
      rw [hWA_eq] at huA; simp only [mem_insert, mem_singleton] at huA
      rcases huA with h | h <;> subst u
      · exact h2 u2 hu2A u1 (hWA hu1A) v hvB hu12.symm (ne_AB u1 hu1A v hvB) h12.symm huv
      · exact h2 u1 hu1A u2 (hWA hu2A) v hvB hu12 (ne_AB u2 hu2A v hvB) h12 huv
    have hu1_sub : G.neighborFinset u1 ∩ R ⊆ WB := by
      intro z hz; rcases mem_union.mp (hnbr_sub u1 hu1A hz) with hzA | hzB
      · rw [hWA_eq] at hzA; simp only [mem_insert, mem_singleton] at hzA
        have huz := (mem_neighborFinset G u1 z).mp (mem_inter.mp hz).1
        rcases hzA with h | h <;> subst z; exact False.elim (huz.ne rfl); exact False.elim (hno_u12 huz)
      · exact hzB
    have hu2_sub : G.neighborFinset u2 ∩ R ⊆ WB := by
      intro z hz; rcases mem_union.mp (hnbr_sub u2 hu2A hz) with hzA | hzB
      · rw [hWA_eq] at hzA; simp only [mem_insert, mem_singleton] at hzA
        have huz := (mem_neighborFinset G u2 z).mp (mem_inter.mp hz).1
        rcases hzA with h | h <;> subst z; exact False.elim (hno_u12 huz.symm); exact False.elim (huz.ne rfl)
      · exact hzB
    have kill_full : ∀ (ua ub : V), ua ∈ WA → ub ∈ WA → ua ≠ ub →
        G.neighborFinset ua ∩ R = WB → (1 ≤ (G.neighborFinset ub ∩ R).card) → G.neighborFinset ub ∩ R ⊆ WB → False := by
      intro ua ub hua hub hne heq hpos hsub
      have hav1 : G.Adj ua v1 := (mem_neighborFinset G ua v1).mp (mem_inter.mp (heq ▸ hv1B)).1
      have hav2 : G.Adj ua v2 := (mem_neighborFinset G ua v2).mp (mem_inter.mp (heq ▸ hv2B)).1
      rcases Finset.card_pos.mp hpos with ⟨vb, hvb⟩
      have hbv : G.Adj ub vb := (mem_neighborFinset G ub vb).mp (mem_inter.mp hvb).1
      have hvbB : vb ∈ WB := hsub hvb
      rw [hWB_eq] at hvbB; simp only [mem_insert, mem_singleton] at hvbB
      rcases hvbB with h | h <;> subst vb
      · exact h3 ub hub v1 (hWB hv1B) ua (hWA hua) v2 hv2B
          (ne_AB ub hub v1 hv1B) hne.symm (ne_AB ua hua v1 hv1B).symm hv12 (ne_AB ua hua v2 hv2B)
          hbv hav1.symm hav2
      · exact h3 ub hub v2 (hWB hv2B) ua (hWA hua) v1 hv1B
          (ne_AB ub hub v2 hv2B) hne.symm (ne_AB ua hua v2 hv2B).symm hv12.symm (ne_AB ua hua v1 hv1B)
          hbv hav2.symm hav1
    by_cases h1r : u1 = r
    · have h2r : u2 ≠ r := fun h => hu12 (h1r.trans h.symm)
      have heq2 : G.neighborFinset u2 ∩ R = WB :=
        Finset.eq_of_subset_of_card_le hu2_sub (by rw [hWBc]; exact (hdegA u2 hu2A).1 h2r)
      exact kill_full u2 u1 hu2A hu1A hu12.symm heq2 (hdegA u1 hu1A).2 hu1_sub
    · have heq1 : G.neighborFinset u1 ∩ R = WB :=
        Finset.eq_of_subset_of_card_le hu1_sub (by rw [hWBc]; exact (hdegA u1 hu1A).1 h1r)
      exact kill_full u1 u2 hu1A hu2A hu12 heq1 (hdegA u2 hu2A).2 hu2_sub
  have hZ1a_sub : Z1a ⊆ Z1 := fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, Or.inl hz⟩
  have hZ2a_sub : Z2a ⊆ Z2 := fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, Or.inl hz⟩
  have hcard_sum : Z1.card + Z2.card ≤ 3 := by
    rw [← card_union_of_disjoint hZ12_disj]
    exact le_trans (card_le_card (union_subset (filter_subset _ Z) (filter_subset _ Z))) hZ_le3
  have kill_Z_one : ∀ (WA WB ZA : Finset V),
      WA ⊆ R → WB ⊆ R → Disjoint WA WB → WA.card = 2 → WB.card = 2 →
      ZA ⊆ R \ (WA ∪ WB) → ZA.card = 1 →
      (∀ z ∈ ZA, ∃ w ∈ WA, G.Adj w z) →
      (∀ w ∈ WA, ∀ z ∈ R \ (WA ∪ WB), G.Adj w z → z ∈ ZA) →
      (∀ z ∈ ZA, ∀ y ∈ R \ (WA ∪ WB), G.Adj z y → y ∈ ZA) →
      (∀ z ∈ ZA, ∀ wb ∈ WB, ¬ G.Adj z wb) →
      (∀ w ∈ WA, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card) →
      (∀ z ∈ ZA, (z ≠ r → 3 ≤ (G.neighborFinset z ∩ R).card) ∧ 2 ≤ (G.neighborFinset z ∩ R).card) →
      (∀ S : Finset V, S ⊆ R → WA ⊆ S → Disjoint S WB → ∃ s ∈ S, ∃ t ∈ R \ S, G.Adj s t) →
      (∀ w1 ∈ WA, ∀ a ∈ R, ∀ b ∈ R, ∀ w2 ∈ WB, w1 ≠ a → w1 ≠ b → a ≠ b → a ≠ w2 → b ≠ w2 →
        G.Adj w1 a → G.Adj a b → G.Adj b w2 → False) → False := by
    intro WA WB ZA hWA hWB hWAB hWAc _ hZA_sub hZAc _ hW_in_ZA hZ_closed hZ_noB _ hdegZA hconnA h3
    rcases Finset.card_eq_one.mp hZAc with ⟨z0, hz0_eq⟩
    have hz0 : z0 ∈ ZA := hz0_eq ▸ mem_singleton_self z0
    have hz0Z : z0 ∈ R \ (WA ∪ WB) := hZA_sub hz0
    have hz0R : z0 ∈ R := (mem_sdiff.mp hz0Z).1
    have ne_z0A : ∀ w ∈ WA, z0 ≠ w := fun w hw h => (mem_sdiff.mp hz0Z).2 (mem_union_left WB (h ▸ hw))
    have ne_z0B : ∀ w ∈ WB, z0 ≠ w := fun w hw h => (mem_sdiff.mp hz0Z).2 (mem_union_right WA (h ▸ hw))
    have ne_AB : ∀ a ∈ WA, ∀ b ∈ WB, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hWAB ha (h ▸ hb)
    have hz0_sub : G.neighborFinset z0 ∩ R ⊆ WA := by
      intro y hy; have hyR := (mem_inter.mp hy).2; have hzy := (mem_neighborFinset G z0 y).mp (mem_inter.mp hy).1
      by_cases hyA : y ∈ WA; · exact hyA
      by_cases hyB : y ∈ WB; · exact False.elim (hZ_noB z0 hz0 y hyB hzy)
      have hyZ : y ∈ R \ (WA ∪ WB) := mem_sdiff.mpr ⟨hyR, fun h => by rcases mem_union.mp h with h | h; exact hyA h; exact hyB h⟩
      have hyZA := hZ_closed z0 hz0 y hyZ hzy
      rw [hz0_eq] at hyZA; exact False.elim (hzy.ne (mem_singleton.mp hyZA).symm)
    have hz0_eq_WA : G.neighborFinset z0 ∩ R = WA :=
      Finset.eq_of_subset_of_card_le hz0_sub (by rw [hWAc]; exact (hdegZA z0 hz0).2)
    have hS_sub : WA ∪ ZA ⊆ R := union_subset hWA (Subset.trans hZA_sub sdiff_subset)
    have hS_disj : Disjoint (WA ∪ ZA) WB :=
      Finset.disjoint_left.mpr fun y hy hyB => by
        rcases mem_union.mp hy with h | h
        · exact Finset.disjoint_left.mp hWAB h hyB
        · exact (mem_sdiff.mp (hZA_sub h)).2 (mem_union_right WA hyB)
    rcases hconnA (WA ∪ ZA) hS_sub subset_union_left hS_disj with ⟨s, hsS, t, htRS, hst⟩
    have htR : t ∈ R := (mem_sdiff.mp htRS).1
    have ht_notS : t ∉ WA ∪ ZA := (mem_sdiff.mp htRS).2
    have htB : t ∈ WB := by
      by_contra ht_notB
      have htZ : t ∈ R \ (WA ∪ WB) := mem_sdiff.mpr ⟨htR, fun h => by rcases mem_union.mp h with h | h; exact ht_notS (mem_union_left ZA h); exact ht_notB h⟩
      rcases mem_union.mp hsS with hsA | hsZ
      · exact ht_notS (mem_union_right WA (hW_in_ZA s hsA t htZ hst))
      · exact ht_notS (mem_union_right WA (hZ_closed s hsZ t htZ hst))
    rcases mem_union.mp hsS with hsA | hsZ
    · rcases Finset.card_eq_two.mp hWAc with ⟨u1, u2, hu12, hWA_eq⟩
      have hu1A : u1 ∈ WA := hWA_eq ▸ mem_insert_self u1 {u2}
      have hu2A : u2 ∈ WA := hWA_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
      have hz0u1 : G.Adj z0 u1 := (mem_neighborFinset G z0 u1).mp (mem_inter.mp (hz0_eq_WA ▸ hu1A)).1
      have hz0u2 : G.Adj z0 u2 := (mem_neighborFinset G z0 u2).mp (mem_inter.mp (hz0_eq_WA ▸ hu2A)).1
      rw [hWA_eq] at hsA; simp only [mem_insert, mem_singleton] at hsA
      rcases hsA with h | h <;> subst s
      · exact h3 u2 hu2A z0 hz0R u1 (hWA hu1A) t htB
          (ne_z0A u2 hu2A).symm hu12.symm (ne_z0A u1 hu1A) (ne_z0B t htB) (ne_AB u1 hu1A t htB)
          hz0u2.symm hz0u1 hst
      · exact h3 u1 hu1A z0 hz0R u2 (hWA hu2A) t htB
          (ne_z0A u1 hu1A).symm hu12 (ne_z0A u2 hu2A) (ne_z0B t htB) (ne_AB u2 hu2A t htB)
          hz0u1.symm hz0u2 hst
    · exact hZ_noB s hsZ t htB hst
  by_cases hZ1_0 : Z1.card = 0
  · have hZ1_empty : Z1 = ∅ := Finset.card_eq_zero.mp hZ1_0
    refine kill_no_Z_nbrs W1 W2 hW1_sub hW2_sub hW12_disj hW1_card hW2_card hdegW1 ?_ hno2 hno3
    intro w hw z hz hwz
    have : z ∈ Z1 := mem_filter.mpr ⟨hz, Or.inl (mem_filter.mpr ⟨hz, ⟨w, hw, hwz⟩⟩)⟩
    rw [hZ1_empty] at this; exact notMem_empty z this
  · by_cases hZ2_0 : Z2.card = 0
    · have hZ2_empty : Z2 = ∅ := Finset.card_eq_zero.mp hZ2_0
      refine kill_no_Z_nbrs W2 W1 hW2_sub hW1_sub hW12_disj.symm hW2_card hW1_card hdegW2 ?_ ?_ ?_
      · intro w hw z hz hwz
        have hz' : z ∈ Z := by dsimp only [Z]; rwa [union_comm] at hz
        have : z ∈ Z2 := mem_filter.mpr ⟨hz', Or.inl (mem_filter.mpr ⟨hz', ⟨w, hw, hwz⟩⟩)⟩
        rw [hZ2_empty] at this; exact notMem_empty z this
      · intro w2 hw2 a ha w1 hw1 h1 h2 e1 e2; exact hno2 w1 hw1 a ha w2 hw2 h2.symm h1.symm e2.symm e1.symm
      · intro w2 hw2 a ha b hb w1 hw1 h1 h2 h3 h4 h5 e1 e2 e3
        exact hno3 w1 hw1 b hb a ha w2 hw2 h5.symm h4.symm h3.symm h2.symm h1.symm e3.symm e2.symm e1.symm
    · have hZ_ge2 : 2 ≤ Z.card := by
        have := card_le_card (union_subset (filter_subset _ Z : Z1 ⊆ Z) (filter_subset _ Z : Z2 ⊆ Z))
        rw [card_union_of_disjoint hZ12_disj] at this; omega
      have hstrong :
          (∀ z ∈ Z, (z ≠ r → 3 ≤ (G.neighborFinset z ∩ R).card) ∧ 2 ≤ (G.neighborFinset z ∩ R).card) ∧
          (∀ S : Finset V, S ⊆ R → W1 ⊆ S → Disjoint S W2 → ∃ s ∈ S, ∃ t ∈ R \ S, G.Adj s t) := by
        by_cases hZ3 : Z.card = 3
        · exact hdegZ_d4 hZ3
        · have hZ2 : Z.card = 2 := by omega
          have hZ1a_ne : Z1a.Nonempty := by
            rcases Finset.card_pos.mp (by omega : 0 < Z1.card) with ⟨z, hz⟩
            rcases (mem_filter.mp hz).2 with h | ⟨y, hy, _⟩; exact ⟨z, h⟩; exact ⟨y, hy⟩
          have hZ2a_ne : Z2a.Nonempty := by
            rcases Finset.card_pos.mp (by omega : 0 < Z2.card) with ⟨z, hz⟩
            rcases (mem_filter.mp hz).2 with h | ⟨y, hy, _⟩; exact ⟨z, h⟩; exact ⟨y, hy⟩
          rcases hZ1a_ne with ⟨z1, hz1a⟩; rcases hZ2a_ne with ⟨z2, hz2a⟩
          have hz1_ne : z1 ≠ z2 := fun h => Finset.disjoint_left.mp hZ12_disj (hZ1a_sub hz1a) (h ▸ hZ2a_sub hz2a)
          rcases hZ2_or_d4 z1 (mem_filter.mp hz1a).1 z2 (mem_filter.mp hz2a).1 hz1_ne
              (mem_filter.mp hz1a).2 (mem_filter.mp hz2a).2 hZ2 with h | h
          · exact h
          · exact False.elim h
      rcases hstrong with ⟨hdegZ_strong, hconn⟩
      have hZ1_or_Z2 : Z1.card = 1 ∨ Z2.card = 1 := by omega
      rcases hZ1_or_Z2 with h1 | h2
      · refine kill_Z_one W1 W2 Z1 hW1_sub hW2_sub hW12_disj hW1_card hW2_card (filter_subset _ Z) h1
          ?_ ?_ ?_ hZ1_no_W2 hdegW1 (fun z hz => hdegZ_strong z (mem_filter.mp hz).1) hconn hno3
        · intro z hz; rcases (mem_filter.mp hz).2 with h | ⟨y, hy, hyz⟩
          · exact (mem_filter.mp h).2
          · have hy1 : y ∈ Z1 := hZ1a_sub hy
            have heq : y = z := Finset.card_le_one.mp h1.le y hy1 z hz
            exact False.elim (hyz.ne heq)
        · intro w hw z hz hwz; exact mem_filter.mpr ⟨hz, Or.inl (mem_filter.mpr ⟨hz, ⟨w, hw, hwz⟩⟩)⟩
        · intro z hz y hy hzy
          rcases (mem_filter.mp hz).2 with h | ⟨x, hx, hxz⟩
          · exact mem_filter.mpr ⟨hy, Or.inr ⟨z, h, hzy⟩⟩
          · have heq : x = z := Finset.card_le_one.mp h1.le x (hZ1a_sub hx) z hz
            exact False.elim (hxz.ne heq)
      · have hconn2 : ∀ S : Finset V, S ⊆ R → W2 ⊆ S → Disjoint S W1 → ∃ s ∈ S, ∃ t ∈ R \ S, G.Adj s t := by
          intro S hSR hW2S hSW1
          have hT_sub : R \ S ⊆ R := sdiff_subset
          have hW1_T : W1 ⊆ R \ S := fun w hw => mem_sdiff.mpr ⟨hW1_sub hw, fun h => Finset.disjoint_left.mp hSW1 h hw⟩
          have hT_disj : Disjoint (R \ S) W2 := Finset.disjoint_left.mpr fun z hz hz2 => (mem_sdiff.mp hz).2 (hW2S hz2)
          rcases hconn (R \ S) hT_sub hW1_T hT_disj with ⟨t, htT, s, hsS', hts⟩
          have hsS : s ∈ S := by
            have hsR := (mem_sdiff.mp hsS').1
            by_contra hnot; exact (mem_sdiff.mp hsS').2 (mem_sdiff.mpr ⟨hsR, hnot⟩)
          exact ⟨s, hsS, t, htT, hts.symm⟩
        have hZ2_sub' : Z2 ⊆ R \ (W2 ∪ W1) := by rw [union_comm]; exact filter_subset _ Z
        refine kill_Z_one W2 W1 Z2 hW2_sub hW1_sub hW12_disj.symm hW2_card hW1_card hZ2_sub' h2
          ?_ ?_ ?_ ?_ hdegW2 (fun z hz => hdegZ_strong z (mem_filter.mp hz).1) hconn2 ?_
        · intro z hz; rcases (mem_filter.mp hz).2 with h | ⟨y, hy, hyz⟩
          · exact (mem_filter.mp h).2
          · exact False.elim (hyz.ne (Finset.card_le_one.mp h2.le y (hZ2a_sub hy) z hz))
        · intro w hw z hz hwz
          have hz' : z ∈ Z := by dsimp only [Z]; rwa [union_comm] at hz
          exact mem_filter.mpr ⟨hz', Or.inl (mem_filter.mpr ⟨hz', ⟨w, hw, hwz⟩⟩)⟩
        · intro z hz y hy hzy
          have hy' : y ∈ Z := by dsimp only [Z]; rwa [union_comm] at hy
          rcases (mem_filter.mp hz).2 with h | ⟨x, hx, hxz⟩
          · exact mem_filter.mpr ⟨hy', Or.inr ⟨z, h, hzy⟩⟩
          · exact False.elim (hxz.ne (Finset.card_le_one.mp h2.le x (hZ2a_sub hx) z hz))
        · intro z hz w1 hw1 hzw
          exact Finset.disjoint_left.mp hZ12_disj
            (mem_filter.mpr ⟨(mem_filter.mp hz).1, Or.inl (mem_filter.mpr ⟨(mem_filter.mp hz).1, ⟨w1, hw1, hzw.symm⟩⟩)⟩) hz
        · intro w2 hw2 a ha b hb w1 hw1 h1' h2' h3' h4' h5' e1 e2 e3
          exact hno3 w1 hw1 b hb a ha w2 hw2 h5'.symm h4'.symm h3'.symm h2'.symm h1'.symm e3.symm e2.symm e1.symm

set_option maxHeartbeats 1200000 in
private lemma kill_m1 {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {r : V} {R W U : Finset V}
    (hW_sub : W ⊆ R) (hU_sub : U ⊆ R) (hWU_disj : Disjoint W U)
    (hW_card : W.card = 2) (hU_card : U.card = 4)
    (hR_le : R.card ≤ 7)
    (hW_indep : ∀ w1 ∈ W, ∀ w2 ∈ W, ¬ G.Adj w1 w2)
    (hr_mem : r ∈ R)
    (hdeg_WU : ∀ x ∈ W ∪ U,
      (x ≠ r → 2 ≤ (G.neighborFinset x ∩ R).card) ∧
      (x = r → (G.neighborFinset x ∩ R).card = 1) ∧
      1 ≤ (G.neighborFinset x ∩ R).card)
    (hdeg_Z : ∀ z ∈ R \ (W ∪ U),
      (z ≠ r → 3 ≤ (G.neighborFinset z ∩ R).card) ∧
      2 ≤ (G.neighborFinset z ∩ R).card)
    (hno3 : ∀ w ∈ W, ∀ a ∈ R, ∀ b ∈ R, ∀ u ∈ U,
      w ≠ a → w ≠ b → w ≠ u → a ≠ b → a ≠ u → b ≠ u →
      G.Adj w a → G.Adj a b → G.Adj b u → False)
    (hno4 : ∀ w ∈ W, ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ u ∈ U,
      w ≠ a → w ≠ b → w ≠ c → w ≠ u → a ≠ b → a ≠ c → a ≠ u → b ≠ c → b ≠ u → c ≠ u →
      G.Adj w a → G.Adj a b → G.Adj b c → G.Adj c u → False) : False := by
  rcases Finset.card_eq_two.mp hW_card with ⟨w1, w2, hw12, hW_eq⟩
  have hw1W : w1 ∈ W := hW_eq ▸ mem_insert_self w1 {w2}
  have hw2W : w2 ∈ W := hW_eq ▸ mem_insert_of_mem (mem_singleton_self w2)
  have ne_WU : ∀ w ∈ W, ∀ u ∈ U, w ≠ u := fun w hw u hu h => Finset.disjoint_left.mp hWU_disj hw (h ▸ hu)
  let Z : Finset V := R \ (W ∪ U)
  have hZ_le1 : Z.card ≤ 1 := by
    dsimp only [Z]
    rw [card_sdiff_of_subset (union_subset hW_sub hU_sub), card_union_of_disjoint hWU_disj, hW_card, hU_card]
    omega
  by_cases hZ0 : Z.card = 0
  · -- Case |Z| = 0: R = W ∪ U
    have hR_eq : R = W ∪ U := by
      have hsub : W ∪ U ⊆ R := union_subset hW_sub hU_sub
      have hZ_emp : Z = ∅ := Finset.card_eq_zero.mp hZ0
      exact Finset.Subset.antisymm (fun x hx => by
        by_contra hnot
        have : x ∈ Z := mem_sdiff.mpr ⟨hx, hnot⟩
        rw [hZ_emp] at this; exact notMem_empty x this) hsub
    have hW_nbr_U : ∀ w ∈ W, G.neighborFinset w ∩ R ⊆ U := by
      intro w hw x hx
      have hxR : x ∈ R := (mem_inter.mp hx).2
      have hwx : G.Adj w x := (mem_neighborFinset G w x).mp (mem_inter.mp hx).1
      rw [hR_eq] at hxR
      rcases mem_union.mp hxR with hxW | hxU
      · exact False.elim (hW_indep w hw x hxW hwx)
      · exact hxU
    -- A(w1) and A(w2) are disjoint!
    have hA_disj : Disjoint (G.neighborFinset w1 ∩ R) (G.neighborFinset w2 ∩ R) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have huU : u ∈ U := hW_nbr_U w1 hw1W hu1
      have hw1u : G.Adj w1 u := (mem_neighborFinset G w1 u).mp (mem_inter.mp hu1).1
      have hw2u : G.Adj w2 u := (mem_neighborFinset G w2 u).mp (mem_inter.mp hu2).1
      have kill_other : ∀ (wa wb : V), wa ∈ W → wb ∈ W → wa ≠ wb → G.Adj wa u → G.Adj wb u →
          2 ≤ (G.neighborFinset wa ∩ R).card → False := by
        intro wa wb hwa hwb hab hau hbu hge2
        have hnot_sub : ¬ G.neighborFinset wa ∩ R ⊆ {u} := by
          intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
        rcases Finset.not_subset.mp hnot_sub with ⟨u', hu', hu'_ne⟩
        have hu'U : u' ∈ U := hW_nbr_U wa hwa hu'
        have hau' : G.Adj wa u' := (mem_neighborFinset G wa u').mp (mem_inter.mp hu').1
        have huu' : u ≠ u' := fun h => hu'_ne (mem_singleton.mpr h.symm)
        exact hno3 wb hwb u (hU_sub huU) wa (hW_sub hwa) u' hu'U
          (ne_WU wb hwb u huU) hab.symm (ne_WU wb hwb u' hu'U)
          (ne_WU wa hwa u huU).symm huu' (ne_WU wa hwa u' hu'U)
          hbu hau.symm hau'
      by_cases h1r : w1 = r
      · exact kill_other w2 w1 hw2W hw1W hw12.symm hw2u hw1u ((hdeg_WU w2 (mem_union_left U hw2W)).1 (fun h => hw12 (h1r.trans h.symm)))
      · exact kill_other w1 w2 hw1W hw2W hw12 hw1u hw2u ((hdeg_WU w1 (mem_union_left U hw1W)).1 h1r)
    -- Claim 1: if w ∈ W, u1 ∈ U, u2 ∈ U with w ~ u1 ~ u2, then N_R(u2) ⊆ {w, u1}
    have hclaim1 : ∀ (w w' u1 u2 : V), w ∈ W → w' ∈ W → w ≠ w' → u1 ∈ U → u2 ∈ U →
        G.Adj w u1 → G.Adj u1 u2 → G.neighborFinset u2 ∩ R ⊆ {w, u1} := by
      intro w w' u1 u2 hw hw' hww' hu1 hu2 hwu1 hu12 x hx
      have hxR : x ∈ R := (mem_inter.mp hx).2
      have hu2x : G.Adj u2 x := (mem_neighborFinset G u2 x).mp (mem_inter.mp hx).1
      rw [hR_eq] at hxR
      rcases mem_union.mp hxR with hxW | hxU
      · have hwx_cases : x = w ∨ x = w' := by
          have hw0 := hw; have hw'0 := hw'
          rw [hW_eq] at hw0 hw'0 hxW
          simp only [mem_insert, mem_singleton] at hw0 hw'0 hxW
          rcases hw0 with rfl | rfl <;> rcases hw'0 with rfl | rfl <;> rcases hxW with rfl | rfl <;> tauto
        rcases hwx_cases with hx_eq | hx_eq <;> subst x
        · exact mem_insert_self w {u1}
        · -- x = w': impossible!
          exfalso
          by_cases hw'2 : 2 ≤ (G.neighborFinset w' ∩ R).card
          · have hnot_sub : ¬ G.neighborFinset w' ∩ R ⊆ {u2} := by
              intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
            rcases Finset.not_subset.mp hnot_sub with ⟨u3, hu3, hu3_ne⟩
            have hu3U : u3 ∈ U := hW_nbr_U w' hw' hu3
            have hw'u3 : G.Adj w' u3 := (mem_neighborFinset G w' u3).mp (mem_inter.mp hu3).1
            have hu23 : u2 ≠ u3 := fun h => hu3_ne (mem_singleton.mpr h.symm)
            by_cases h13 : u1 = u3
            · subst u3
              exact hno3 w hw u1 (hU_sub hu1) w' (hW_sub hw') u2 hu2
                (ne_WU w hw u1 hu1) hww' (ne_WU w hw u2 hu2)
                (ne_WU w' hw' u1 hu1).symm hu12.ne (ne_WU w' hw' u2 hu2)
                hwu1 hw'u3.symm hu2x.symm
            · exact hno4 w hw u1 (hU_sub hu1) u2 (hU_sub hu2) w' (hW_sub hw') u3 hu3U
                (ne_WU w hw u1 hu1) (ne_WU w hw u2 hu2) hww' (ne_WU w hw u3 hu3U)
                hu12.ne (ne_WU w' hw' u1 hu1).symm h13 (ne_WU w' hw' u2 hu2).symm hu23 (ne_WU w' hw' u3 hu3U)
                hwu1 hu12 hu2x hw'u3
          · -- deg_R(w') < 2, so w' = r, so w ≠ r, so deg_R(w) ≥ 2!
            have hw'r : w' = r := by
              by_contra hne; exact hw'2 ((hdeg_WU w' (mem_union_left U hw')).1 hne)
            have hwr : w ≠ r := fun h => hww' (h.trans hw'r.symm)
            have hw2 : 2 ≤ (G.neighborFinset w ∩ R).card := (hdeg_WU w (mem_union_left U hw)).1 hwr
            have hnot_sub : ¬ G.neighborFinset w ∩ R ⊆ {u1} := by
              intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
            rcases Finset.not_subset.mp hnot_sub with ⟨u3, hu3, hu3_ne⟩
            have hu3U : u3 ∈ U := hW_nbr_U w hw hu3
            have hwu3 : G.Adj w u3 := (mem_neighborFinset G w u3).mp (mem_inter.mp hu3).1
            have hu13 : u1 ≠ u3 := fun h => hu3_ne (mem_singleton.mpr h.symm)
            by_cases h23 : u2 = u3
            · subst u3
              exact hno3 w' hw' u2 (hU_sub hu2) w (hW_sub hw) u1 hu1
                (ne_WU w' hw' u2 hu2) hww'.symm (ne_WU w' hw' u1 hu1)
                (ne_WU w hw u2 hu2).symm hu12.ne.symm (ne_WU w hw u1 hu1)
                hu2x.symm hwu3.symm hwu1
            · exact hno4 w' hw' u2 (hU_sub hu2) u1 (hU_sub hu1) w (hW_sub hw) u3 hu3U
                (ne_WU w' hw' u2 hu2) (ne_WU w' hw' u1 hu1) hww'.symm (ne_WU w' hw' u3 hu3U)
                hu12.ne.symm (ne_WU w hw u2 hu2).symm h23 (ne_WU w hw u1 hu1).symm hu13 (ne_WU w hw u3 hu3U)
                hu2x.symm hu12.symm hwu1.symm hwu3
      · by_cases h1x : x = u1
        · subst x; exact mem_insert_of_mem (mem_singleton_self u1)
        · exact False.elim (hno3 w hw u1 (hU_sub hu1) u2 (hU_sub hu2) x hxU
            (ne_WU w hw u1 hu1) (ne_WU w hw u2 hu2) (ne_WU w hw x hxU)
            hu12.ne (Ne.symm h1x) hu2x.ne hwu1 hu12 hu2x)
    -- Helper: if w ∈ W, u ∈ N_R(w) with u ≠ r, then u has a neighbor u2 ∈ U
    have hex_U_nbr : ∀ (w w' u : V), w ∈ W → w' ∈ W → w ≠ w' → u ∈ G.neighborFinset w ∩ R → u ≠ r →
        ∃ u2 ∈ U, G.Adj u u2 := by
      intro w w' u hw hw' hww' hu hur
      have huU : u ∈ U := hW_nbr_U w hw hu
      have hge2 := (hdeg_WU u (mem_union_right W huU)).1 hur
      have hnot_sub : ¬ G.neighborFinset u ∩ R ⊆ {w} := by
        intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
      rcases Finset.not_subset.mp hnot_sub with ⟨y, hy, hy_ne⟩
      have hyR : y ∈ R := (mem_inter.mp hy).2
      have huy : G.Adj u y := (mem_neighborFinset G u y).mp (mem_inter.mp hy).1
      rw [hR_eq] at hyR
      rcases mem_union.mp hyR with hyW | hyU
      · have hyw' : y = w' := by
          rw [hW_eq] at hw hw' hyW; simp only [mem_insert, mem_singleton] at hw hw' hyW
          have hyw : y ≠ w := fun h => hy_ne (mem_singleton.mpr h)
          rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> rcases hyW with rfl | rfl <;> tauto
        subst y
        have hu_in_w' : u ∈ G.neighborFinset w' ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G w' u).mpr huy.symm, hU_sub huU⟩
        rw [hW_eq] at hw hw'; simp only [mem_insert, mem_singleton] at hw hw'
        rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
        · exact False.elim (hww' rfl)
        · exact False.elim (Finset.disjoint_left.mp hA_disj hu hu_in_w')
        · exact False.elim (Finset.disjoint_left.mp hA_disj hu_in_w' hu)
        · exact False.elim (hww' rfl)
      · exact ⟨y, hyU, huy⟩
    -- Now case split on r ∈ W vs r ∈ U!
    have hrWU : r ∈ W ∪ U := hR_eq ▸ hr_mem
    rcases mem_union.mp hrWU with hrW | hrU
    · -- r ∈ W: pick w' = other vertex in W
      have kill_rW : ∀ (wa wb : V), wa ∈ W → wb ∈ W → wa ≠ wb → wa = r → False := by
        intro wa wb hwa hwb hab har
        rcases Finset.card_pos.mp (hdeg_WU wa (mem_union_left U hwa)).2.2 with ⟨u1, hu1⟩
        have hu1U : u1 ∈ U := hW_nbr_U wa hwa hu1
        have hu1r : u1 ≠ r := fun h => (ne_WU wa hwa u1 hu1U) (har.trans h.symm)
        rcases hex_U_nbr wa wb u1 hwa hwb hab hu1 hu1r with ⟨u2, hu2U, hu12⟩
        have hu2r : u2 ≠ r := fun h => (ne_WU wa hwa u2 hu2U) (har.trans h.symm)
        have hsub := hclaim1 wa wb u1 u2 hwa hwb hab hu1U hu2U ((mem_neighborFinset G wa u1).mp (mem_inter.mp hu1).1) hu12
        have hge2 := (hdeg_WU u2 (mem_union_right W hu2U)).1 hu2r
        have heq : G.neighborFinset u2 ∩ R = {wa, u1} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_pair (ne_WU wa hwa u1 hu1U)]; exact hge2)
        have hwa_u2 : G.Adj u2 wa := (mem_neighborFinset G u2 wa).mp (mem_inter.mp (heq ▸ mem_insert_self wa {u1})).1
        have hu2_in_wa : u2 ∈ G.neighborFinset wa ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G wa u2).mpr hwa_u2.symm, hU_sub hu2U⟩
        have hcard1 := (hdeg_WU wa (mem_union_left U hwa)).2.1 har
        have := Finset.card_le_one.mp hcard1.le u1 hu1 u2 hu2_in_wa
        exact hu12.ne this
      rw [hW_eq] at hrW; simp only [mem_insert, mem_singleton] at hrW
      rcases hrW with h | h
      · exact kill_rW w1 w2 hw1W hw2W hw12 h.symm
      · exact kill_rW w2 w1 hw2W hw1W hw12.symm h.symm
    · -- r ∈ U: both w1 ≠ r and w2 ≠ r, so |A(w1)| ≥ 2 and |A(w2)| ≥ 2, hence U = A(w1) ∪ A(w2) and |A(w1)| = |A(w2)| = 2
      have hw1r : w1 ≠ r := ne_WU w1 hw1W r hrU
      have hw2r : w2 ≠ r := ne_WU w2 hw2W r hrU
      have hc1 : 2 ≤ (G.neighborFinset w1 ∩ R).card := (hdeg_WU w1 (mem_union_left U hw1W)).1 hw1r
      have hc2 : 2 ≤ (G.neighborFinset w2 ∩ R).card := (hdeg_WU w2 (mem_union_left U hw2W)).1 hw2r
      have hunion_sub : (G.neighborFinset w1 ∩ R) ∪ (G.neighborFinset w2 ∩ R) ⊆ U :=
        union_subset (hW_nbr_U w1 hw1W) (hW_nbr_U w2 hw2W)
      have hunion_card : ((G.neighborFinset w1 ∩ R) ∪ (G.neighborFinset w2 ∩ R)).card ≤ 4 := by
        rw [← hU_card]; exact card_le_card hunion_sub
      rw [card_union_of_disjoint hA_disj] at hunion_card
      have hc1_eq : (G.neighborFinset w1 ∩ R).card = 2 := by omega
      have hc2_eq : (G.neighborFinset w2 ∩ R).card = 2 := by omega
      have hunion_eq : (G.neighborFinset w1 ∩ R) ∪ (G.neighborFinset w2 ∩ R) = U :=
        Finset.eq_of_subset_of_card_le hunion_sub (by rw [card_union_of_disjoint hA_disj, hU_card]; omega)
      have kill_rA : ∀ (wa wb : V), wa ∈ W → wb ∈ W → wa ≠ wb →
          r ∈ G.neighborFinset wa ∩ R → (G.neighborFinset wa ∩ R).card = 2 → False := by
        intro wa wb hwa hwb hab hrA hcard2
        rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, hA_eq⟩
        have hother : ∃ u ∈ G.neighborFinset wa ∩ R, u ≠ r ∧ G.neighborFinset wa ∩ R = {r, u} := by
          rw [hA_eq] at hrA; simp only [mem_insert, mem_singleton] at hrA
          rcases hrA with hrx | hry
          · subst x; exact ⟨y, hA_eq ▸ mem_insert_of_mem (mem_singleton_self y), hxy.symm, hA_eq⟩
          · subst y; exact ⟨x, hA_eq ▸ mem_insert_self x {r}, hxy, by rw [hA_eq, pair_comm]⟩
        rcases hother with ⟨u, huA, hur, hA_ru⟩
        have huU : u ∈ U := hW_nbr_U wa hwa huA
        rcases hex_U_nbr wa wb u hwa hwb hab huA hur with ⟨u2, hu2U, huu2⟩
        by_cases hu2r : u2 = r
        · subst u2
          have hwa_r : G.Adj r wa := ((mem_neighborFinset G wa r).mp (mem_inter.mp hrA).1).symm
          have hwa_in : wa ∈ G.neighborFinset r ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G r wa).mpr hwa_r, hW_sub hwa⟩
          have hu_in : u ∈ G.neighborFinset r ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G r u).mpr huu2.symm, hU_sub huU⟩
          have hcard1 := (hdeg_WU r (mem_union_right W hrU)).2.1 rfl
          exact (ne_WU wa hwa u huU) (Finset.card_le_one.mp hcard1.le wa hwa_in u hu_in)
        · have hsub := hclaim1 wa wb u u2 hwa hwb hab huU hu2U ((mem_neighborFinset G wa u).mp (mem_inter.mp huA).1) huu2
          have hge2 := (hdeg_WU u2 (mem_union_right W hu2U)).1 hu2r
          have heq : G.neighborFinset u2 ∩ R = {wa, u} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_pair (ne_WU wa hwa u huU)]; exact hge2)
          have hwa_u2 : G.Adj u2 wa := (mem_neighborFinset G u2 wa).mp (mem_inter.mp (heq ▸ mem_insert_self wa {u})).1
          have hu2_in_A : u2 ∈ G.neighborFinset wa ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G wa u2).mpr hwa_u2.symm, hU_sub hu2U⟩
          rw [hA_ru] at hu2_in_A; simp only [mem_insert, mem_singleton] at hu2_in_A
          rcases hu2_in_A with h | h
          · exact hu2r h
          · exact huu2.ne h.symm
      rw [← hunion_eq] at hrU
      rcases mem_union.mp hrU with hr1 | hr2
      · exact kill_rA w1 w2 hw1W hw2W hw12 hr1 hc1_eq
      · exact kill_rA w2 w1 hw2W hw1W hw12.symm hr2 hc2_eq
  · -- Case |Z| = 1: Z = {z0}, R = W ∪ U ∪ {z0}
    have hZ1 : Z.card = 1 := by omega
    rcases Finset.card_eq_one.mp hZ1 with ⟨z0, hz0_eq⟩
    have hz0Z : z0 ∈ Z := hz0_eq ▸ mem_singleton_self z0
    have hz0R : z0 ∈ R := (mem_sdiff.mp hz0Z).1
    have ne_z0W : ∀ w ∈ W, z0 ≠ w := fun w hw h => (mem_sdiff.mp hz0Z).2 (mem_union_left U (h ▸ hw))
    have ne_z0U : ∀ u ∈ U, z0 ≠ u := fun u hu h => (mem_sdiff.mp hz0Z).2 (mem_union_right W (h ▸ hu))
    have hR_part : ∀ x ∈ R, x ∈ W ∨ x ∈ U ∨ x = z0 := by
      intro x hx
      by_cases hWU : x ∈ W ∪ U
      · rcases mem_union.mp hWU with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · have hxZ : x ∈ Z := mem_sdiff.mpr ⟨hx, hWU⟩
        rw [hz0_eq] at hxZ; exact Or.inr (Or.inr (mem_singleton.mp hxZ))
    let NU : Finset V := G.neighborFinset z0 ∩ U
    let NW : Finset V := G.neighborFinset z0 ∩ W
    have hNz0_eq : G.neighborFinset z0 ∩ R = NW ∪ NU := by
      ext x; simp only [mem_inter, mem_union, NW, NU]
      constructor
      · rintro ⟨hadj, hxR⟩
        rcases hR_part x hxR with h | h | hxz0
        · exact Or.inl ⟨hadj, h⟩
        · exact Or.inr ⟨hadj, h⟩
        · subst x; exact False.elim (((mem_neighborFinset G z0 z0).mp hadj).ne rfl)
      · rintro (⟨hadj, h⟩ | ⟨hadj, h⟩)
        · exact ⟨hadj, hW_sub h⟩
        · exact ⟨hadj, hU_sub h⟩
    have hNWU_disj : Disjoint NW NU := Disjoint.mono inter_subset_right inter_subset_right hWU_disj
    have hNz0_card : (G.neighborFinset z0 ∩ R).card = NW.card + NU.card := by
      rw [hNz0_eq, card_union_of_disjoint hNWU_disj]
    by_cases hNU2 : 2 ≤ NU.card
    · -- Case 1: |NU| ≥ 2! Then NO u ∈ NU has any neighbor in W!
      have hNU_no_W : ∀ u ∈ NU, ∀ w ∈ W, ¬ G.Adj w u := by
        intro u hu w hw hwu
        have huU : u ∈ U := (mem_inter.mp hu).2
        have hz0u : G.Adj z0 u := (mem_neighborFinset G z0 u).mp (mem_inter.mp hu).1
        have hnot_sub : ¬ NU ⊆ {u} := by
          intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
        rcases Finset.not_subset.mp hnot_sub with ⟨u2, hu2, hu2_ne⟩
        have hu2U : u2 ∈ U := (mem_inter.mp hu2).2
        have hz0u2 : G.Adj z0 u2 := (mem_neighborFinset G z0 u2).mp (mem_inter.mp hu2).1
        have hu12 : u ≠ u2 := fun h => hu2_ne (mem_singleton.mpr h.symm)
        exact hno3 w hw u (hU_sub huU) z0 hz0R u2 hu2U
          (ne_WU w hw u huU) (ne_z0W w hw).symm (ne_WU w hw u2 hu2U)
          (ne_z0U u huU).symm hu12 (ne_z0U u2 hu2U)
          hwu hz0u.symm hz0u2
      -- Also NO w ∈ W can be adjacent to z0! (Since some u ∈ NU is ≠ r, has a U-neighbor y, giving w - z0 - u - y)
      have hNW_empty : NW = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hwNW
        have hwW : w ∈ W := (mem_inter.mp hwNW).2
        have hz0w : G.Adj z0 w := (mem_neighborFinset G z0 w).mp (mem_inter.mp hwNW).1
        have hex_u : ∃ u ∈ NU, u ≠ r := by
          by_contra hall; push Not at hall
          have hsub : NU ⊆ {r} := fun u hu => mem_singleton.mpr (hall u hu)
          have := card_le_card hsub; rw [card_singleton] at this; omega
        rcases hex_u with ⟨u, huNU, hur⟩
        have huU : u ∈ U := (mem_inter.mp huNU).2
        have hz0u : G.Adj z0 u := (mem_neighborFinset G z0 u).mp (mem_inter.mp huNU).1
        have hge2 := (hdeg_WU u (mem_union_right W huU)).1 hur
        have hnot_sub : ¬ G.neighborFinset u ∩ R ⊆ {z0} := by
          intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
        rcases Finset.not_subset.mp hnot_sub with ⟨y, hy, hy_ne⟩
        have hyR : y ∈ R := (mem_inter.mp hy).2
        have huy : G.Adj u y := (mem_neighborFinset G u y).mp (mem_inter.mp hy).1
        have hyU : y ∈ U := by
          rcases hR_part y hyR with hyW | hyU | hyz0
          · exact False.elim (hNU_no_W u huNU y hyW huy.symm)
          · exact hyU
          · subst y; exact False.elim (hy_ne (mem_singleton_self z0))
        exact hno3 w hwW z0 hz0R u (hU_sub huU) y hyU
          (ne_z0W w hwW).symm (ne_WU w hwW u huU) (ne_WU w hwW y hyU)
          (ne_z0U u huU) (ne_z0U y hyU) huy.ne
          hz0w.symm hz0u huy
      -- So EVERY w ∈ W has N_R(w) ⊆ U \ NU!
      have hW_sub_Urest : ∀ w ∈ W, G.neighborFinset w ∩ R ⊆ U \ NU := by
        intro w hw x hx
        have hxR : x ∈ R := (mem_inter.mp hx).2
        have hwx : G.Adj w x := (mem_neighborFinset G w x).mp (mem_inter.mp hx).1
        rcases hR_part x hxR with hxW | hxU | hxz0
        · exact False.elim (hW_indep w hw x hxW hwx)
        · refine mem_sdiff.mpr ⟨hxU, fun hxNU => hNU_no_W x hxNU w hw hwx⟩
        · subst x; have : w ∈ NW := mem_inter.mpr ⟨(mem_neighborFinset G z0 w).mpr hwx.symm, hw⟩
          rw [hNW_empty] at this; exact False.elim (notMem_empty w this)
      by_cases hNU3 : 3 ≤ NU.card
      · -- |U \ NU| ≤ 1, so deg_R(w1) ≤ 1 and deg_R(w2) ≤ 1, impossible!
        have hUrest_le1 : (U \ NU).card ≤ 1 := by
          have hsub : NU ⊆ U := inter_subset_right
          rw [card_sdiff_of_subset hsub, hU_card]; omega
        by_cases h1r : w1 = r
        · have h2r : w2 ≠ r := fun h => hw12 (h1r.trans h.symm)
          have := (hdeg_WU w2 (mem_union_left U hw2W)).1 h2r
          have := card_le_card (hW_sub_Urest w2 hw2W); omega
        · have := (hdeg_WU w1 (mem_union_left U hw1W)).1 h1r
          have := card_le_card (hW_sub_Urest w1 hw1W); omega
      · -- |NU| = 2, and |NW| = 0, so deg_R(z0) = 2, hence z0 = r!
        have hNU_eq2 : NU.card = 2 := by omega
        have hNW_eq0 : NW.card = 0 := by rw [hNW_empty]; rfl
        have hz0r : z0 = r := by
          by_contra hne
          have := (hdeg_Z z0 hz0Z).1 hne
          omega
        have hw1r : w1 ≠ r := fun h => (ne_z0W w1 hw1W) (hz0r.trans h.symm)
        have hw2r : w2 ≠ r := fun h => (ne_z0W w2 hw2W) (hz0r.trans h.symm)
        have hUrest_eq2 : (U \ NU).card = 2 := by
          rw [card_sdiff_of_subset inter_subset_right, hU_card, hNU_eq2]
        have heq1 : G.neighborFinset w1 ∩ R = U \ NU :=
          Finset.eq_of_subset_of_card_le (hW_sub_Urest w1 hw1W) (by rw [hUrest_eq2]; exact (hdeg_WU w1 (mem_union_left U hw1W)).1 hw1r)
        have heq2 : G.neighborFinset w2 ∩ R = U \ NU :=
          Finset.eq_of_subset_of_card_le (hW_sub_Urest w2 hw2W) (by rw [hUrest_eq2]; exact (hdeg_WU w2 (mem_union_left U hw2W)).1 hw2r)
        rcases Finset.card_eq_two.mp hUrest_eq2 with ⟨u3, u4, hu34, hUrest_eq⟩
        have hu3_in : u3 ∈ U \ NU := hUrest_eq ▸ mem_insert_self u3 {u4}
        have hu4_in : u4 ∈ U \ NU := hUrest_eq ▸ mem_insert_of_mem (mem_singleton_self u4)
        have hu3U : u3 ∈ U := (mem_sdiff.mp hu3_in).1
        have hu4U : u4 ∈ U := (mem_sdiff.mp hu4_in).1
        have hw1u3 : G.Adj w1 u3 := (mem_neighborFinset G w1 u3).mp (mem_inter.mp (heq1 ▸ hu3_in)).1
        have hw2u3 : G.Adj w2 u3 := (mem_neighborFinset G w2 u3).mp (mem_inter.mp (heq2 ▸ hu3_in)).1
        have hw2u4 : G.Adj w2 u4 := (mem_neighborFinset G w2 u4).mp (mem_inter.mp (heq2 ▸ hu4_in)).1
        exact hno3 w1 hw1W u3 (hU_sub hu3U) w2 (hW_sub hw2W) u4 hu4U
          (ne_WU w1 hw1W u3 hu3U) hw12 (ne_WU w1 hw1W u4 hu4U)
          (ne_WU w2 hw2W u3 hu3U).symm hu34 (ne_WU w2 hw2W u4 hu4U)
          hw1u3 hw2u3.symm hw2u4
    · -- Case 2: |NU| ≤ 1!
      have hNU_le1 : NU.card ≤ 1 := by omega
      have hNW_le2 : NW.card ≤ 2 := by rw [← hW_card]; exact card_le_card inter_subset_right
      have hNz0_ge2 : 2 ≤ (G.neighborFinset z0 ∩ R).card := (hdeg_Z z0 hz0Z).2
      -- Helper: if NW = W (both w1 and w2 adjacent to z0), instant contradiction!
      have kill_NW_full : NW.card = 2 → False := by
        intro hNW2
        have hNW_eq : NW = W := Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hW_card, hNW2])
        have hz0w1 : G.Adj z0 w1 := (mem_neighborFinset G z0 w1).mp (mem_inter.mp (hNW_eq ▸ hw1W)).1
        have hz0w2 : G.Adj z0 w2 := (mem_neighborFinset G z0 w2).mp (mem_inter.mp (hNW_eq ▸ hw2W)).1
        have kill_w : ∀ (wa wb : V), wa ∈ W → wb ∈ W → wa ≠ wb → G.Adj z0 wa → G.Adj z0 wb → wa ≠ r → False := by
          intro wa wb hwa hwb hab hzwa hzwb hwar
          have hge2 := (hdeg_WU wa (mem_union_left U hwa)).1 hwar
          have hnot_sub : ¬ G.neighborFinset wa ∩ R ⊆ {z0} := by
            intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
          rcases Finset.not_subset.mp hnot_sub with ⟨u, hu, hu_ne⟩
          have huR : u ∈ R := (mem_inter.mp hu).2
          have hwau : G.Adj wa u := (mem_neighborFinset G wa u).mp (mem_inter.mp hu).1
          have huU : u ∈ U := by
            rcases hR_part u huR with huW | huU | huz0
            · exact False.elim (hW_indep wa hwa u huW hwau)
            · exact huU
            · subst u; exact False.elim (hu_ne (mem_singleton_self z0))
          exact hno3 wb hwb z0 hz0R wa (hW_sub hwa) u huU
            (ne_z0W wb hwb).symm hab.symm (ne_WU wb hwb u huU)
            (ne_z0W wa hwa) (ne_z0U u huU) (ne_WU wa hwa u huU)
            hzwb.symm hzwa hwau
        by_cases h1r : w1 = r
        · exact kill_w w2 w1 hw2W hw1W hw12.symm hz0w2 hz0w1 (fun h => hw12 (h1r.trans h.symm))
        · exact kill_w w1 w2 hw1W hw2W hw12 hz0w1 hz0w2 h1r
      by_cases hNW2 : NW.card = 2
      · exact kill_NW_full hNW2
      · -- NW.card = 1, NU.card = 1, so deg_R(z0) = 2, hence z0 = r!
        have hNW1 : NW.card = 1 := by omega
        have hNU1 : NU.card = 1 := by omega
        have hz0r : z0 = r := by
          by_contra hne
          have := (hdeg_Z z0 hz0Z).1 hne
          omega
        have hWU_ge2 : ∀ x ∈ W ∪ U, 2 ≤ (G.neighborFinset x ∩ R).card := fun x hx =>
          (hdeg_WU x hx).1 (fun h => (mem_sdiff.mp hz0Z).2 (hz0r.trans h.symm ▸ hx))
        rcases Finset.card_eq_one.mp hNW1 with ⟨wa, hwa_eq⟩
        rcases Finset.card_eq_one.mp hNU1 with ⟨u1, hu1_eq⟩
        have hwaNW : wa ∈ NW := hwa_eq ▸ mem_singleton_self wa
        have hu1NU : u1 ∈ NU := hu1_eq ▸ mem_singleton_self u1
        have hwaW : wa ∈ W := (mem_inter.mp hwaNW).2
        have hu1U : u1 ∈ U := (mem_inter.mp hu1NU).2
        have hz0wa : G.Adj z0 wa := (mem_neighborFinset G z0 wa).mp (mem_inter.mp hwaNW).1
        have hz0u1 : G.Adj z0 u1 := (mem_neighborFinset G z0 u1).mp (mem_inter.mp hu1NU).1
        -- Pick wb = other vertex of W
        have hex_wb : ∃ wb ∈ W, wa ≠ wb ∧ W = {wa, wb} := by
          rw [hW_eq] at hwaW; simp only [mem_insert, mem_singleton] at hwaW
          rcases hwaW with rfl | rfl
          · exact ⟨w2, hw2W, hw12, hW_eq⟩
          · exact ⟨w1, hw1W, hw12.symm, by rw [hW_eq, pair_comm]⟩
        rcases hex_wb with ⟨wb, hwbW, hab, hW_ab⟩
        have hwb_no_z0 : ¬ G.Adj wb z0 := by
          intro h
          have : wb ∈ NW := mem_inter.mpr ⟨(mem_neighborFinset G z0 wb).mpr h.symm, hwbW⟩
          rw [hwa_eq] at this; exact hab (mem_singleton.mp this).symm
        have hU_no_z0 : ∀ u ∈ U, u ≠ u1 → ¬ G.Adj u z0 := by
          intro u hu hne h
          have : u ∈ NU := mem_inter.mpr ⟨(mem_neighborFinset G z0 u).mpr h.symm, hu⟩
          rw [hu1_eq] at this; exact hne (mem_singleton.mp this)
        -- u1 has NO neighbor in U \ {u1} (else wa - z0 - u1 - u2 is len 3!)
        have hu1_no_U : ∀ u ∈ U, ¬ G.Adj u1 u := by
          intro u hu h
          exact hno3 wa hwaW z0 hz0R u1 (hU_sub hu1U) u hu
            (ne_z0W wa hwaW).symm (ne_WU wa hwaW u1 hu1U) (ne_WU wa hwaW u hu)
            (ne_z0U u1 hu1U) (ne_z0U u hu) h.ne
            hz0wa.symm hz0u1 h
        -- u1 cannot be adjacent to wb (else wb has another neighbor u2 ∈ U \ {u1}, giving wa - z0 - u1 - wb - u2 len 4!)
        have hu1_no_wb : ¬ G.Adj u1 wb := by
          intro h
          have hge2 := hWU_ge2 wb (mem_union_left U hwbW)
          have hnot_sub : ¬ G.neighborFinset wb ∩ R ⊆ {u1} := by
            intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
          rcases Finset.not_subset.mp hnot_sub with ⟨u2, hu2, hu2_ne⟩
          have hu2R : u2 ∈ R := (mem_inter.mp hu2).2
          have hwbu2 : G.Adj wb u2 := (mem_neighborFinset G wb u2).mp (mem_inter.mp hu2).1
          have hu2U : u2 ∈ U := by
            rcases hR_part u2 hu2R with hW' | hU' | rfl
            · exact False.elim (hW_indep wb hwbW u2 hW' hwbu2)
            · exact hU'
            · exact False.elim (hwb_no_z0 hwbu2)
          have hu12 : u1 ≠ u2 := fun h' => hu2_ne (mem_singleton.mpr h'.symm)
          exact hno4 wa hwaW z0 hz0R u1 (hU_sub hu1U) wb (hW_sub hwbW) u2 hu2U
            (ne_z0W wa hwaW).symm (ne_WU wa hwaW u1 hu1U) hab (ne_WU wa hwaW u2 hu2U)
            (ne_z0U u1 hu1U) (ne_z0W wb hwbW) (ne_z0U u2 hu2U)
            (ne_WU wb hwbW u1 hu1U).symm hu12 (ne_WU wb hwbW u2 hu2U)
            hz0wa.symm hz0u1 h hwbu2
        -- Now wb has N_R(wb) ⊆ U' := U \ {u1} (card 3), and deg_R(wb) ≥ 2, so wb has two neighbors u2, u3 ∈ U'!
        let U' : Finset V := U.erase u1
        have hU'_card : U'.card = 3 := by rw [card_erase_of_mem hu1U, hU_card]
        have hwb_sub : G.neighborFinset wb ∩ R ⊆ U' := by
          intro x hx
          have hxR : x ∈ R := (mem_inter.mp hx).2
          have hwbx : G.Adj wb x := (mem_neighborFinset G wb x).mp (mem_inter.mp hx).1
          rcases hR_part x hxR with hW' | hU' | rfl
          · exact False.elim (hW_indep wb hwbW x hW' hwbx)
          · exact mem_erase.mpr ⟨fun h => hu1_no_wb (h ▸ hwbx.symm), hU'⟩
          · exact False.elim (hwb_no_z0 hwbx)
        have hwb_ge2 := hWU_ge2 wb (mem_union_left U hwbW)
        rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset wb ∩ R).card) with ⟨u2, hu2_in, u3, hu3_in, hu23⟩
        have hu2U' : u2 ∈ U' := hwb_sub hu2_in
        have hu3U' : u3 ∈ U' := hwb_sub hu3_in
        have hu2U : u2 ∈ U := (mem_erase.mp hu2U').2
        have hu3U : u3 ∈ U := (mem_erase.mp hu3U').2
        have hu2_ne_u1 : u2 ≠ u1 := (mem_erase.mp hu2U').1
        have hu3_ne_u1 : u3 ≠ u1 := (mem_erase.mp hu3U').1
        have hwbu2 : G.Adj wb u2 := (mem_neighborFinset G wb u2).mp (mem_inter.mp hu2_in).1
        have hwbu3 : G.Adj wb u3 := (mem_neighborFinset G wb u3).mp (mem_inter.mp hu3_in).1
        -- Pick the 3rd element u4 of U' \ {u2, u3}
        have hU'_rem : (U' \ {u2, u3}).card = 1 := by
          rw [card_sdiff_of_subset (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hu2U'; exact hu3U'),
            card_pair hu23, hU'_card]
        rcases Finset.card_eq_one.mp hU'_rem with ⟨u4, hu4_eq⟩
        have hu4_in : u4 ∈ U' \ {u2, u3} := hu4_eq ▸ mem_singleton_self u4
        have hu4U' : u4 ∈ U' := (mem_sdiff.mp hu4_in).1
        have hu4U : u4 ∈ U := (mem_erase.mp hu4U').2
        have hu4_ne_u1 : u4 ≠ u1 := (mem_erase.mp hu4U').1
        have hu4_ne_u2 : u4 ≠ u2 := fun h => (mem_sdiff.mp hu4_in).2 (by rw [h]; exact mem_insert_self u2 {u3})
        have hu4_ne_u3 : u4 ≠ u3 := fun h => (mem_sdiff.mp hu4_in).2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self u3))
        have hU'_eq : U' = {u2, u3, u4} := by
          ext x; constructor
          · intro hx
            by_cases h23 : x ∈ ({u2, u3} : Finset V)
            · simp only [mem_insert, mem_singleton] at h23 ⊢; tauto
            · have hx4 : x ∈ U' \ {u2, u3} := mem_sdiff.mpr ⟨hx, h23⟩
              rw [hu4_eq] at hx4; simp only [mem_insert, mem_singleton]; exact Or.inr (Or.inr (mem_singleton.mp hx4))
          · intro hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exact hu2U'; exact hu3U'; exact hu4U'
        -- Neither u2 nor u3 can be adjacent to wa (else wa - u2 - wb - u3 is len 3!)
        have hu2_no_wa : ¬ G.Adj u2 wa := fun h =>
          hno3 wa hwaW u2 (hU_sub hu2U) wb (hW_sub hwbW) u3 hu3U
            (ne_WU wa hwaW u2 hu2U) hab (ne_WU wa hwaW u3 hu3U)
            (ne_WU wb hwbW u2 hu2U).symm hu23 (ne_WU wb hwbW u3 hu3U)
            h.symm hwbu2.symm hwbu3
        have hu3_no_wa : ¬ G.Adj u3 wa := fun h =>
          hno3 wa hwaW u3 (hU_sub hu3U) wb (hW_sub hwbW) u2 hu2U
            (ne_WU wa hwaW u3 hu3U) hab (ne_WU wa hwaW u2 hu2U)
            (ne_WU wb hwbW u3 hu3U).symm hu23.symm (ne_WU wb hwbW u2 hu2U)
            h.symm hwbu3.symm hwbu2
        -- Look at u2: deg_R(u2) ≥ 2, N_R(u2) ⊆ {wb, u3, u4}, so u2 ~ u3 or u2 ~ u4!
        have hu2_nbrs : G.neighborFinset u2 ∩ R ⊆ {wb, u3, u4} := by
          intro x hx
          have hxR := (mem_inter.mp hx).2
          have hu2x := (mem_neighborFinset G u2 x).mp (mem_inter.mp hx).1
          rcases hR_part x hxR with hW' | hU' | rfl
          · rw [hW_ab] at hW'; simp only [mem_insert, mem_singleton] at hW'
            rcases hW' with hx | hx <;> subst x
            · exact False.elim (hu2_no_wa hu2x)
            · exact mem_insert_self wb {u3, u4}
          · by_cases hx1 : x = u1
            · subst x; exact False.elim (hu1_no_U u2 hu2U hu2x.symm)
            · have hxU' : x ∈ U' := mem_erase.mpr ⟨hx1, hU'⟩
              rw [hU'_eq] at hxU'; simp only [mem_insert, mem_singleton] at hxU' ⊢
              rcases hxU' with rfl | rfl | rfl
              · exact False.elim (hu2x.ne rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          · exact False.elim (hU_no_z0 u2 hu2U hu2_ne_u1 hu2x)
        have hu2_ge2 := hWU_ge2 u2 (mem_union_right W hu2U)
        have hnot_wb : ¬ G.neighborFinset u2 ∩ R ⊆ {wb} := by
          intro hs; have := card_le_card hs; rw [card_singleton] at this; omega
        rcases Finset.not_subset.mp hnot_wb with ⟨y, hy, hy_ne⟩
        have hy_in := hu2_nbrs hy
        have hu2y : G.Adj u2 y := (mem_neighborFinset G u2 y).mp (mem_inter.mp hy).1
        simp only [mem_insert, mem_singleton] at hy_in
        rcases hy_in with hy_eq | hy_eq | hy_eq <;> subst y
        · exact hy_ne (mem_singleton_self wb)
        · -- u2 ~ u3! Look at u4 (deg_R(u4) ≥ 2): u4 ≁ u2, u4 ≁ u3, u4 ≁ u1, u4 ≁ z0, so N_R(u4) = {wa, wb}!
          have hu4_sub : G.neighborFinset u4 ∩ R ⊆ {wa, wb} := by
            intro x hx
            have hxR := (mem_inter.mp hx).2
            have hu4x := (mem_neighborFinset G u4 x).mp (mem_inter.mp hx).1
            rcases hR_part x hxR with hW' | hU' | rfl
            · exact hW_ab ▸ hW'
            · by_cases hx1 : x = u1
              · subst x; exact False.elim (hu1_no_U u4 hu4U hu4x.symm)
              · have hxU' : x ∈ U' := mem_erase.mpr ⟨hx1, hU'⟩
                rw [hU'_eq] at hxU'; simp only [mem_insert, mem_singleton] at hxU'
                rcases hxU' with hx_eq | hx_eq | hx_eq <;> subst x
                · exact False.elim (hno3 wb hwbW u3 (hU_sub hu3U) u2 (hU_sub hu2U) u4 hu4U
                    (ne_WU wb hwbW u3 hu3U) (ne_WU wb hwbW u2 hu2U) (ne_WU wb hwbW u4 hu4U)
                    hu23.symm hu4_ne_u3.symm hu4_ne_u2.symm hwbu3 hu2y.symm hu4x.symm)
                · exact False.elim (hno3 wb hwbW u2 (hU_sub hu2U) u3 (hU_sub hu3U) u4 hu4U
                    (ne_WU wb hwbW u2 hu2U) (ne_WU wb hwbW u3 hu3U) (ne_WU wb hwbW u4 hu4U)
                    hu23 hu4_ne_u2.symm hu4_ne_u3.symm hwbu2 hu2y hu4x.symm)
                · exact False.elim (hu4x.ne rfl)
            · exact False.elim (hU_no_z0 u4 hu4U hu4_ne_u1 hu4x)
          have hu4_eqW : G.neighborFinset u4 ∩ R = {wa, wb} :=
            Finset.eq_of_subset_of_card_le hu4_sub (by rw [card_pair hab]; exact hWU_ge2 u4 (mem_union_right W hu4U))
          have hu4wa : G.Adj u4 wa := (mem_neighborFinset G u4 wa).mp (mem_inter.mp (hu4_eqW ▸ mem_insert_self wa {wb})).1
          have hu4wb : G.Adj u4 wb := (mem_neighborFinset G u4 wb).mp (mem_inter.mp (hu4_eqW ▸ mem_insert_of_mem (mem_singleton_self wb))).1
          exact hno3 wa hwaW u4 (hU_sub hu4U) wb (hW_sub hwbW) u2 hu2U
            (ne_WU wa hwaW u4 hu4U) hab (ne_WU wa hwaW u2 hu2U)
            (ne_WU wb hwbW u4 hu4U).symm hu4_ne_u2 (ne_WU wb hwbW u2 hu2U)
            hu4wa.symm hu4wb hwbu2
        · -- u2 ~ u4! Look at u4 (deg_R(u4) ≥ 2): u4 ≁ u3, u4 ≁ wa, u4 ≁ u1, u4 ≁ z0 -> so u4 ~ wb!
          -- And then look at u3 (deg_R(u3) ≥ 2): u3 ≁ wa, u3 ≁ u4, u3 ≁ u1, u3 ≁ z0 -> so u3 ~ u2 -> wb - u3 - u2 - u4 len 3!
          have hu4_no_u3 : ¬ G.Adj u4 u3 := fun h =>
            hno3 wb hwbW u2 (hU_sub hu2U) u4 (hU_sub hu4U) u3 hu3U
              (ne_WU wb hwbW u2 hu2U) (ne_WU wb hwbW u4 hu4U) (ne_WU wb hwbW u3 hu3U)
              hu4_ne_u2.symm hu23 hu4_ne_u3 hwbu2 hu2y h
          have hu3_sub : G.neighborFinset u3 ∩ R ⊆ {wb, u2} := by
            intro x hx
            have hxR := (mem_inter.mp hx).2
            have hu3x := (mem_neighborFinset G u3 x).mp (mem_inter.mp hx).1
            rcases hR_part x hxR with hW' | hU' | rfl
            · rw [hW_ab] at hW'; simp only [mem_insert, mem_singleton] at hW'
              rcases hW' with hx_eq | hx_eq <;> subst x
              · exact False.elim (hu3_no_wa hu3x)
              · exact mem_insert_self wb {u2}
            · by_cases hx1 : x = u1
              · subst x; exact False.elim (hu1_no_U u3 hu3U hu3x.symm)
              · have hxU' : x ∈ U' := mem_erase.mpr ⟨hx1, hU'⟩
                rw [hU'_eq] at hxU'; simp only [mem_insert, mem_singleton] at hxU'
                rcases hxU' with hx_eq | hx_eq | hx_eq <;> subst x
                · exact mem_insert_of_mem (mem_singleton_self u2)
                · exact False.elim (hu3x.ne rfl)
                · exact False.elim (hu4_no_u3 hu3x.symm)
            · exact False.elim (hU_no_z0 u3 hu3U hu3_ne_u1 hu3x)
          have hu3_eq : G.neighborFinset u3 ∩ R = {wb, u2} :=
            Finset.eq_of_subset_of_card_le hu3_sub (by rw [card_pair (ne_WU wb hwbW u2 hu2U)]; exact hWU_ge2 u3 (mem_union_right W hu3U))
          have hu3u2 : G.Adj u3 u2 := (mem_neighborFinset G u3 u2).mp (mem_inter.mp (hu3_eq ▸ mem_insert_of_mem (mem_singleton_self u2))).1
          exact hno3 wb hwbW u3 (hU_sub hu3U) u2 (hU_sub hu2U) u4 hu4U
            (ne_WU wb hwbW u3 hu3U) (ne_WU wb hwbW u2 hu2U) (ne_WU wb hwbW u4 hu4U)
            hu23.symm hu4_ne_u3.symm hu4_ne_u2.symm hwbu3 hu3u2 hu2y

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ r hcard10 hcard12 hdegr hdeg h2conn hindep hnr _ hbig
  classical
  by_contra hno
  rcases hbig with ⟨v, hvr, hdv4⟩
  let N : Finset V := G.neighborFinset v
  let R : Finset V := Finset.univ \ insert v N
  have hvN : v ∉ N := fun h => ((mem_neighborFinset G v v).mp h).ne rfl
  have hrN : r ∉ N := by
    intro hr
    have := hnr v ((mem_neighborFinset G v r).mp hr).symm
    omega
  have hrR : r ∈ R := mem_sdiff.mpr ⟨mem_univ r, by simp [hvr.symm, hrN]⟩
  have hN_card : N.card = G.degree v := G.card_neighborFinset_eq_degree (v := v)
  have hR_card : R.card = Fintype.card V - 1 - N.card := by
    dsimp only [R]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hvN]
    omega
  have hR_le : R.card ≤ 11 - N.card := by omega
  -- Every u ∈ N has degree 3
  have hN_deg3 : ∀ u ∈ N, G.degree u = 3 := by
    intro u hu
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
    have hur : u ≠ r := fun h => hrN (h ▸ hu)
    have hge3 : 3 ≤ G.degree u := hdeg u hur
    rcases hindep v u hvu with hv3 | hu3
    · omega
    · omega
  -- Every u ∈ N has at most 1 neighbor in N (C4-free)
  have hN_deg1 : ∀ u ∈ N, (G.neighborFinset u ∩ N).card ≤ 1 := by
    intro u hu
    by_contra hgt
    rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ N).card) with ⟨u1, hu1, u2, hu2, h12⟩
    have hvu1 : G.Adj v u1 := (mem_neighborFinset G v u1).mp (mem_inter.mp hu1).2
    have hvu2 : G.Adj v u2 := (mem_neighborFinset G v u2).mp (mem_inter.mp hu2).2
    have huu1 : G.Adj u u1 := (mem_neighborFinset G u u1).mp (mem_inter.mp hu1).1
    have huu2 : G.Adj u u2 := (mem_neighborFinset G u u2).mp (mem_inter.mp hu2).1
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
    exact no_c4_of_no_pow2_cycle hno hvu1 huu1.symm huu2 hvu2.symm hvu.ne h12
  -- Pairwise disjoint R-neighborhoods of vertices in N (C4-free)
  have hNR_disj : ∀ u1 ∈ N, ∀ u2 ∈ N, u1 ≠ u2 → Disjoint (G.neighborFinset u1 ∩ R) (G.neighborFinset u2 ∩ R) := by
    intro u1 hu1 u2 hu2 h12
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have hwR : w ∈ R := (mem_inter.mp hw1).2
    have hvw : v ≠ w := fun h => (mem_sdiff.mp hwR).2 (h ▸ mem_insert_self v N)
    exact no_c4_of_no_pow2_cycle hno
      ((mem_neighborFinset G v u1).mp hu1)
      ((mem_neighborFinset G u1 w).mp (mem_inter.mp hw1).1)
      ((mem_neighborFinset G u2 w).mp (mem_inter.mp hw2).1).symm
      ((mem_neighborFinset G v u2).mp hu2).symm hvw h12
  -- For u ∈ N, deg_R(u) + deg_N(u) = 2
  have hN_split : ∀ u ∈ N, (G.neighborFinset u ∩ R).card + (G.neighborFinset u ∩ N).card = 2 := by
    intro u hu
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
    have hv_in : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hvu.symm
    have hpart : G.neighborFinset u = insert v ((G.neighborFinset u ∩ R) ∪ (G.neighborFinset u ∩ N)) := by
      ext x; simp only [mem_insert, mem_union, mem_inter]
      constructor
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · by_cases hxN : x ∈ N
          · exact Or.inr (Or.inr ⟨hx, hxN⟩)
          · exact Or.inr (Or.inl ⟨hx, mem_sdiff.mpr ⟨mem_univ x, by simp [hxv, hxN]⟩⟩)
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
        · exact hv_in
        · exact hx
        · exact hx
    have hdisj_RN : Disjoint (G.neighborFinset u ∩ R) (G.neighborFinset u ∩ N) :=
      Finset.disjoint_left.mpr fun x hxR hxN => (mem_sdiff.mp (mem_inter.mp hxR).2).2 (mem_insert_of_mem (mem_inter.mp hxN).2)
    have hv_not : v ∉ (G.neighborFinset u ∩ R) ∪ (G.neighborFinset u ∩ N) := by
      simp only [mem_union, mem_inter, not_or]; constructor
      · intro h; exact (mem_sdiff.mp h.2).2 (mem_insert_self v N)
      · intro h; exact hvN h.2
    have h3 : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree]; exact hN_deg3 u hu
    rw [hpart, card_insert_of_notMem hv_not, card_union_of_disjoint hdisj_RN] at h3
    omega
  -- Matched vertices M in N
  let M : Finset V := N.filter (fun u => (G.neighborFinset u ∩ N).card = 1)
  have hM_sub : M ⊆ N := filter_subset _ N
  have hM_R1 : ∀ u ∈ M, (G.neighborFinset u ∩ R).card = 1 := fun u hu => by
    have := hN_split u (hM_sub hu); have := (mem_filter.mp hu).2; omega
  have hNM_R2 : ∀ u ∈ N \ M, (G.neighborFinset u ∩ R).card = 2 := fun u hu => by
    have huN := (mem_sdiff.mp hu).1
    have hle1 := hN_deg1 u huN
    have hne1 : (G.neighborFinset u ∩ N).card ≠ 1 := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huN, h⟩)
    have := hN_split u huN; omega
  -- Counting bound: M.card + 2 * (N.card - M.card) ≤ R.card
  have hsum_le : M.card + 2 * (N.card - M.card) ≤ R.card := by
    have hbi_sub : N.biUnion (fun u => G.neighborFinset u ∩ R) ⊆ R :=
      biUnion_subset.mpr fun u _ => inter_subset_right
    have hbi_card : (N.biUnion (fun u => G.neighborFinset u ∩ R)).card = ∑ u ∈ N, (G.neighborFinset u ∩ R).card :=
      card_biUnion (fun u1 hu1 u2 hu2 h12 => hNR_disj u1 hu1 u2 hu2 h12)
    have hle := card_le_card hbi_sub
    rw [hbi_card] at hle
    have hsum_eq : ∑ u ∈ N, (G.neighborFinset u ∩ R).card = M.card + 2 * (N.card - M.card) := by
      have hpartN : N = M ∪ (N \ M) := (union_sdiff_of_subset hM_sub).symm
      conv_lhs => rw [hpartN]
      rw [sum_union disjoint_sdiff]
      have h1 : ∑ u ∈ M, (G.neighborFinset u ∩ R).card = M.card := by
        rw [sum_congr rfl (fun u hu => hM_R1 u hu), sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ u ∈ N \ M, (G.neighborFinset u ∩ R).card = 2 * (N.card - M.card) := by
        rw [sum_congr rfl (fun u hu => hNM_R2 u hu), sum_const, smul_eq_mul, card_sdiff_of_subset hM_sub, mul_comm]
      rw [h1, h2]
    omega
  have hM_le_N : M.card ≤ N.card := card_le_card hM_sub
  have hN_45 : N.card = 4 ∨ N.card = 5 := by omega
  -- Helper: extract unique partner in M for any u ∈ M
  have get_partner : ∀ u ∈ M, ∃ u' ∈ M, u ≠ u' ∧ G.Adj u u' ∧ (∀ x ∈ N, G.Adj u x ↔ x = u') := by
    intro u hu
    have h1 : (G.neighborFinset u ∩ N).card = 1 := (mem_filter.mp hu).2
    rcases Finset.card_eq_one.mp h1 with ⟨u', hu'_eq⟩
    have hu'_in : u' ∈ G.neighborFinset u ∩ N := hu'_eq ▸ mem_singleton_self u'
    have hu'N : u' ∈ N := (mem_inter.mp hu'_in).2
    have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (mem_inter.mp hu'_in).1
    have hu'M : u' ∈ M := by
      refine mem_filter.mpr ⟨hu'N, ?_⟩
      have hle := hN_deg1 u' hu'N
      have hpos : 0 < (G.neighborFinset u' ∩ N).card := Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset G u' u).mpr huu'.symm, hM_sub hu⟩⟩
      omega
    refine ⟨u', hu'M, huu'.ne, huu', fun x hxN => ⟨fun hux => ?_, fun h => h ▸ huu'⟩⟩
    have : x ∈ G.neighborFinset u ∩ N := mem_inter.mpr ⟨(mem_neighborFinset G u x).mpr hux, hxN⟩
    rw [hu'_eq] at this; exact mem_singleton.mp this
  -- Helper: R-degree of x ∈ R
  have hdegR_with_N : ∀ x ∈ R, (∃ u ∈ N, G.Adj u x) → (G.neighborFinset x ∩ R).card = G.degree x - 1 := by
    intro x hxR ⟨u, huN, hux⟩
    have hxv : ¬ G.Adj x v := fun h => (mem_sdiff.mp hxR).2 (mem_insert_of_mem ((mem_neighborFinset G v x).mpr h.symm))
    have hpart : G.neighborFinset x = insert u (G.neighborFinset x ∩ R) := by
      ext y; simp only [mem_insert, mem_inter]
      constructor
      · intro hy
        have hxy := (mem_neighborFinset G x y).mp hy
        by_cases hyN : y ∈ N
        · by_cases hyu : y = u
          · exact Or.inl hyu
          · exact False.elim (Finset.disjoint_left.mp (hNR_disj u huN y hyN (Ne.symm hyu))
              (mem_inter.mpr ⟨(mem_neighborFinset G u x).mpr hux, hxR⟩)
              (mem_inter.mpr ⟨(mem_neighborFinset G y x).mpr hxy.symm, hxR⟩))
        · by_cases hyv : y = v
          · subst y; exact False.elim (hxv hxy)
          · exact Or.inr ⟨hy, mem_sdiff.mpr ⟨mem_univ y, by simp [hyv, hyN]⟩⟩
      · rintro (hy | ⟨hy, _⟩)
        · subst y; exact (mem_neighborFinset G x u).mpr hux.symm
        · exact hy
    have hu_not : u ∉ G.neighborFinset x ∩ R := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_insert_of_mem huN)
    have hd : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree (v := x)
    rw [hpart, card_insert_of_notMem hu_not] at hd; omega
  have hdegR_no_N : ∀ x ∈ R, (∀ u ∈ N, ¬ G.Adj u x) → (G.neighborFinset x ∩ R).card = G.degree x := by
    intro x hxR hnoN
    have hxv : ¬ G.Adj x v := fun h => (mem_sdiff.mp hxR).2 (mem_insert_of_mem ((mem_neighborFinset G v x).mpr h.symm))
    have heq : G.neighborFinset x ∩ R = G.neighborFinset x := by
      ext y; simp only [mem_inter, and_iff_left_iff_imp]; intro hy
      have hxy := (mem_neighborFinset G x y).mp hy
      refine mem_sdiff.mpr ⟨mem_univ y, ?_⟩
      simp only [mem_insert, not_or]; constructor
      · rintro rfl; exact hxv hxy
      · intro hyN; exact hnoN y hyN hxy.symm
    rw [heq, G.card_neighborFinset_eq_degree]
  -- Helper: from two disjoint matching pairs {a1, a2} and {b1, b2} in M, prove hno2, hno3, hno4 for W1, W2!
  have mk_m2_paths : ∀ (a1 a2 b1 b2 : V),
      a1 ∈ M → a2 ∈ M → b1 ∈ M → b2 ∈ M →
      a1 ≠ a2 → b1 ≠ b2 → a1 ≠ b1 → a1 ≠ b2 → a2 ≠ b1 → a2 ≠ b2 →
      G.Adj a1 a2 → G.Adj b1 b2 →
      let W1 := (G.neighborFinset a1 ∩ R) ∪ (G.neighborFinset a2 ∩ R)
      let W2 := (G.neighborFinset b1 ∩ R) ∪ (G.neighborFinset b2 ∩ R)
      (W1 ⊆ R ∧ W2 ⊆ R ∧ Disjoint W1 W2 ∧ W1.card = 2 ∧ W2.card = 2 ∧
       (∀ w ∈ W1, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card) ∧
       (∀ w ∈ W2, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card) ∧
       (∀ w1 ∈ W1, ∀ a ∈ R, ∀ w2 ∈ W2, w1 ≠ a → a ≠ w2 → G.Adj w1 a → G.Adj a w2 → False) ∧
       (∀ w1 ∈ W1, ∀ a ∈ R, ∀ b ∈ R, ∀ w2 ∈ W2, w1 ≠ a → w1 ≠ b → a ≠ b → a ≠ w2 → b ≠ w2 →
         G.Adj w1 a → G.Adj a b → G.Adj b w2 → False) ∧
       (∀ w1 ∈ W1, ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ w2 ∈ W2,
         w1 ≠ a → w1 ≠ b → w1 ≠ c → a ≠ b → a ≠ c → a ≠ w2 → b ≠ c → b ≠ w2 → c ≠ w2 →
         G.Adj w1 a → G.Adj a b → G.Adj b c → G.Adj c w2 → False)) := by
    intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha12 hb12 ha1b1 ha1b2 ha2b1 ha2b2 hadj_a hadj_b W1 W2
    have ha1N := hM_sub ha1; have ha2N := hM_sub ha2; have hb1N := hM_sub hb1; have hb2N := hM_sub hb2
    have hva1 : G.Adj v a1 := (mem_neighborFinset G v a1).mp ha1N
    have hva2 : G.Adj v a2 := (mem_neighborFinset G v a2).mp ha2N
    have hvb1 : G.Adj v b1 := (mem_neighborFinset G v b1).mp hb1N
    have hvb2 : G.Adj v b2 := (mem_neighborFinset G v b2).mp hb2N
    have hW1_sub : W1 ⊆ R := union_subset inter_subset_right inter_subset_right
    have hW2_sub : W2 ⊆ R := union_subset inter_subset_right inter_subset_right
    have hW12_disj : Disjoint W1 W2 := by
      dsimp only [W1, W2]
      exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hNR_disj a1 ha1N b1 hb1N ha1b1, hNR_disj a1 ha1N b2 hb2N ha1b2⟩,
         disjoint_union_right.mpr ⟨hNR_disj a2 ha2N b1 hb1N ha2b1, hNR_disj a2 ha2N b2 hb2N ha2b2⟩⟩
    have hW1_card : W1.card = 2 := by
      dsimp only [W1]; rw [card_union_of_disjoint (hNR_disj a1 ha1N a2 ha2N ha12), hM_R1 a1 ha1, hM_R1 a2 ha2]
    have hW2_card : W2.card = 2 := by
      dsimp only [W2]; rw [card_union_of_disjoint (hNR_disj b1 hb1N b2 hb2N hb12), hM_R1 b1 hb1, hM_R1 b2 hb2]
    have ne_R_vN : ∀ x ∈ R, x ≠ v ∧ x ≠ a1 ∧ x ≠ a2 ∧ x ≠ b1 ∧ x ≠ b2 := fun x hx =>
      ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_self v N),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ ha1N)),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ ha2N)),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hb1N)),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hb2N))⟩
    have hdeg_W1 : ∀ w ∈ W1, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card := by
      intro w hw
      have hwR := hW1_sub hw
      have hex : ∃ u ∈ N, G.Adj u w := by
        rcases mem_union.mp hw with h | h
        · exact ⟨a1, ha1N, (mem_neighborFinset G a1 w).mp (mem_inter.mp h).1⟩
        · exact ⟨a2, ha2N, (mem_neighborFinset G a2 w).mp (mem_inter.mp h).1⟩
      have heq := hdegR_with_N w hwR hex
      refine ⟨fun hne => by have := hdeg w hne; omega, ?_⟩
      by_cases hrw : w = r
      · subst hrw; omega
      · have := hdeg w hrw; omega
    have hdeg_W2 : ∀ w ∈ W2, (w ≠ r → 2 ≤ (G.neighborFinset w ∩ R).card) ∧ 1 ≤ (G.neighborFinset w ∩ R).card := by
      intro w hw
      have hwR := hW2_sub hw
      have hex : ∃ u ∈ N, G.Adj u w := by
        rcases mem_union.mp hw with h | h
        · exact ⟨b1, hb1N, (mem_neighborFinset G b1 w).mp (mem_inter.mp h).1⟩
        · exact ⟨b2, hb2N, (mem_neighborFinset G b2 w).mp (mem_inter.mp h).1⟩
      have heq := hdegR_with_N w hwR hex
      refine ⟨fun hne => by have := hdeg w hne; omega, ?_⟩
      by_cases hrw : w = r
      · subst hrw; omega
      · have := hdeg w hrw; omega
    have w1_pair : ∀ w1 ∈ W1, ∃ p q, (p = a1 ∧ q = a2 ∨ p = a2 ∧ q = a1) ∧ G.Adj v p ∧ G.Adj p q ∧ G.Adj q w1 := by
      intro w1 hw1
      rcases mem_union.mp hw1 with h | h
      · exact ⟨a2, a1, Or.inr ⟨rfl, rfl⟩, hva2, hadj_a.symm, (mem_neighborFinset G a1 w1).mp (mem_inter.mp h).1⟩
      · exact ⟨a1, a2, Or.inl ⟨rfl, rfl⟩, hva1, hadj_a, (mem_neighborFinset G a2 w1).mp (mem_inter.mp h).1⟩
    have w2_pair : ∀ w2 ∈ W2, ∃ p q, (p = b1 ∧ q = b2 ∨ p = b2 ∧ q = b1) ∧ G.Adj w2 p ∧ G.Adj p q ∧ G.Adj q v := by
      intro w2 hw2
      rcases mem_union.mp hw2 with h | h
      · exact ⟨b1, b2, Or.inl ⟨rfl, rfl⟩, ((mem_neighborFinset G b1 w2).mp (mem_inter.mp h).1).symm, hadj_b, hvb2.symm⟩
      · exact ⟨b2, b1, Or.inr ⟨rfl, rfl⟩, ((mem_neighborFinset G b2 w2).mp (mem_inter.mp h).1).symm, hadj_b.symm, hvb1.symm⟩
    refine ⟨hW1_sub, hW2_sub, hW12_disj, hW1_card, hW2_card, hdeg_W1, hdeg_W2, ?_, ?_, ?_⟩
    · -- hno2: v - pa - qa - w1 - a - w2 - pb - qb - v (len 8)
      intro w1 hw1 a haR w2 hw2 h1a ha2 e1 e2
      have h12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hW12_disj hw1 (h ▸ hw2)
      rcases w1_pair w1 hw1 with ⟨pa, qa, hpaq, hvpa, hpqa, hqaw1⟩
      rcases w2_pair w2 hw2 with ⟨pb, qb, hpbq, hw2pb, hpqb, hqbv⟩
      rcases ne_R_vN w1 (hW1_sub hw1) with ⟨_, _, _, _, _⟩
      rcases ne_R_vN a haR with ⟨_, _, _, _, _⟩
      rcases ne_R_vN w2 (hW2_sub hw2) with ⟨_, _, _, _, _⟩
      refine no_c8_of_no_pow2_cycle hno hvpa hpqa hqaw1 e1 e2 hw2pb hpqb hqbv ?_
      have := hva1.ne; have := hva2.ne; have := hvb1.ne; have := hvb2.ne
      rcases hpaq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpbq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›))
    · -- hno3: v - pa - qa - w1 - a - b - w2 - pb - v (len 8)
      intro w1 hw1 a haR b hbR w2 hw2 h1a h1b hab ha2 hb2 e1 e2 e3
      have h12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hW12_disj hw1 (h ▸ hw2)
      rcases w1_pair w1 hw1 with ⟨pa, qa, hpaq, hvpa, hpqa, hqaw1⟩
      rcases w2_pair w2 hw2 with ⟨pb, qb, hpbq, hw2pb, _, _⟩
      have hpbv : G.Adj pb v := by rcases hpbq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvb1.symm; exact hvb2.symm
      rcases ne_R_vN w1 (hW1_sub hw1) with ⟨_, _, _, _, _⟩
      rcases ne_R_vN a haR with ⟨_, _, _, _, _⟩
      rcases ne_R_vN b hbR with ⟨_, _, _, _, _⟩
      rcases ne_R_vN w2 (hW2_sub hw2) with ⟨_, _, _, _, _⟩
      refine no_c8_of_no_pow2_cycle hno hvpa hpqa hqaw1 e1 e2 e3 hw2pb hpbv ?_
      have := hva1.ne; have := hva2.ne; have := hvb1.ne; have := hvb2.ne
      rcases hpaq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpbq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›))
    · -- hno4: v - qa - w1 - a - b - c - w2 - pb - v (len 8)
      intro w1 hw1 a haR b hbR c hcR w2 hw2 h1a h1b h1c hab hac ha2 hbc hb2 hc2 e1 e2 e3 e4
      have h12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hW12_disj hw1 (h ▸ hw2)
      rcases w1_pair w1 hw1 with ⟨pa, qa, hpaq, _, _, hqaw1⟩
      rcases w2_pair w2 hw2 with ⟨pb, qb, hpbq, hw2pb, _, _⟩
      have hvqa : G.Adj v qa := by rcases hpaq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hva2; exact hva1
      have hpbv : G.Adj pb v := by rcases hpbq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvb1.symm; exact hvb2.symm
      rcases ne_R_vN w1 (hW1_sub hw1) with ⟨_, _, _, _, _⟩
      rcases ne_R_vN a haR with ⟨_, _, _, _, _⟩
      rcases ne_R_vN b hbR with ⟨_, _, _, _, _⟩
      rcases ne_R_vN c hcR with ⟨_, _, _, _, _⟩
      rcases ne_R_vN w2 (hW2_sub hw2) with ⟨_, _, _, _, _⟩
      refine no_c8_of_no_pow2_cycle hno hvqa hqaw1 e1 e2 e3 e4 hw2pb hpbv ?_
      have := hva1.ne; have := hva2.ne; have := hvb1.ne; have := hvb2.ne
      rcases hpaq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpbq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›))
  -- Dispatch on N.card = 5 vs N.card = 4!
  rcases hN_45 with hN4 | hN5
  · -- Case N.card = 4: M.card ≥ 1
    have hM_pos : 0 < M.card := by omega
    rcases Finset.card_pos.mp hM_pos with ⟨a1, ha1⟩
    rcases get_partner a1 ha1 with ⟨a2, ha2, ha12, hadj_a, ha1_uniq⟩
    have ha2_uniq : ∀ x ∈ N, G.Adj a2 x ↔ x = a1 := by
      rcases get_partner a2 ha2 with ⟨a1', _, _, _, huniq'⟩
      have heq : a1' = a1 := ((huniq' a1 (hM_sub ha1)).mp hadj_a.symm).symm
      rwa [heq] at huniq'
    by_cases hM_more : (M \ {a1, a2}).Nonempty
    · -- Subcase d = 4, m = 2!
      rcases hM_more with ⟨b1, hb1_in⟩
      have hb1 : b1 ∈ M := (mem_sdiff.mp hb1_in).1
      have ha1b1 : a1 ≠ b1 := fun h => (mem_sdiff.mp hb1_in).2 (h ▸ mem_insert_self a1 {a2})
      have ha2b1 : a2 ≠ b1 := fun h => (mem_sdiff.mp hb1_in).2 (h ▸ mem_insert_of_mem (mem_singleton_self a2))
      rcases get_partner b1 hb1 with ⟨b2, hb2, hb12, hadj_b, _⟩
      have ha1b2 : a1 ≠ b2 := fun h => ha1b1 (by
        have := (ha1_uniq b1 (hM_sub hb1)).mp (h ▸ hadj_b.symm)
        exact (ha2b1 this.symm).elim)
      have ha2b2 : a2 ≠ b2 := fun h => ha2b1 (by
        have := (ha2_uniq b1 (hM_sub hb1)).mp (h ▸ hadj_b.symm)
        exact (ha1b1 this.symm).elim)
      have hN_eq : N = {a1, a2, b1, b2} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hM_sub ha1
          · exact hM_sub ha2
          · exact hM_sub hb1
          · exact hM_sub hb2
        · rw [card_insert_of_notMem (by simp [ha12, ha1b1, ha1b2]),
              card_insert_of_notMem (by simp [ha2b1, ha2b2]),
              card_pair hb12, hN4]
      let W1 := (G.neighborFinset a1 ∩ R) ∪ (G.neighborFinset a2 ∩ R)
      let W2 := (G.neighborFinset b1 ∩ R) ∪ (G.neighborFinset b2 ∩ R)
      rcases mk_m2_paths a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha12 hb12 ha1b1 ha1b2 ha2b1 ha2b2 hadj_a hadj_b with
        ⟨hW1_sub, hW2_sub, hW12_disj, hW1_card, hW2_card, hdegW1, hdegW2, hno2, hno3, hno4⟩
      have hZ_deg : ∀ z ∈ R \ (W1 ∪ W2), (z ≠ r → 3 ≤ (G.neighborFinset z ∩ R).card) ∧ 2 ≤ (G.neighborFinset z ∩ R).card := by
        intro z hz
        have hzR : z ∈ R := (mem_sdiff.mp hz).1
        have hnoN : ∀ u ∈ N, ¬ G.Adj u z := by
          intro u hu huz
          rw [hN_eq] at hu; simp only [mem_insert, mem_singleton] at hu
          have hzW : z ∈ W1 ∪ W2 := by
            rcases hu with hu_eq | hu_eq | hu_eq | hu_eq <;> subst u
            · exact mem_union_left W2 (mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset G a1 z).mpr huz, hzR⟩))
            · exact mem_union_left W2 (mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset G a2 z).mpr huz, hzR⟩))
            · exact mem_union_right W1 (mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset G b1 z).mpr huz, hzR⟩))
            · exact mem_union_right W1 (mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset G b2 z).mpr huz, hzR⟩))
          exact (mem_sdiff.mp hz).2 hzW
        have heq := hdegR_no_N z hzR hnoN
        refine ⟨fun hne => by have := hdeg z hne; omega, ?_⟩
        by_cases hzr : z = r
        · subst hzr; omega
        · have := hdeg z hzr; omega
      have hconn : ∀ S : Finset V, S ⊆ R → W1 ⊆ S → Disjoint S W2 → ∃ s ∈ S, ∃ t ∈ R \ S, G.Adj s t := by
        intro S hSR hW1S hSW2
        let S' : Set V := (insert v (insert a1 (insert a2 S)) : Finset V)
        have hvS' : v ∈ S' := by simp [S']
        have ha1S' : ∃ x ∈ S', x ≠ v := ⟨a1, by simp [S'], ((mem_neighborFinset G v a1).mp (hM_sub ha1)).ne.symm⟩
        have hb1_not : ∃ y : V, y ∉ S' := by
          refine ⟨b1, ?_⟩
          simp only [S', mem_coe, mem_insert, not_or]
          refine ⟨((mem_neighborFinset G v b1).mp (hM_sub hb1)).ne.symm, ha1b1.symm, ha2b1.symm,
            fun h => (mem_sdiff.mp (hSR h)).2 (mem_insert_of_mem (hM_sub hb1))⟩
        rcases h2conn v S' hvS' ha1S' hb1_not with ⟨x, hxS', hxv, y, hyS', hxy⟩
        have hxS : x ∈ S := by
          simp only [S', mem_coe, mem_insert] at hxS'
          rcases hxS' with hx_eq | hx_eq | hx_eq | hxS
          · exact False.elim (hxv hx_eq)
          · subst x -- x = a1: all neighbors of a1 are in {v, a2} ∪ W1 ⊆ S'!
            exfalso; apply hyS'; simp only [S', mem_coe, mem_insert]
            by_cases hyv : y = v; · exact Or.inl hyv
            by_cases hyN : y ∈ N
            · exact Or.inr (Or.inr (Or.inl ((ha1_uniq y hyN).mp hxy)))
            · have hyR : y ∈ R := mem_sdiff.mpr ⟨mem_univ y, by simp [hyv, hyN]⟩
              exact Or.inr (Or.inr (Or.inr (hW1S (mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset G a1 y).mpr hxy, hyR⟩)))))
          · subst x -- x = a2: all neighbors of a2 are in {v, a1} ∪ W1 ⊆ S'!
            exfalso; apply hyS'; simp only [S', mem_coe, mem_insert]
            by_cases hyv : y = v; · exact Or.inl hyv
            by_cases hyN : y ∈ N
            · exact Or.inr (Or.inl ((ha2_uniq y hyN).mp hxy))
            · have hyR : y ∈ R := mem_sdiff.mpr ⟨mem_univ y, by simp [hyv, hyN]⟩
              exact Or.inr (Or.inr (Or.inr (hW1S (mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset G a2 y).mpr hxy, hyR⟩)))))
          · exact hxS
        have hyR : y ∈ R := by
          refine mem_sdiff.mpr ⟨mem_univ y, ?_⟩
          simp only [mem_insert, not_or]; constructor
          · rintro rfl; exact hyS' hvS'
          · intro hyN
            rw [hN_eq] at hyN; simp only [mem_insert, mem_singleton] at hyN
            rcases hyN with hy_eq | hy_eq | hy_eq | hy_eq <;> subst y
            · exact hyS' (by simp [S'])
            · exact hyS' (by simp [S'])
            · exact Finset.disjoint_left.mp hSW2 hxS (mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset G b1 x).mpr hxy.symm, hSR hxS⟩))
            · exact Finset.disjoint_left.mp hSW2 hxS (mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset G b2 x).mpr hxy.symm, hSR hxS⟩))
        exact ⟨x, hxS, y, mem_sdiff.mpr ⟨hyR, fun hyS => hyS' (by simp [S', hyS])⟩, hxy⟩
      exact kill_m2 hW1_sub hW2_sub hW12_disj hW1_card hW2_card (by omega) hdegW1 hdegW2
        (fun _ => ⟨hZ_deg, hconn⟩) (fun _ _ _ _ _ _ _ _ => Or.inl ⟨hZ_deg, hconn⟩) hno2 hno3 hno4
    · -- Subcase d = 4, m = 1!
      have hM_eq : M = {a1, a2} := by
        ext x; constructor
        · intro hx
          by_contra hnot
          exact hM_more ⟨x, mem_sdiff.mpr ⟨hx, hnot⟩⟩
        · intro hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exact ha1; exact ha2
      have hNM_card : (N \ M).card = 2 := by rw [card_sdiff_of_subset hM_sub, hM_eq, card_pair ha12, hN4]
      rcases Finset.card_eq_two.mp hNM_card with ⟨b, c, hbc, hNM_eq⟩
      have hbNM : b ∈ N \ M := hNM_eq ▸ mem_insert_self b {c}
      have hcNM : c ∈ N \ M := hNM_eq ▸ mem_insert_of_mem (mem_singleton_self c)
      have hbN : b ∈ N := (mem_sdiff.mp hbNM).1
      have hcN : c ∈ N := (mem_sdiff.mp hcNM).1
      have ha1N := hM_sub ha1; have ha2N := hM_sub ha2
      have ha1b : a1 ≠ b := fun h => (mem_sdiff.mp hbNM).2 (hM_eq ▸ h ▸ mem_insert_self a1 {a2})
      have ha2b : a2 ≠ b := fun h => (mem_sdiff.mp hbNM).2 (hM_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self a2))
      have ha1c : a1 ≠ c := fun h => (mem_sdiff.mp hcNM).2 (hM_eq ▸ h ▸ mem_insert_self a1 {a2})
      have ha2c : a2 ≠ c := fun h => (mem_sdiff.mp hcNM).2 (hM_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self a2))
      have hN_eq : N = {a1, a2, b, c} := by
        have := (union_sdiff_of_subset hM_sub).symm
        rw [hNM_eq, hM_eq] at this
        ext x; rw [this]; simp [mem_insert, mem_singleton]; tauto
      let W := (G.neighborFinset a1 ∩ R) ∪ (G.neighborFinset a2 ∩ R)
      let U := (G.neighborFinset b ∩ R) ∪ (G.neighborFinset c ∩ R)
      have hW_sub : W ⊆ R := union_subset inter_subset_right inter_subset_right
      have hU_sub : U ⊆ R := union_subset inter_subset_right inter_subset_right
      have hWU_disj : Disjoint W U :=
        disjoint_union_left.mpr
          ⟨disjoint_union_right.mpr ⟨hNR_disj a1 ha1N b hbN ha1b, hNR_disj a1 ha1N c hcN ha1c⟩,
           disjoint_union_right.mpr ⟨hNR_disj a2 ha2N b hbN ha2b, hNR_disj a2 ha2N c hcN ha2c⟩⟩
      have hW_card : W.card = 2 := by
        dsimp only [W]; rw [card_union_of_disjoint (hNR_disj a1 ha1N a2 ha2N ha12), hM_R1 a1 ha1, hM_R1 a2 ha2]
      have hU_card : U.card = 4 := by
        dsimp only [U]; rw [card_union_of_disjoint (hNR_disj b hbN c hcN hbc), hNM_R2 b hbNM, hNM_R2 c hcNM]
      have hW_indep : ∀ w1 ∈ W, ∀ w2 ∈ W, ¬ G.Adj w1 w2 := by
        intro w1 hw1 w2 hw2 h12
        rcases mem_union.mp hw1 with h1 | h1 <;> rcases mem_union.mp hw2 with h2 | h2
        · exact h12.ne (Finset.card_le_one.mp (hM_R1 a1 ha1).le w1 h1 w2 h2)
        · exact no_c4_of_no_pow2_cycle hno hadj_a ((mem_neighborFinset G a2 w2).mp (mem_inter.mp h2).1)
            h12.symm ((mem_neighborFinset G a1 w1).mp (mem_inter.mp h1).1).symm
            (fun h => (mem_sdiff.mp (hW_sub hw2)).2 (mem_insert_of_mem (h ▸ ha1N)))
            (fun h => (mem_sdiff.mp (hW_sub hw1)).2 (mem_insert_of_mem (h.symm ▸ ha2N)))
        · exact no_c4_of_no_pow2_cycle hno hadj_a ((mem_neighborFinset G a2 w1).mp (mem_inter.mp h1).1)
            h12 ((mem_neighborFinset G a1 w2).mp (mem_inter.mp h2).1).symm
            (fun h => (mem_sdiff.mp (hW_sub hw1)).2 (mem_insert_of_mem (h ▸ ha1N)))
            (fun h => (mem_sdiff.mp (hW_sub hw2)).2 (mem_insert_of_mem (h.symm ▸ ha2N)))
        · exact h12.ne (Finset.card_le_one.mp (hM_R1 a2 ha2).le w1 h1 w2 h2)
      have hdeg_WU : ∀ x ∈ W ∪ U,
          (x ≠ r → 2 ≤ (G.neighborFinset x ∩ R).card) ∧
          (x = r → (G.neighborFinset x ∩ R).card = 1) ∧
          1 ≤ (G.neighborFinset x ∩ R).card := by
        intro x hx
        have hxR : x ∈ R := (union_subset hW_sub hU_sub) hx
        have hex : ∃ u ∈ N, G.Adj u x := by
          rcases mem_union.mp hx with hxW | hxU
          · rcases mem_union.mp hxW with h | h
            · exact ⟨a1, ha1N, (mem_neighborFinset G a1 x).mp (mem_inter.mp h).1⟩
            · exact ⟨a2, ha2N, (mem_neighborFinset G a2 x).mp (mem_inter.mp h).1⟩
          · rcases mem_union.mp hxU with h | h
            · exact ⟨b, hbN, (mem_neighborFinset G b x).mp (mem_inter.mp h).1⟩
            · exact ⟨c, hcN, (mem_neighborFinset G c x).mp (mem_inter.mp h).1⟩
        have heq := hdegR_with_N x hxR hex
        refine ⟨fun hne => by have := hdeg x hne; omega, fun hxr => by subst hxr; omega, ?_⟩
        by_cases hxr : x = r
        · subst hxr; omega
        · have := hdeg x hxr; omega
      have hdeg_Z : ∀ z ∈ R \ (W ∪ U),
          (z ≠ r → 3 ≤ (G.neighborFinset z ∩ R).card) ∧ 2 ≤ (G.neighborFinset z ∩ R).card := by
        intro z hz
        have hzR : z ∈ R := (mem_sdiff.mp hz).1
        have hnoN : ∀ u ∈ N, ¬ G.Adj u z := by
          intro u hu huz
          rw [hN_eq] at hu; simp only [mem_insert, mem_singleton] at hu
          have hzWU : z ∈ W ∪ U := by
            rcases hu with hu_eq | hu_eq | hu_eq | hu_eq <;> subst u
            · exact mem_union_left U (mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset G a1 z).mpr huz, hzR⟩))
            · exact mem_union_left U (mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset G a2 z).mpr huz, hzR⟩))
            · exact mem_union_right W (mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset G b z).mpr huz, hzR⟩))
            · exact mem_union_right W (mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset G c z).mpr huz, hzR⟩))
          exact (mem_sdiff.mp hz).2 hzWU
        have heq := hdegR_no_N z hzR hnoN
        refine ⟨fun hne => by have := hdeg z hne; omega, ?_⟩
        by_cases hzr : z = r
        · subst hzr; omega
        · have := hdeg z hzr; omega
      have hva1 : G.Adj v a1 := (mem_neighborFinset G v a1).mp ha1N
      have hva2 : G.Adj v a2 := (mem_neighborFinset G v a2).mp ha2N
      have hvb : G.Adj v b := (mem_neighborFinset G v b).mp hbN
      have hvc : G.Adj v c := (mem_neighborFinset G v c).mp hcN
      have ne_R_vN : ∀ x ∈ R, x ≠ v ∧ x ≠ a1 ∧ x ≠ a2 ∧ x ≠ b ∧ x ≠ c := fun x hx =>
        ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_self v N),
         fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ ha1N)),
         fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ ha2N)),
         fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hbN)),
         fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hcN))⟩
      have w_pair : ∀ w ∈ W, ∃ p q, (p = a1 ∧ q = a2 ∨ p = a2 ∧ q = a1) ∧ G.Adj v p ∧ G.Adj p q ∧ G.Adj q w := by
        intro w hw
        rcases mem_union.mp hw with h | h
        · exact ⟨a2, a1, Or.inr ⟨rfl, rfl⟩, hva2, hadj_a.symm, (mem_neighborFinset G a1 w).mp (mem_inter.mp h).1⟩
        · exact ⟨a1, a2, Or.inl ⟨rfl, rfl⟩, hva1, hadj_a, (mem_neighborFinset G a2 w).mp (mem_inter.mp h).1⟩
      have u_nbr : ∀ u ∈ U, ∃ s, (s = b ∨ s = c) ∧ G.Adj u s ∧ G.Adj s v := by
        intro u hu
        rcases mem_union.mp hu with h | h
        · exact ⟨b, Or.inl rfl, ((mem_neighborFinset G b u).mp (mem_inter.mp h).1).symm, hvb.symm⟩
        · exact ⟨c, Or.inr rfl, ((mem_neighborFinset G c u).mp (mem_inter.mp h).1).symm, hvc.symm⟩
      refine kill_m1 hW_sub hU_sub hWU_disj hW_card hU_card (by omega) hW_indep hrR hdeg_WU hdeg_Z ?_ ?_
      · -- hno3: v - pa - qa - w - x - y - u - s - v
        intro w hw x hxR y hyR u hu hwx hwy hwu hxy hxu hyu e1 e2 e3
        rcases w_pair w hw with ⟨pa, qa, hpaq, hvpa, hpqa, hqaw⟩
        rcases u_nbr u hu with ⟨s, hs, hus, hsv⟩
        rcases ne_R_vN w (hW_sub hw) with ⟨_, _, _, _, _⟩
        rcases ne_R_vN x hxR with ⟨_, _, _, _, _⟩
        rcases ne_R_vN y hyR with ⟨_, _, _, _, _⟩
        rcases ne_R_vN u (hU_sub hu) with ⟨_, _, _, _, _⟩
        refine no_c8_of_no_pow2_cycle hno hvpa hpqa hqaw e1 e2 e3 hus hsv ?_
        have := hva1.ne; have := hva2.ne; have := hvb.ne; have := hvc.ne
        rcases hpaq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;>
          (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›))
      · -- hno4: v - qa - w - x - y - z - u - s - v
        intro w hw x hxR y hyR z hzR u hu hwx hwy hwz hwu hxy hxz hxu hyz hyu hzu e1 e2 e3 e4
        rcases w_pair w hw with ⟨pa, qa, hpaq, _, _, hqaw⟩
        rcases u_nbr u hu with ⟨s, hs, hus, hsv⟩
        have hvqa : G.Adj v qa := by rcases hpaq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hva2; exact hva1
        rcases ne_R_vN w (hW_sub hw) with ⟨_, _, _, _, _⟩
        rcases ne_R_vN x hxR with ⟨_, _, _, _, _⟩
        rcases ne_R_vN y hyR with ⟨_, _, _, _, _⟩
        rcases ne_R_vN z hzR with ⟨_, _, _, _, _⟩
        rcases ne_R_vN u (hU_sub hu) with ⟨_, _, _, _, _⟩
        refine no_c8_of_no_pow2_cycle hno hvqa hqaw e1 e2 e3 e4 hus hsv ?_
        have := hva1.ne; have := hva2.ne; have := hvb.ne; have := hvc.ne
        rcases hpaq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;>
          (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›))
  · -- Case N.card = 5: M.card ≥ 4, so extract 2 matching pairs {a1, a2}, {b1, b2} and 1 isolated vertex c!
    have hM_ge4 : 4 ≤ M.card := by omega
    rcases Finset.card_pos.mp (by omega : 0 < M.card) with ⟨a1, ha1⟩
    rcases get_partner a1 ha1 with ⟨a2, ha2, ha12, hadj_a, ha1_uniq⟩
    have ha2_uniq : ∀ x ∈ N, G.Adj a2 x ↔ x = a1 := by
      rcases get_partner a2 ha2 with ⟨a1', _, _, _, huniq'⟩
      have heq : a1' = a1 := ((huniq' a1 (hM_sub ha1)).mp hadj_a.symm).symm
      rwa [heq] at huniq'
    have hM_rem_pos : 0 < (M \ {a1, a2}).card := by
      rw [card_sdiff_of_subset (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact ha1; exact ha2),
        card_pair ha12]; omega
    rcases Finset.card_pos.mp hM_rem_pos with ⟨b1, hb1_in⟩
    have hb1 : b1 ∈ M := (mem_sdiff.mp hb1_in).1
    have ha1b1 : a1 ≠ b1 := fun h => (mem_sdiff.mp hb1_in).2 (h ▸ mem_insert_self a1 {a2})
    have ha2b1 : a2 ≠ b1 := fun h => (mem_sdiff.mp hb1_in).2 (h ▸ mem_insert_of_mem (mem_singleton_self a2))
    rcases get_partner b1 hb1 with ⟨b2, hb2, hb12, hadj_b, hb1_uniq⟩
    have hb2_uniq : ∀ x ∈ N, G.Adj b2 x ↔ x = b1 := by
      rcases get_partner b2 hb2 with ⟨b1', _, _, _, huniq'⟩
      have heq : b1' = b1 := ((huniq' b1 (hM_sub hb1)).mp hadj_b.symm).symm
      rwa [heq] at huniq'
    have ha1b2 : a1 ≠ b2 := fun h => ha1b1 (by
      have := (ha1_uniq b1 (hM_sub hb1)).mp (h ▸ hadj_b.symm)
      exact (ha2b1 this.symm).elim)
    have ha2b2 : a2 ≠ b2 := fun h => ha2b1 (by
      have := (ha2_uniq b1 (hM_sub hb1)).mp (h ▸ hadj_b.symm)
      exact (ha1b1 this.symm).elim)
    -- Remaining 5th vertex c ∈ N \ {a1, a2, b1, b2}
    let P4 : Finset V := {a1, a2, b1, b2}
    have hP4_sub : P4 ⊆ N := by
      intro x hx; simp only [P4, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact hM_sub ha1; exact hM_sub ha2; exact hM_sub hb1; exact hM_sub hb2
    have hP4_card : P4.card = 4 := by
      dsimp only [P4]
      rw [card_insert_of_notMem (by simp [ha12, ha1b1, ha1b2]),
          card_insert_of_notMem (by simp [ha2b1, ha2b2]),
          card_pair hb12]
    have hNc_card : (N \ P4).card = 1 := by rw [card_sdiff_of_subset hP4_sub, hP4_card, hN5]
    rcases Finset.card_eq_one.mp hNc_card with ⟨c, hc_eq⟩
    have hc_in : c ∈ N \ P4 := hc_eq ▸ mem_singleton_self c
    have hcN : c ∈ N := (mem_sdiff.mp hc_in).1
    have hc_notP4 : c ∉ P4 := (mem_sdiff.mp hc_in).2
    have hc_ne_a1 : c ≠ a1 := fun h => hc_notP4 (by simp [P4, h])
    have hc_ne_a2 : c ≠ a2 := fun h => hc_notP4 (by simp [P4, h])
    have hc_ne_b1 : c ≠ b1 := fun h => hc_notP4 (by simp [P4, h])
    have hc_ne_b2 : c ≠ b2 := fun h => hc_notP4 (by simp [P4, h])
    have hc_notM : c ∉ M := by
      intro hcM
      rcases get_partner c hcM with ⟨c', hc'M, hcc', hadjc, _⟩
      have hc'N := hM_sub hc'M
      by_cases hc'P4 : c' ∈ P4
      · simp only [P4, mem_insert, mem_singleton] at hc'P4
        rcases hc'P4 with rfl | rfl | rfl | rfl
        · exact hc_ne_a2 ((ha1_uniq c hcN).mp hadjc.symm)
        · exact hc_ne_a1 ((ha2_uniq c hcN).mp hadjc.symm)
        · exact hc_ne_b2 ((hb1_uniq c hcN).mp hadjc.symm)
        · exact hc_ne_b1 ((hb2_uniq c hcN).mp hadjc.symm)
      · have : c' ∈ N \ P4 := mem_sdiff.mpr ⟨hc'N, hc'P4⟩
        rw [hc_eq] at this; exact hcc' (mem_singleton.mp this).symm
    have hc_R2 : (G.neighborFinset c ∩ R).card = 2 := hNM_R2 c (mem_sdiff.mpr ⟨hcN, hc_notM⟩)
    let W1 := (G.neighborFinset a1 ∩ R) ∪ (G.neighborFinset a2 ∩ R)
    let W2 := (G.neighborFinset b1 ∩ R) ∪ (G.neighborFinset b2 ∩ R)
    rcases mk_m2_paths a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha12 hb12 ha1b1 ha1b2 ha2b1 ha2b2 hadj_a hadj_b with
      ⟨hW1_sub, hW2_sub, hW12_disj, hW1_card, hW2_card, hdegW1, hdegW2, hno2, hno3, hno4⟩
    have hM_le4 : M.card ≤ 4 := by
      have hsub : M ⊆ N.erase c := fun x hx => mem_erase.mpr ⟨fun h => hc_notM (h ▸ hx), hM_sub hx⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hcN, hN5] at this; exact this
    have hR6 : R.card = 6 := by omega
    have hZ_eq_c : G.neighborFinset c ∩ R = R \ (W1 ∪ W2) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzW => ?_⟩
        rcases mem_union.mp hzW with h1 | h2
        · rcases mem_union.mp h1 with h | h
          · exact Finset.disjoint_left.mp (hNR_disj c hcN a1 (hM_sub ha1) hc_ne_a1) hz h
          · exact Finset.disjoint_left.mp (hNR_disj c hcN a2 (hM_sub ha2) hc_ne_a2) hz h
        · rcases mem_union.mp h2 with h | h
          · exact Finset.disjoint_left.mp (hNR_disj c hcN b1 (hM_sub hb1) hc_ne_b1) hz h
          · exact Finset.disjoint_left.mp (hNR_disj c hcN b2 (hM_sub hb2) hc_ne_b2) hz h
      · rw [card_sdiff_of_subset (union_subset hW1_sub hW2_sub), card_union_of_disjoint hW12_disj,
          hW1_card, hW2_card, hR6, hc_R2]
    refine kill_m2 hW1_sub hW2_sub hW12_disj hW1_card hW2_card (by omega) hdegW1 hdegW2
      (fun h3 => by
        rw [card_sdiff_of_subset (union_subset hW1_sub hW2_sub), card_union_of_disjoint hW12_disj,
          hW1_card, hW2_card, hR6] at h3; omega)
      ?_ hno2 hno3 hno4
    -- hZ2_or_d4: v - a - w1 - z1 - c - z2 - w2 - b - v is a C8!
    intro z1 hz1 z2 hz2 hz12 ⟨w1, hw1, hw1z1⟩ ⟨w2, hw2, hw2z2⟩ _
    right
    have hcz1 : G.Adj c z1 := (mem_neighborFinset G c z1).mp (mem_inter.mp (hZ_eq_c.symm ▸ hz1)).1
    have hcz2 : G.Adj c z2 := (mem_neighborFinset G c z2).mp (mem_inter.mp (hZ_eq_c.symm ▸ hz2)).1
    have h12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hW12_disj hw1 (h ▸ hw2)
    have h1z1 : w1 ≠ z1 := fun h => (mem_sdiff.mp hz1).2 (mem_union_left W2 (h ▸ hw1))
    have h1z2 : w1 ≠ z2 := fun h => (mem_sdiff.mp hz2).2 (mem_union_left W2 (h ▸ hw1))
    have h2z1 : w2 ≠ z1 := fun h => (mem_sdiff.mp hz1).2 (mem_union_right W1 (h ▸ hw2))
    have h2z2 : w2 ≠ z2 := fun h => (mem_sdiff.mp hz2).2 (mem_union_right W1 (h ▸ hw2))
    have ne_R : ∀ x ∈ R, x ≠ v ∧ x ≠ a1 ∧ x ≠ a2 ∧ x ≠ b1 ∧ x ≠ b2 ∧ x ≠ c := fun x hx =>
      ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_self v N),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hM_sub ha1)),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hM_sub ha2)),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hM_sub hb1)),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hM_sub hb2)),
       fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (h ▸ hcN))⟩
    rcases ne_R w1 (hW1_sub hw1) with ⟨_, _, _, _, _, _⟩
    rcases ne_R z1 (mem_sdiff.mp hz1).1 with ⟨_, _, _, _, _, _⟩
    rcases ne_R z2 (mem_sdiff.mp hz2).1 with ⟨_, _, _, _, _, _⟩
    rcases ne_R w2 (hW2_sub hw2) with ⟨_, _, _, _, _, _⟩
    have hva1 : G.Adj v a1 := (mem_neighborFinset G v a1).mp (hM_sub ha1)
    have hva2 : G.Adj v a2 := (mem_neighborFinset G v a2).mp (hM_sub ha2)
    have hvb1 : G.Adj v b1 := (mem_neighborFinset G v b1).mp (hM_sub hb1)
    have hvb2 : G.Adj v b2 := (mem_neighborFinset G v b2).mp (hM_sub hb2)
    have hvc : G.Adj v c := (mem_neighborFinset G v c).mp hcN
    rcases mem_union.mp hw1 with ha | ha <;> rcases mem_union.mp hw2 with hb | hb
    · refine no_c8_of_no_pow2_cycle hno hva1 ((mem_neighborFinset G a1 w1).mp (mem_inter.mp ha).1) hw1z1 hcz1.symm hcz2 hw2z2.symm ((mem_neighborFinset G b1 w2).mp (mem_inter.mp hb).1).symm hvb1.symm ?_
      have := hva1.ne; have := hvb1.ne; have := hvc.ne
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›)
    · refine no_c8_of_no_pow2_cycle hno hva1 ((mem_neighborFinset G a1 w1).mp (mem_inter.mp ha).1) hw1z1 hcz1.symm hcz2 hw2z2.symm ((mem_neighborFinset G b2 w2).mp (mem_inter.mp hb).1).symm hvb2.symm ?_
      have := hva1.ne; have := hvb2.ne; have := hvc.ne
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›)
    · refine no_c8_of_no_pow2_cycle hno hva2 ((mem_neighborFinset G a2 w1).mp (mem_inter.mp ha).1) hw1z1 hcz1.symm hcz2 hw2z2.symm ((mem_neighborFinset G b1 w2).mp (mem_inter.mp hb).1).symm hvb1.symm ?_
      have := hva2.ne; have := hvb1.ne; have := hvc.ne
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›)
    · refine no_c8_of_no_pow2_cycle hno hva2 ((mem_neighborFinset G a2 w1).mp (mem_inter.mp ha).1) hw1z1 hcz1.symm hcz2 hw2z2.symm ((mem_neighborFinset G b2 w2).mp (mem_inter.mp hb).1).symm hvb2.symm ?_
      have := hva2.ne; have := hvb2.ne; have := hvc.ne
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]; repeat (first | constructor | assumption | exact Ne.symm ‹_›)
