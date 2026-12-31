import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1.H3 := by
  classical
  intro T N M y hfin
  have hB : ∃ B : Finset T, B.card ≤ N ∧
      ∀ t : T, M t ∈ Submodule.span ℂ (Set.range (fun b : B => M b.1)) := by
    let P : ℕ → Prop := fun k =>
      ∃ B : Finset T, B.card = k ∧ LinearIndependent ℂ (fun b : B => M b.1)
    have hP0 : P 0 := ⟨∅, rfl, by simp⟩
    have hPle : ∀ k, P k → k ≤ N := by
      rintro k ⟨B, rfl, hli⟩
      have hcard := hli.fintype_card_le_finrank
      simpa [Module.finrank_pi, Fintype.card_coe] using hcard
    let k := Nat.findGreatest P N
    have hk_le : k ≤ N := Nat.findGreatest_le N
    obtain ⟨B, hBcard, hBli⟩ := Nat.findGreatest_spec (Nat.zero_le N) hP0
    refine ⟨B, hBcard.trans_le hk_le, fun t => ?_⟩
    by_contra ht
    have htB : t ∉ B := by
      intro hmem
      exact ht (Submodule.subset_span ⟨⟨t, hmem⟩, rfl⟩)
    let B' : Finset T := insert t B
    have hB'li : LinearIndependent ℂ (fun b : B' => M b.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit :
          g ⟨t, Finset.mem_insert_self t B⟩ • M t +
            ∑ b : B, g ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • M b.1 = 0 := by
        have hsum :
            ∑ b : B', g b • M b.1 =
              ∑ x ∈ B', (if h : x ∈ B' then g ⟨x, h⟩ • M x else 0) := by
          rw [← Finset.sum_coe_sort B']
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [dif_pos b.2]
        have hsumB :
            ∑ x ∈ B, (if h : x ∈ B' then g ⟨x, h⟩ • M x else 0) =
              ∑ b : B, g ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • M b.1 := by
          rw [← Finset.sum_coe_sort B]
          refine Finset.sum_congr rfl fun b _ => ?_
          exact dif_pos (Finset.mem_insert_of_mem b.2)
        rw [hsum, Finset.sum_insert htB, dif_pos (Finset.mem_insert_self t B), hsumB] at hg
        exact hg
      have hgt : g ⟨t, Finset.mem_insert_self t B⟩ = 0 := by
        by_contra hne
        have hMt_eq :
            M t = ∑ b : B,
              (-(g ⟨t, Finset.mem_insert_self t B⟩)⁻¹ *
                g ⟨b.1, Finset.mem_insert_of_mem b.2⟩) • M b.1 := by
          have h1 :
              g ⟨t, Finset.mem_insert_self t B⟩ • M t =
                -(∑ b : B, g ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • M b.1) :=
            eq_neg_of_add_eq_zero_left hsplit
          have h2 := congrArg ((g ⟨t, Finset.mem_insert_self t B⟩)⁻¹ • ·) h1
          simp only [inv_smul_smul₀ hne, Finset.smul_sum, smul_smul,
            ← Finset.sum_neg_distrib, ← neg_smul] at h2
          convert h2 using 2
          ext b
          ring_nf
        apply ht
        rw [hMt_eq]
        refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨b, rfl⟩
      rw [hgt, zero_smul, zero_add] at hsplit
      have hgB := Fintype.linearIndependent_iff.mp hBli
        (fun b : B => g ⟨b.1, Finset.mem_insert_of_mem b.2⟩) hsplit
      rintro ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hb
      · exact hgt
      · exact hgB ⟨x, hb⟩
    have hPsucc : P (k + 1) :=
      ⟨B', by rw [Finset.card_insert_of_notMem htB, hBcard], hB'li⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (hPle (k + 1) hPsucc) hPsucc
  obtain ⟨B, hBcard, hBspan⟩ := hB
  obtain ⟨c, hc⟩ := hfin B (Nat.le_succ_of_le hBcard)
  refine ⟨c, fun t => ?_⟩
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hBspan t)
  have ha : ∑ b : B, f b • M b.1 = M t := by
    simpa [Finsupp.sum_fintype] using hf
  have hMt : ∀ i : Fin N, M t i = ∑ b : B, f b * M b.1 i := by
    intro i
    have hi := congrFun ha i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm
  have hScard : (insert t B).card ≤ N + 1 := by
    have := Finset.card_insert_le t B
    omega
  obtain ⟨c', hc'⟩ := hfin (insert t B) hScard
  calc
    ∑ i, c i * M t i
      = ∑ i, c i * ∑ b : B, f b * M b.1 i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hMt i]
    _ = ∑ b : B, f b * ∑ i, c i * M b.1 i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ b : B, f b * y b.1 := by
          refine Finset.sum_congr rfl fun b _ => by rw [hc b.1 b.2]
    _ = ∑ b : B, f b * ∑ i, c' i * M b.1 i := by
          refine Finset.sum_congr rfl fun b _ => by rw [hc' b.1 (Finset.mem_insert_of_mem b.2)]
    _ = ∑ i, c' i * ∑ b : B, f b * M b.1 i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ i, c' i * M t i := by
          refine Finset.sum_congr rfl fun i _ => by rw [← hMt i]
    _ = y t := hc' t (Finset.mem_insert_self t B)
