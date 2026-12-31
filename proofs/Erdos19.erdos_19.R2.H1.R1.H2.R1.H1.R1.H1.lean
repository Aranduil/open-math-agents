import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1
open Finset

theorem four_large_needs_six_points {n : ℕ} (L : Finset (Finset (Fin n))) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hk : 4 ≤ (L.filter (fun a => 3 ≤ a.card)).card) (hn : n ≤ 5) : False := by
  classical
    set S := L.filter (fun a => 3 ≤ a.card) with hS
    have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun a => powersetCard 2 a) := by
      intro a ha c hc hne
      change Disjoint (powersetCard 2 a) (powersetCard 2 c)
      rw [disjoint_left]
      intro p hpa hpc
      rw [mem_powersetCard] at hpa hpc
      have ha' := (mem_filter.mp (mem_coe.mp ha)).1
      have hc' := (mem_filter.mp (mem_coe.mp hc)).1
      have h1 := hlin a ha' c hc' hne
      have h2 := card_le_card (subset_inter hpa.1 hpc.1)
      omega
    have hcard : (S.biUnion (fun a => powersetCard 2 a)).card = ∑ a ∈ S, (powersetCard 2 a).card := by
      first
        | exact card_biUnion hdisj
        | exact card_biUnion (fun x hx y hy hne => hdisj hx hy hne)
    have hsub : S.biUnion (fun a => powersetCard 2 a) ⊆ powersetCard 2 (univ : Finset (Fin n)) := by
      intro p hp
      rw [mem_biUnion] at hp
      obtain ⟨a, _, hpa⟩ := hp
      rw [mem_powersetCard] at hpa ⊢
      exact ⟨subset_univ _, hpa.2⟩
    have hle := card_le_card hsub
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hle
    have hle2 : ∑ a ∈ S, (powersetCard 2 a).card ≤ Nat.choose n 2 := hcard.symm.le.trans hle
    have hsum : 3 * S.card ≤ ∑ a ∈ S, (powersetCard 2 a).card := by
      calc 3 * S.card = ∑ _a ∈ S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ S, (powersetCard 2 a).card := by
          apply sum_le_sum
          intro a ha
          rw [card_powersetCard]
          have h3 := (mem_filter.mp ha).2
          calc 3 = Nat.choose 3 2 := by decide
            _ ≤ Nat.choose a.card 2 := Nat.choose_le_choose 2 h3
    have hn2 : Nat.choose n 2 ≤ 10 := by
      calc Nat.choose n 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 hn
        _ = 10 := by decide
    omega

theorem pds6_pair_at {a : Finset (Fin 6)} {v : Fin 6} (h : a.card = 2) (hv : v ∈ a) : ∃ w, v ≠ w ∧ a = {v, w} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp hv with rfl | hy
  · exact ⟨y, hxy, rfl⟩
  · obtain rfl := mem_singleton.mp hy
    exact ⟨x, hxy.symm, pair_comm _ _⟩

theorem pds6_deg_bound {n : ℕ} (T : Finset (Finset (Fin n))) (hT3 : ∀ t ∈ T, t.card = 3) (hlinT : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → (a ∩ c).card ≤ 1) (u : Fin n) (R : Finset (Fin n)) (hR : ∀ t ∈ T, u ∈ t → t.erase u ⊆ R) : 2 * (T.filter (fun t => u ∈ t)).card ≤ R.card := by
  classical
  set D := T.filter (fun t => u ∈ t) with hD
  have hdisj : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (x.erase u) (y.erase u) := by
    intro x hx y hy hne
    rw [disjoint_left]
    intro w hwx hwy
    obtain ⟨hxT, hux⟩ := mem_filter.mp hx
    obtain ⟨hyT, huy⟩ := mem_filter.mp hy
    obtain ⟨hwu, hwx'⟩ := mem_erase.mp hwx
    obtain ⟨_, hwy'⟩ := mem_erase.mp hwy
    have hsub : ({u, w} : Finset (Fin n)) ⊆ x ∩ y := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact mem_inter.mpr ⟨hux, huy⟩
      · rw [h]; exact mem_inter.mpr ⟨hwx', hwy'⟩
    have h2 := card_le_card hsub
    rw [card_pair (Ne.symm hwu)] at h2
    have := hlinT x hxT y hyT hne
    omega
  have hcard : (D.biUnion (fun t => t.erase u)).card = ∑ t ∈ D, (t.erase u).card := by
    first
      | exact card_biUnion hdisj
      | exact card_biUnion (fun x hx y hy hne => hdisj x hx y hy hne)
  have hsum : ∑ t ∈ D, (t.erase u).card = D.card * 2 := by
    apply sum_const_nat
    intro t ht
    obtain ⟨htT, hut⟩ := mem_filter.mp ht
    rw [card_erase_of_mem hut, hT3 t htT]
  have hsub : D.biUnion (fun t => t.erase u) ⊆ R := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
    obtain ⟨htT, hut⟩ := mem_filter.mp ht
    exact hR t htT hut hwt
  have := card_le_card hsub
  omega

theorem pairs_disjoint_six (L : Finset (Finset (Fin 6))) (hs : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hcov : ∀ i j : Fin 6, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hk : (L.filter (fun a => 3 ≤ a.card)).card = 4) (h3 : ∀ a ∈ L, a.card ≤ 3) : ∀ a ∈ L, ∀ c ∈ L, a.card = 2 → c.card = 2 → a ≠ c → Disjoint a c := by
  intro a ha c hc ha2 hc2 hne
  classical
  rw [disjoint_left]
  intro v hva hvc
  obtain ⟨x, hvx, hax⟩ := pds6_pair_at ha2 hva
  obtain ⟨y, hvy, hcy⟩ := pds6_pair_at hc2 hvc
  have hxy : x ≠ y := by
    intro h; apply hne; rw [hax, hcy, h]
  set T := L.filter (fun a => 3 ≤ a.card) with hT
  have hT3 : ∀ t ∈ T, t.card = 3 := by
    intro t ht
    obtain ⟨htL, ht3⟩ := mem_filter.mp ht
    have := h3 t htL
    omega
  have hlinT : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (s ∩ t).card ≤ 1 := fun s hs t ht hst =>
    hlin s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hst
  have hout : ∀ e ∈ L, e.card = 2 → ∀ z, v ≠ z → e = {v, z} → ∀ t ∈ T, v ∈ t → z ∉ t := by
    intro e he he2 z hvz hez t ht hvt hzt
    have htL := (mem_filter.mp ht).1
    have hne' : e ≠ t := by
      intro h
      have := hT3 t ht
      rw [← h] at this
      omega
    have hsub : ({v, z} : Finset (Fin 6)) ⊆ e ∩ t := by
      intro w hw
      rw [mem_insert, mem_singleton] at hw
      rcases hw with h | h
      · rw [h]; exact mem_inter.mpr ⟨by rw [hez]; simp, hvt⟩
      · rw [h]; exact mem_inter.mpr ⟨by rw [hez]; simp, hzt⟩
    have h2 := card_le_card hsub
    rw [card_pair hvz] at h2
    have := hlin e he t htL hne'
    omega
  have hRv := pds6_deg_bound T hT3 hlinT v ((((univ : Finset (Fin 6)).erase v).erase x).erase y) (by
    intro t ht hvt w hw
    obtain ⟨hwv, hwt⟩ := mem_erase.mp hw
    have hwx : w ≠ x := fun h => hout a ha ha2 x hvx hax t ht hvt (by rw [← h]; exact hwt)
    have hwy : w ≠ y := fun h => hout c hc hc2 y hvy hcy t ht hvt (by rw [← h]; exact hwt)
    exact mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, mem_erase.mpr ⟨hwv, mem_univ _⟩⟩⟩)
  have hR3 : ((((univ : Finset (Fin 6)).erase v).erase x).erase y).card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hxy, mem_erase.mpr ⟨Ne.symm hvy, mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hvx, mem_univ _⟩),
      card_erase_of_mem (mem_univ _)]
    simp [card_univ]
  have hdeg : ∀ u : Fin 6, (T.filter (fun t => u ∈ t)).card ≤ 2 := by
    intro u
    have h := pds6_deg_bound T hT3 hlinT u ((univ : Finset (Fin 6)).erase u)
      (fun t _ _ w hw => mem_erase.mpr ⟨(mem_erase.mp hw).1, mem_univ _⟩)
    have h5 : ((univ : Finset (Fin 6)).erase u).card = 5 := by
      rw [card_erase_of_mem (mem_univ _)]
      simp [card_univ]
    omega
  have hsum12 : ∑ t ∈ T, t.card = 12 := by
    rw [sum_const_nat hT3]
    omega
  have hdc : ∑ u : Fin 6, (T.filter (fun t => u ∈ t)).card = ∑ t ∈ T, t.card := by
    calc ∑ u : Fin 6, (T.filter (fun t => u ∈ t)).card
          = ∑ u : Fin 6, ∑ t ∈ T, (if u ∈ t then 1 else 0) := by
            refine sum_congr rfl fun u _ => ?_
            first
              | rw [card_filter]
              | simp [sum_boole]
      _ = ∑ t ∈ T, ∑ u : Fin 6, (if u ∈ t then 1 else 0) := sum_comm
      _ = ∑ t ∈ T, t.card := by
            refine sum_congr rfl fun t _ => ?_
            first
              | (rw [← card_filter]; congr 1; ext w; simp)
              | (rw [sum_boole]; simp)
              | simp [sum_boole]
              | simp
  rw [← add_sum_erase _ _ (mem_univ v)] at hdc
  have hle : ∑ u ∈ (univ : Finset (Fin 6)).erase v, (T.filter (fun t => u ∈ t)).card
      ≤ ((univ : Finset (Fin 6)).erase v).card • 2 :=
    sum_le_card_nsmul _ _ 2 (fun u _ => hdeg u)
  rw [smul_eq_mul] at hle
  have h5 : ((univ : Finset (Fin 6)).erase v).card = 5 := by
    rw [card_erase_of_mem (mem_univ _)]
    simp [card_univ]
  omega

theorem color_of_disjoint_pairs {n : ℕ} (L : Finset (Finset (Fin n))) (hs : ∀ a ∈ L, 2 ≤ a.card) (hroom : (L.filter (fun a => 3 ≤ a.card)).card < n) (hpairs : ∀ a ∈ L, ∀ c ∈ L, a.card = 2 → c.card = 2 → a ≠ c → Disjoint a c) : ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  set Lg := L.filter (fun a => 3 ≤ a.card) with hLg
  let color : L → Fin n := fun A =>
    if h : 3 ≤ A.1.card then
      ⟨(Lg.equivFin ⟨A.1, mem_filter.mpr ⟨A.2, h⟩⟩).1,
        lt_trans (Lg.equivFin ⟨A.1, mem_filter.mpr ⟨A.2, h⟩⟩).2 hroom⟩
    else ⟨Lg.card, hroom⟩
  refine ⟨color, ?_⟩
  intro A B hne hmeet heq
  have hv := congrArg Fin.val heq
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · simp only [color, dif_pos hA, dif_pos hB, Fin.val_mk] at hv
    have h2 := Lg.equivFin.injective (Fin.ext hv)
    have h3 : A.1 = B.1 := congrArg (fun X : Lg => X.1) h2
    exact hne (Subtype.ext h3)
  · simp only [color, dif_pos hA, dif_neg hB, Fin.val_mk] at hv
    have := (Lg.equivFin ⟨A.1, mem_filter.mpr ⟨A.2, hA⟩⟩).isLt
    omega
  · simp only [color, dif_neg hA, dif_pos hB, Fin.val_mk] at hv
    have := (Lg.equivFin ⟨B.1, mem_filter.mpr ⟨B.2, hB⟩⟩).isLt
    omega
  · obtain ⟨v, hvAB⟩ := hmeet
    have hA2 : A.1.card = 2 := by have := hs _ A.2; omega
    have hB2 : B.1.card = 2 := by have := hs _ B.2; omega
    exact disjoint_left.mp (hpairs _ A.2 _ B.2 hA2 hB2 (fun e => hne (Subtype.ext e)))
      (mem_inter.mp hvAB).1 (mem_inter.mp hvAB).2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro n L b hs hlin hcov hk hb hb3 hmax hdef hn hd hcset
  simp at hcset
  rcases hcset with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, hbc⟩
  · exact (four_large_needs_six_points L hlin hk.ge (by norm_num)).elim
  · exact (four_large_needs_six_points L hlin hk.ge (by norm_num)).elim
  · exact (four_large_needs_six_points L hlin hk.ge (by norm_num)).elim
  · exact (four_large_needs_six_points L hlin hk.ge (by norm_num)).elim
  · have h3 : ∀ a ∈ L, a.card ≤ 3 := by
      intro a ha
      by_cases h : 3 ≤ a.card
      · have := hmax a ha h
        omega
      · omega
    exact color_of_disjoint_pairs L hs (by rw [hk]; norm_num) (pairs_disjoint_six L hs hlin hcov hk h3)
