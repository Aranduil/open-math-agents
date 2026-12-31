import OMAStatements.S_mo_277808_c2

open OMA.S_mo_277808_c2
open scoped BigOperators



private theorem omega_le_of_clique {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (s : Finset (Fin n)) (hs : ∀ x ∈ s, G.Adj v x)
    (hc : G.IsClique (s : Set (Fin n))) :
    s.card ≤ (G.induce (G.neighborSet v)).cliqueNum := by
  classical
  let f : s → G.neighborSet v := fun x => ⟨x, hs x x.property⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : G.neighborSet v => z.val) h)
  let t := Finset.univ.map ⟨f, hf⟩
  have ht : t.card = s.card := by simp [t]
  rw [← ht]
  apply SimpleGraph.IsClique.card_le_cliqueNum
  intro x hx y hy hxy
  change x ∈ t at hx
  change y ∈ t at hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
  exact hc a.property b.property (fun h => hxy (congrArg f (Subtype.ext h)))

private theorem neighbor_card {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = (G.neighborFinset v).card := by
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset]

set_option maxHeartbeats 500000 in
private theorem guarantee {k : ℕ} (hk : 3 ≤ k) (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : Chordal G) : (1/2 : ℝ) * n ≤ goodCount G k := by
  classical
  obtain ⟨e, he⟩ := hG
  let N (v : Fin n) := G.neighborFinset v
  let w := fun v => (G.induce (G.neighborSet v)).cliqueNum
  let F := fun v => (N v).filter (fun u => e.symm v < e.symm u)
  let B := fun v => (N v).filter (fun u => e.symm u < e.symm v)
  have hn (v u) : u ∈ N v ↔ G.Adj v u := G.mem_neighborFinset v u
  have hF (v u) : u ∈ F v ↔ G.Adj v u ∧ e.symm v < e.symm u := by
    simp [F, hn]
  have hB (v u) : u ∈ B v ↔ G.Adj v u ∧ e.symm u < e.symm v := by
    simp [B, hn]
  have adjF (v u t) (hu : u ∈ F v) (ht : t ∈ F v) (hne : u ≠ t) :
      G.Adj u t := by
    obtain ⟨hu, hlu⟩ := (hF v u).mp hu
    obtain ⟨ht, hlt⟩ := (hF v t).mp ht
    simpa using he _ _ _ hlu hlt (fun h => hne (e.symm.injective h))
      (by simpa using hu) (by simpa using ht)
  have hw (v) : (F v).card ≤ w v :=
    omega_le_of_clique G v (F v) (fun u hu => ((hF v u).mp hu).1)
      (fun u hu t ht hne => adjF v u t hu ht hne)
  have hw' (v u) (hu : u ∈ F v) : (F v).card ≤ w u := by
    have hv : v ∉ F v := by simp [hF]
    let s := insert v ((F v).erase u)
    have hs : s.card = (F v).card := by
      have hv' : v ∉ (F v).erase u := fun h => hv (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hv', Finset.card_erase_of_mem hu]
      have := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    have ha : ∀ t ∈ s, G.Adj u t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ((hF _ _).mp hu).1.symm
      · exact adjF v u t hu (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht).symm
    have hc : G.IsClique (s : Set (Fin n)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact ((hF _ _).mp (Finset.mem_of_mem_erase hy)).1
      · exact ((hF _ _).mp (Finset.mem_of_mem_erase hx)).1.symm
      · exact adjF v x y (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
    rw [← hs]
    exact omega_le_of_clique G u s ha hc
  have hsplit (v) : (N v).card = (F v).card + (B v).card := by
    have hdis : Disjoint (F v) (B v) := Finset.disjoint_left.mpr fun u hu hb =>
      (not_lt_of_gt ((hF v u).mp hu).2) ((hB v u).mp hb).2
    have hun : F v ∪ B v = N v := by
      ext u
      simp only [Finset.mem_union, hF, hB, hn]
      constructor
      · tauto
      · intro h
        have hne : e.symm v ≠ e.symm u := fun eq => G.loopless.irrefl v (e.symm.injective eq ▸ h)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hlt⟩
    rw [← hun, Finset.card_union_of_disjoint hdis]
  let bad := Finset.univ.filter (fun v => k * w v < (N v).card)
  let q := fun v => (w v : ℝ)⁻¹
  have hq (v) : 0 ≤ q v := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hb (v) (hv : v ∈ bad) : 2 ≤ (B v).card * q v := by
    have hbad := (Finset.mem_filter.mp hv).2
    have hwpos : 0 < w v := by
      by_contra! hz
      have hnpos : 0 < (N v).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hnpos
      have hl := omega_le_of_clique G v {u}
        (by simpa [hn] using (hn v u).mp hu) (by simp)
      change _ ≤ w v at hl
      simp at hl
      omega
    have hmul : 3 * w v ≤ k * w v := Nat.mul_le_mul_right _ hk
    have hh := hsplit v
    have hf := hw v
    have hnat : 2 * w v ≤ (B v).card := by omega
    exact (le_mul_inv_iff₀ (by exact_mod_cast hwpos : (0 : ℝ) < w v)).2 (by exact_mod_cast hnat)
  have hout (v) : (∑ u ∈ F v, q u) ≤ 1 := by
    by_cases h : (F v).Nonempty
    · have hp := Finset.card_pos.mpr h
      calc
        _ ≤ ∑ u ∈ F v, ((F v).card : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro u hu
          exact inv_anti₀ (by exact_mod_cast hp) (by exact_mod_cast hw' v u hu)
        _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, Nat.ne_of_gt hp]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hswap : (∑ v, (B v).card * q v) = ∑ v, ∑ u ∈ F v, q u := by
    calc
      _ = ∑ v, ∑ u ∈ B v, q v := by simp [nsmul_eq_mul]
      _ = ∑ v, ∑ u : Fin n, if u ∈ B v then q v else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simp
      _ = ∑ u, ∑ v : Fin n, if u ∈ B v then q v else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        congr 1
        ext u
        simp [hB, hF, SimpleGraph.adj_comm G]
  have hcount : (2 : ℝ) * bad.card ≤ n := calc
    _ = ∑ v ∈ bad, (2 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ v ∈ bad, (B v).card * q v := Finset.sum_le_sum hb
    _ ≤ ∑ v, (B v).card * q v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => by positivity)
    _ = ∑ v, ∑ u ∈ F v, q u := hswap
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hout v)
    _ = n := by simp
  have hgood : goodCount G k =
      (Finset.univ.filter fun v => ¬ k * w v < (N v).card).card := by
    unfold goodCount
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, neighbor_card]
    rfl
  have htotal : (goodCount G k : ℕ) + bad.card = n := by
    rw [hgood, Nat.add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v => k * w v < (N v).card)).trans (by simp)
  have ht : (goodCount G k : ℝ) + bad.card = n := by exact_mod_cast htotal
  linarith

private def arc (r T i j : ℕ) : Prop :=
  i < j ∧ (if i < T then T + i * r ≤ j ∧ j < T + i * r + r else j - i ≤ r)

private def sample (r T : ℕ) : SimpleGraph (Fin ((r + 1) * T)) where
  Adj i j := arc r T i j ∨ arc r T j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i => by simp [arc]⟩

private theorem sample_chordal (r T : ℕ) : Chordal (sample r T) := by
  refine ⟨Equiv.refl _, ?_⟩
  intro i j k hij hik hjk A B
  change (arc r T i j ∨ arc r T j i) at A
  change (arc r T i k ∨ arc r T k i) at B
  have A := A.resolve_right (fun h => (not_lt_of_gt hij) h.1)
  have B := B.resolve_right (fun h => (not_lt_of_gt hik) h.1)
  change arc r T j k ∨ arc r T k j
  have step (a b : ℕ) (hab : a < b) (ha : arc r T i a) (hb : arc r T i b) :
      arc r T a b := by
    refine ⟨hab, ?_⟩
    by_cases hi : i.val < T
    · have ha' := ha.2
      have hb' := hb.2
      simp only [if_pos hi] at ha' hb'
      rw [if_neg (by omega : ¬ a < T)]
      omega
    · have hb' := hb.2
      simp only [if_neg hi] at hb'
      have := ha.1
      rw [if_neg (by omega : ¬ a < T)]
      omega
  rcases lt_or_gt_of_ne hjk with h | h
  · exact Or.inl (step _ _ h A B)
  · exact Or.inr (step _ _ h B A)

private theorem sample_clique_card (r T : ℕ) (s : Finset (Fin ((r + 1) * T)))
    (hs : (sample r T).IsClique (s : Set _)) : s.card ≤ r + 1 := by
  classical
  by_cases h : s.Nonempty
  · let v := s.min' h
    have hv : v ∈ s := Finset.min'_mem _ _
    let a := if v.val < T then T + v.val * r else v.val + 1
    have hsub : (s.erase v).map Fin.valEmbedding ⊆ Finset.Ico a (a + r) := by
      intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj
      have hne := Finset.ne_of_mem_erase hu
      have hus := Finset.mem_of_mem_erase hu
      have hlt : v < u := lt_of_le_of_ne (Finset.min'_le _ _ hus) hne.symm
      have hadj := hs hv hus hne.symm
      change arc r T v u ∨ arc r T u v at hadj
      have hau := (hadj.resolve_right (fun h => (not_lt_of_gt hlt) h.1)).2
      change u.val ∈ Finset.Ico a (a + r)
      rw [Finset.mem_Ico]
      by_cases hvT : v.val < T
      · simpa [a, hvT] using hau
      · simp only [if_neg hvT] at hau
        simp only [a, if_neg hvT]
        change v.val < u.val at hlt
        omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map, Nat.card_Ico, Finset.card_erase_of_mem hv] at hc
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem sample_omega (r T : ℕ) (v : Fin ((r + 1) * T)) :
    ((sample r T).induce ((sample r T).neighborSet v)).cliqueNum ≤ r := by
  classical
  let G := sample r T
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
  let f : G.neighborSet v ↪ Fin ((r + 1) * T) := ⟨Subtype.val, Subtype.val_injective⟩
  let t := s.map f
  have ht : G.IsClique (t : Set _) := by
    rw [Finset.coe_map]
    exact SimpleGraph.isClique_induce_iff.mp hs.isClique
  have ha (x) (hx : x ∈ t) : G.Adj v x := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact u.property
  have hv : v ∉ t := fun h => (ha v h).ne rfl
  have hc := sample_clique_card r T (insert v t)
    (by simpa only [Finset.coe_insert] using ht.insert (fun x hx _ => ha x hx))
  rw [Finset.card_insert_of_notMem hv, Finset.card_map, hs.card_eq] at hc
  change (G.induce (G.neighborSet v)).cliqueNum ≤ r
  omega

private theorem sample_degree (r : ℕ) (hr : 0 < r) (v : Fin ((r + 1) * r))
    (hv : 2 * r ≤ v.val) (hv' : v.val + r < (r + 1) * r) :
    2 * r + 1 ≤ ((sample r r).neighborSet v).ncard := by
  classical
  let G := sample r r
  let L := Finset.Ico (v.val - r) v.val
  let U := Finset.Ico (v.val + 1) (v.val + r + 1)
  let i := (v.val - r) / r
  have hi : i < r := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    have h := v.isLt
    have he : (r + 1) * r = r * r + r := by ring
    omega
  have hil := Nat.div_mul_le_self (v.val - r) r
  have hiu := Nat.mod_add_div (v.val - r) r
  rw [Nat.mul_comm r] at hiu
  have him := Nat.mod_lt (v.val - r) hr
  have hd : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h₁ := (Finset.mem_Ico.mp hx).2
    have h₂ := (Finset.mem_Ico.mp hy).1
    omega
  have hin : i ∉ L ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h <;>
      have h' := (Finset.mem_Ico.mp h).1 <;> omega
  have hsub : insert i (L ∪ U) ⊆ (G.neighborFinset v).map Fin.valEmbedding := by
    intro j hj
    have hj' := Finset.mem_insert.mp hj
    have hjlt : j < (r + 1) * r := by
      rcases hj' with rfl | hj'
      · rw [Nat.add_mul, one_mul]
        omega
      · rcases Finset.mem_union.mp hj' with h | h <;>
          have h' := (Finset.mem_Ico.mp h).2 <;> omega
    refine Finset.mem_map.mpr ⟨⟨j, hjlt⟩, (G.mem_neighborFinset v _).2 ?_, rfl⟩
    change arc r r v.val j ∨ arc r r j v.val
    rcases hj' with rfl | hj'
    · right
      refine ⟨by omega, ?_⟩
      rw [if_pos hi]
      change i * r ≤ v.val - r at hil
      change (v.val - r) % r + i * r = v.val - r at hiu
      omega
    · rcases Finset.mem_union.mp hj' with h | h
      · obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp h
        exact Or.inr ⟨h₂, by rw [if_neg (by omega : ¬ j < r)]; omega⟩
      · obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp h
        exact Or.inl ⟨by omega, by rw [if_neg (by omega : ¬ v.val < r)]; omega⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hin, Finset.card_union_of_disjoint hd,
    Finset.card_map] at hc
  simp only [L, U, Nat.card_Ico] at hc
  rw [neighbor_card]
  exact (show 2 * r + 1 ≤ (G.neighborFinset v).card by omega)

private theorem sample_good (r k : ℕ) (hr : 0 < r) (hk : k ≤ 2) :
    goodCount (sample r r) k ≤ 3 * r := by
  classical
  let n := (r + 1) * r
  let G := sample r r
  let s := Finset.univ.filter fun v : Fin n =>
    (G.neighborSet v).ncard ≤ k * (G.induce (G.neighborSet v)).cliqueNum
  have hsub : s.map Fin.valEmbedding ⊆ Finset.range (2 * r) ∪ Finset.Ico (n - r) n := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    have hv' := (Finset.mem_filter.mp hv).2
    by_contra h
    simp only [Fin.valEmbedding, Function.Embedding.coeFn_mk, Finset.mem_union,
      Finset.mem_range, Finset.mem_Ico, not_or, not_lt] at h
    have h₁ : 2 * r ≤ v.val := h.1
    have h₂ : v.val + r < n := by
      have := v.isLt
      dsimp [n] at *
      omega
    have hd := sample_degree r hr v h₁ h₂
    have hw := sample_omega r r v
    have hm : k * (G.induce (G.neighborSet v)).cliqueNum ≤ 2 * r :=
      Nat.mul_le_mul hk hw
    change 2 * r + 1 ≤ (G.neighborSet v).ncard at hd
    omega
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Finset.card_range, Nat.card_Ico] at hc
  change s.card ≤ 3 * r
  omega

theorem OMA.solution : type_of% @OMA.S_mo_277808_c2.main := by
  intro k
  constructor
  · rintro ⟨ε, hε, h⟩
    by_contra hk
    obtain ⟨r, hr⟩ := exists_nat_gt (3 / ε)
    have hr' : 0 < r := by
      have hp : (0 : ℝ) < 3 / ε := by positivity
      exact_mod_cast hp.trans hr
    have hb := sample_good r k hr' (by omega)
    have hl := h ((r + 1) * r) (sample r r) (sample_chordal r r)
    have hb' : (goodCount (sample r r) k : ℝ) ≤ 3 * r := by exact_mod_cast hb
    have hc := (div_lt_iff₀ hε).mp hr
    push_cast at hl
    have hp : (0 : ℝ) < r := by exact_mod_cast hr'
    nlinarith [mul_pos (show 0 < (r : ℝ) * ε - 3 by linarith) hp, mul_pos hε hp]
  · intro hk
    exact ⟨1/2, by norm_num, fun n G hG => guarantee hk n G hG⟩
