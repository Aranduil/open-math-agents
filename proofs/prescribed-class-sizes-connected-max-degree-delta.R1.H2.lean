import OMAReductions.R_prescribed_class_sizes_connected_max_degree_delta_R1

-- Step prescribed-class-sizes-connected-max-degree-delta.R1.H2: hypothesis H2 of reduction prescribed-class-sizes-connected-max-degree-delta.R1
-- Equitable 2-coloring of finite simple graphs with maxDegree ≤ 2 and no odd-cycle components.
-- Credit: @chelindos-eng

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private def IsPathList (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ (∀ v ∈ L, v ∈ S) ∧ ∀ i : ℕ, (h : i + 1 < L.length) → G.Adj L[i] L[i + 1]

omit [Fintype V] in
private lemma pathList_length_le_card {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {L : List V} (hP : IsPathList G S L) : L.length ≤ S.card := by
  have hsub : L.toFinset ⊆ S := by
    intro v hv
    exact hP.2.2.1 v (List.mem_toFinset.mp hv)
  calc
    L.length = L.toFinset.card := (List.toFinset_card_of_nodup hP.2.1).symm
    _ ≤ S.card := Finset.card_le_card hsub

omit [Fintype V] in
private lemma exists_maximal_path_aux {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} :
    ∀ k : ℕ, ∀ L : List V, IsPathList G S L → S.card - L.length ≤ k →
      ∃ M : List V, IsPathList G S M ∧ M.head? = L.head? ∧
        ∀ (hne : M ≠ []), ∀ y ∈ S,
          G.Adj (M[M.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) y →
          y ∈ M := by
  intro k
  induction k with
  | zero =>
    intro L hP hk
    refine ⟨L, hP, rfl, ?_⟩
    intro _ y hy _
    by_contra hyn
    have hcard : L.length < S.card := by
      have hsub : insert y L.toFinset ⊆ S := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hy
        · exact hP.2.2.1 v (List.mem_toFinset.mp hv)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyn]), List.toFinset_card_of_nodup hP.2.1] at hle
      omega
    omega
  | succ k ih =>
    intro L hP hk
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hP.1
    by_cases h : ∃ y ∈ S, G.Adj (L[L.length - 1]'(by omega)) y ∧ y ∉ L
    · rcases h with ⟨y, hy, hadj, hyn⟩
      let L' : List V := L ++ [y]
      have hP' : IsPathList G S L' := by
        refine ⟨by simp [L'], ?_, ?_, ?_⟩
        · exact List.nodup_append.mpr ⟨hP.2.1, List.nodup_singleton y, by
            intro a ha b hb
            simp only [List.mem_singleton] at hb
            subst hb
            intro heq
            exact hyn (heq ▸ ha)⟩
        · intro v hv
          simp only [L', List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact hP.2.2.1 v hv
          · exact hy
        · intro i hi
          have hlen : L'.length = L.length + 1 := by simp [L']
          by_cases hlt : i + 1 < L.length
          · have h1 : L'[i]'(by omega) = L[i]'(by omega) := List.getElem_append_left (by omega)
            have h2 : L'[i + 1]'(by omega) = L[i + 1]'(by omega) := List.getElem_append_left hlt
            rw [h1, h2]
            exact hP.2.2.2 i hlt
          · have hieq : i = L.length - 1 := by omega
            have h1 : L'[i]'(by omega) = L[L.length - 1]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
              congr
            have h2 : L'[i + 1]'(by omega) = y := by
              have : i + 1 = L.length := by omega
              simp [L', this]
            rw [h1, h2]
            exact hadj
      have hlen' : L'.length = L.length + 1 := by simp [L']
      have hle' := pathList_length_le_card hP'
      obtain ⟨M, hM, hhead, hmax⟩ := ih L' hP' (by omega)
      refine ⟨M, hM, ?_, hmax⟩
      rw [hhead]
      exact List.head?_append_of_ne_nil _ hP.1
    · push Not at h
      exact ⟨L, hP, rfl, fun _ y hy hadj => h y hy hadj⟩

omit [Fintype V] in
private lemma exists_maximal_path {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {v₀ : V} (hv₀ : v₀ ∈ S) :
    ∃ M : List V, IsPathList G S M ∧
      (∀ (hpos : 0 < M.length), M[0]'hpos = v₀) ∧
      (∀ (hne : M ≠ []), ∀ y ∈ S,
        G.Adj (M[M.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) y →
        y ∈ M) := by
  have hP0 : IsPathList G S [v₀] := by
    refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_singleton] at hv
      exact hv ▸ hv₀
    · intro i hi
      simp at hi
  obtain ⟨M, hM, hhead, hmax⟩ := exists_maximal_path_aux (G := G) (S := S) S.card [v₀] hP0 (by omega)
  refine ⟨M, hM, ?_, hmax⟩
  intro hpos
  have h1 : M.head? = some (M[0]'hpos) := by
    cases M with
    | nil => simp at hpos
    | cons a as => simp
  rw [h1] at hhead
  exact Option.some.inj hhead

omit [Fintype V] [DecidableEq V] in
private lemma neighbor_eq_single {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {x a z : V} (hdeg : (S.filter (G.Adj x)).card ≤ 1)
    (ha : a ∈ S) (hxa : G.Adj x a) (hz : z ∈ S) (hxz : G.Adj x z) : z = a := by
  have hsub : ({a} : Finset V) ⊆ S.filter (G.Adj x) := by
    intro w hw
    simp only [Finset.mem_singleton] at hw
    subst hw
    exact Finset.mem_filter.mpr ⟨ha, hxa⟩
  have heq : ({a} : Finset V) = S.filter (G.Adj x) :=
    Finset.eq_of_subset_of_card_le hsub (by simpa using hdeg)
  have hzm : z ∈ ({a} : Finset V) := heq ▸ Finset.mem_filter.mpr ⟨hz, hxz⟩
  exact Finset.mem_singleton.mp hzm

omit [Fintype V] in
private lemma neighbor_eq_pair {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {x a b z : V} (hdeg : (S.filter (G.Adj x)).card ≤ 2)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hz : z ∈ S) (hxz : G.Adj x z) : z = a ∨ z = b := by
  have hsub : ({a, b} : Finset V) ⊆ S.filter (G.Adj x) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hxa⟩
    · exact Finset.mem_filter.mpr ⟨hb, hxb⟩
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  have heq : ({a, b} : Finset V) = S.filter (G.Adj x) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hzm : z ∈ ({a, b} : Finset V) := heq ▸ Finset.mem_filter.mpr ⟨hz, hxz⟩
  simpa using hzm

omit [Fintype V] in
private lemma interior_neighbor_eq {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 2)
    {M : List V} (hP : IsPathList G S M)
    {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < M.length)
    {z : V} (hz : z ∈ S) (hadj : G.Adj (M[i]'(by omega)) z) :
    z = M[i - 1]'(by omega) ∨ z = M[i + 1]'(hi1) := by
  have hmi : M[i]'(by omega) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
  have ha : M[i - 1]'(by omega) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
  have hb : M[i + 1]'(hi1) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
  have hab : M[i - 1]'(by omega) ≠ M[i + 1]'(hi1) := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
    omega
  have hxa : G.Adj (M[i]'(by omega)) (M[i - 1]'(by omega)) := by
    have hstep := hP.2.2.2 (i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    have hstep' : G.Adj (M[i - 1]'(by omega)) (M[i]'(by omega)) := by
      simpa [hidx] using hstep
    exact hstep'.symm
  have hxb : G.Adj (M[i]'(by omega)) (M[i + 1]'(hi1)) := hP.2.2.2 i hi1
  exact neighbor_eq_pair (hdeg _ hmi) ha hb hab hxa hxb hz hadj

private lemma card_parity_range (m p : ℕ) (hp : p < 2) :
    ((Finset.range m).filter (fun i => i % 2 = p)).card =
      if p = 0 then (m + 1) / 2 else m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hm : m % 2 = p
    · rw [if_pos hm, Finset.card_insert_of_notMem (by simp), ih]
      by_cases hp0 : p = 0 <;> simp [hp0] <;> omega
    · rw [if_neg hm, ih]
      by_cases hp0 : p = 0 <;> simp [hp0] <;> omega

omit [Fintype V] in
private lemma card_alt_color_list (M : List V) (hnd : M.Nodup) (a q : Fin 2) :
    (M.toFinset.filter (fun u => (⟨(a.val + M.idxOf u) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = q)).card =
      if q = a then (M.length + 1) / 2 else M.length / 2 := by
  let p : ℕ := (q.val + a.val) % 2
  have hp : p < 2 := Nat.mod_lt _ (by omega)
  have hbij :
      (M.toFinset.filter (fun u => (⟨(a.val + M.idxOf u) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = q)).card =
      ((Finset.range M.length).filter (fun i => i % 2 = p)).card := by
    refine Finset.card_bij (fun u _ => M.idxOf u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, List.mem_toFinset] at hu
      rcases hu with ⟨hum, hcol⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.idxOf_lt_length_of_mem hum), ?_⟩
      have hval : (a.val + M.idxOf u) % 2 = q.val := congrArg Fin.val hcol
      omega
    · intro u hu v hv heq
      simp only [Finset.mem_filter, List.mem_toFinset] at hu hv
      have hu_lt := List.idxOf_lt_length_of_mem hu.1
      have hv_lt := List.idxOf_lt_length_of_mem hv.1
      have h1 : M[M.idxOf u]'hu_lt = u := List.getElem_idxOf hu_lt
      have h2 : M[M.idxOf v]'hv_lt = v := List.getElem_idxOf hv_lt
      calc
        u = M[M.idxOf u]'hu_lt := h1.symm
        _ = M[M.idxOf v]'hv_lt := by congr
        _ = v := h2
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨hlt, hmod⟩
      refine ⟨M[i]'hlt, ?_, List.Nodup.idxOf_getElem hnd i hlt⟩
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), ?_⟩
      apply Fin.ext
      change (a.val + M.idxOf (M[i]'hlt)) % 2 = q.val
      rw [List.Nodup.idxOf_getElem hnd i hlt]
      omega
  rw [hbij, card_parity_range M.length p hp]
  have heq : (p = 0) ↔ (q = a) := by
    constructor
    · intro h
      apply Fin.ext
      omega
    · intro h
      subst h
      omega
  simp [heq]

omit [Fintype V] in
private lemma card_filter_union_color (S : Finset V) (M : List V) (hsub : ∀ v ∈ M, v ∈ S)
    (c c' : V → Fin 2) (q : Fin 2)
    (hout : ∀ v ∈ S \ M.toFinset, c' v = c v) :
    (S.filter (fun v => c' v = q)).card =
      ((S \ M.toFinset).filter (fun v => c v = q)).card +
      (M.toFinset.filter (fun v => c' v = q)).card := by
  have hMsub : M.toFinset ⊆ S := fun v hv => hsub v (List.mem_toFinset.mp hv)
  have hpart : S = (S \ M.toFinset) ∪ M.toFinset := (Finset.sdiff_union_of_subset hMsub).symm
  have hfil : (S \ M.toFinset).filter (fun v => c' v = q) = (S \ M.toFinset).filter (fun v => c v = q) :=
    Finset.filter_congr (fun v hv => by rw [hout v hv])
  conv_lhs => rw [hpart]
  rw [Finset.filter_union, Finset.card_union_of_disjoint, hfil]
  exact Finset.disjoint_filter_filter disjoint_sdiff_self_left

omit [Fintype V] in
private lemma eq2_color_subset {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      (∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 2) →
      (∀ (k : ℕ), 3 ≤ k → Odd k → ∀ f : Fin k → V, Function.Injective f →
        (∀ i : Fin k, f i ∈ S) →
        (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) → False) →
      ∃ c : V → Fin 2,
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin 2,
          ((S.filter (fun v => c v = i)).card : ℤ) -
          ((S.filter (fun v => c v = j)).card : ℤ) ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hdeg hnoodd
    -- Case 1: S empty
    by_cases hS : S.Nonempty
    swap
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro u hu; simp [hSe] at hu
      · intro i j; simp [hSe]
    -- Case 2: vertex of degree 0 in S
    by_cases hdeg0 : ∃ v ∈ S, (S.filter (G.Adj v)).card = 0
    · rcases hdeg0 with ⟨v, hv, hv0⟩
      let T : Finset V := S.erase v
      have hTcard : T.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hv
      have hTdeg : ∀ x ∈ T, (T.filter (G.Adj x)).card ≤ 2 := by
        intro x hx
        have hsub : T.filter (G.Adj x) ⊆ S.filter (G.Adj x) :=
          Finset.filter_subset_filter _ (Finset.erase_subset v S)
        exact (Finset.card_le_card hsub).trans (hdeg x (Finset.mem_of_mem_erase hx))
      have hTnoodd : ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ f : Fin k → V, Function.Injective f →
          (∀ i : Fin k, f i ∈ T) →
          (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) → False :=
        fun k hk hodd f hf hfm hadj =>
          hnoodd k hk hodd f hf (fun i => Finset.mem_of_mem_erase (hfm i)) hadj
      obtain ⟨c, hprop, heq⟩ := ih T.card hTcard T rfl hTdeg hTnoodd
      let c0 := (T.filter (fun u => c u = 0)).card
      let c1 := (T.filter (fun u => c u = 1)).card
      let a : Fin 2 := if c0 ≤ c1 then 0 else 1
      let c' : V → Fin 2 := fun u => if u = v then a else c u
      have hcnt : ∀ q : Fin 2,
          (S.filter (fun u => c' u = q)).card =
          (T.filter (fun u => c u = q)).card + (if a = q then 1 else 0) := by
        intro q
        have hfil : S.filter (fun u => c' u = q) =
            (if a = q then {v} else ∅) ∪ T.filter (fun u => c u = q) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_union]
          by_cases huv : u = v
          · subst huv
            by_cases haq : a = q <;> simp [c', T, hv, haq]
          · have hmem : u ∈ S ↔ u ∈ T := by simp [T, huv]
            by_cases haq : a = q <;> simp [c', huv, hmem, haq]
        rw [hfil, Finset.card_union_of_disjoint]
        · by_cases haq : a = q <;> simp [haq, add_comm]
        · by_cases haq : a = q
          · simp [haq, T]
          · simp [haq]
      refine ⟨c', ?_, ?_⟩
      · intro u hu w hw hadj
        have hv_no : ∀ z ∈ S, ¬ G.Adj v z := by
          intro z hz h
          have : z ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hz, h⟩
          have hem : S.filter (G.Adj v) = ∅ := Finset.card_eq_zero.mp hv0
          simp [hem] at this
        by_cases huv : u = v
        · subst huv; exact (hv_no w hw hadj).elim
        by_cases hwv : w = v
        · subst hwv; exact (hv_no u hu hadj.symm).elim
        simp only [c', huv, hwv, ↓reduceIte]
        exact hprop u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj
      · intro i j
        have h01 := heq 0 1
        have h10 := heq 1 0
        rw [hcnt i, hcnt j]
        fin_cases i <;> fin_cases j <;> simp [a, c0, c1] <;> split_ifs <;> omega
    -- Case 3: vertex of degree 1 in S (maximal path)
    by_cases hdeg1 : ∃ v₀ ∈ S, (S.filter (G.Adj v₀)).card = 1
    · rcases hdeg1 with ⟨v₀, hv₀, hv01⟩
      obtain ⟨M, hP, hhead, hmax⟩ := exists_maximal_path (G := G) hv₀
      have hpos : 0 < M.length := List.length_pos_of_ne_nil hP.1
      have hM0 : M[0]'hpos = v₀ := hhead hpos
      have hm2 : 2 ≤ M.length := by
        by_contra hlt
        have hm1 : M.length = 1 := by omega
        have hne : (S.filter (G.Adj v₀)).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨u, hu⟩
        have ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
        have hlast_eq : M[M.length - 1]'(by omega) = v₀ := by
          have : M.length - 1 = 0 := by omega
          simpa [this] using hM0
        have huM : u ∈ M := hmax hP.1 u huS (hlast_eq ▸ hadj)
        have hu_lt := List.idxOf_lt_length_of_mem huM
        have hu_eq : u = M[0]'hpos := by
          have h0 : M.idxOf u = 0 := by omega
          have hg := List.getElem_idxOf hu_lt
          simpa [h0] using hg.symm
        exact G.loopless.irrefl v₀ (by rwa [hu_eq, hM0] at hadj)
      have hno_chord : ∀ (i j : ℕ) (hi : i < M.length) (hj : j < M.length),
          G.Adj (M[i]'hi) (M[j]'hj) → i + 1 = j ∨ j + 1 = i := by
        have haux : ∀ (i j : ℕ) (hi : i < M.length) (hj : j < M.length),
            i < j → G.Adj (M[i]'hi) (M[j]'hj) → i + 1 = j := by
          intro i j hi hj hij hadj
          by_cases hi0 : i = 0
          · subst hi0
            have h0adj : G.Adj v₀ (M[j]'hj) := by rwa [← hM0]
            have h1adj : G.Adj v₀ (M[1]'(by omega)) := by
              have hstep := hP.2.2.2 0 (by omega)
              rwa [hM0] at hstep
            have hjm := hP.2.2.1 _ (List.getElem_mem hj)
            have h1m := hP.2.2.1 _ (List.getElem_mem (show 1 < M.length by omega))
            have heq := neighbor_eq_single (by omega) h1m h1adj hjm h0adj
            have hidx := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
            omega
          · have hnb := interior_neighbor_eq hdeg hP (by omega) (by omega)
              (hP.2.2.1 _ (List.getElem_mem hj)) hadj
            rcases hnb with hnb | hnb
            · have := (List.Nodup.getElem_inj_iff hP.2.1).mp hnb; omega
            · have := (List.Nodup.getElem_inj_iff hP.2.1).mp hnb; omega
        intro i j hi hj hadj
        have hne : i ≠ j := by
          intro heq
          subst heq
          exact G.loopless.irrefl _ hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (haux i j hi hj hlt hadj)
        · exact Or.inr (haux j i hj hi hgt hadj.symm)
      have hclosed : ∀ (i : ℕ) (hi : i < M.length) (z : V), z ∈ S →
          G.Adj (M[i]'hi) z → z ∈ M := by
        intro i hi z hz hadj
        by_cases hi0 : i = 0
        · subst hi0
          have h0adj : G.Adj v₀ z := by rwa [← hM0]
          have h1adj : G.Adj v₀ (M[1]'(by omega)) := by
            have hstep := hP.2.2.2 0 (by omega)
            rwa [hM0] at hstep
          have h1m := hP.2.2.1 _ (List.getElem_mem (show 1 < M.length by omega))
          have heq := neighbor_eq_single (by omega) h1m h1adj hz h0adj
          exact heq ▸ List.getElem_mem (by omega)
        · by_cases hil : i + 1 < M.length
          · have hnb := interior_neighbor_eq hdeg hP (by omega) hil hz hadj
            rcases hnb with rfl | rfl <;> exact List.getElem_mem _
          · have hieq : i = M.length - 1 := by omega
            have hadj' : G.Adj (M[M.length - 1]'(by omega)) z := by
              convert hadj using 2
              omega
            exact hmax hP.1 z hz hadj'
      let T : Finset V := S \ M.toFinset
      have hTcard : T.card < n := by
        rw [← hcard]
        have hMsub : M.toFinset ⊆ S := fun v hv => hP.2.2.1 v (List.mem_toFinset.mp hv)
        have hMpos : 0 < M.toFinset.card := by
          rw [List.toFinset_card_of_nodup hP.2.1]
          exact hpos
        rw [Finset.card_sdiff_of_subset hMsub]
        have hle := Finset.card_le_card hMsub
        omega
      have hTdeg : ∀ x ∈ T, (T.filter (G.Adj x)).card ≤ 2 := by
        intro x hx
        have hsub : T.filter (G.Adj x) ⊆ S.filter (G.Adj x) :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        exact (Finset.card_le_card hsub).trans (hdeg x (Finset.mem_sdiff.mp hx).1)
      have hTnoodd : ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ f : Fin k → V, Function.Injective f →
          (∀ i : Fin k, f i ∈ T) →
          (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) → False :=
        fun k hk hodd f hf hfm hadj =>
          hnoodd k hk hodd f hf (fun i => (Finset.mem_sdiff.mp (hfm i)).1) hadj
      obtain ⟨c, hprop, heq⟩ := ih T.card hTcard T rfl hTdeg hTnoodd
      let c0 := (T.filter (fun u => c u = 0)).card
      let c1 := (T.filter (fun u => c u = 1)).card
      let a : Fin 2 := if c0 ≤ c1 then 0 else 1
      let c' : V → Fin 2 := fun u =>
        if u ∈ M then ⟨(a.val + M.idxOf u) % 2, Nat.mod_lt _ (by omega)⟩ else c u
      refine ⟨c', ?_, ?_⟩
      · intro u hu w hw hadj
        by_cases huM : u ∈ M <;> by_cases hwM : w ∈ M
        · have hu_lt := List.idxOf_lt_length_of_mem huM
          have hw_lt := List.idxOf_lt_length_of_mem hwM
          have h1 : M[M.idxOf u]'hu_lt = u := List.getElem_idxOf hu_lt
          have h2 : M[M.idxOf w]'hw_lt = w := List.getElem_idxOf hw_lt
          have hadj' : G.Adj (M[M.idxOf u]'hu_lt) (M[M.idxOf w]'hw_lt) := by rwa [h1, h2]
          have hdiff := hno_chord (M.idxOf u) (M.idxOf w) hu_lt hw_lt hadj'
          simp only [c', huM, hwM, ↓reduceIte, ne_eq, Fin.ext_iff]
          omega
        · have hu_lt := List.idxOf_lt_length_of_mem huM
          have hadj' : G.Adj (M[M.idxOf u]'hu_lt) w := by rwa [List.getElem_idxOf hu_lt]
          exact (hwM (hclosed (M.idxOf u) hu_lt w hw hadj')).elim
        · have hw_lt := List.idxOf_lt_length_of_mem hwM
          have hadj' : G.Adj (M[M.idxOf w]'hw_lt) u := by rw [List.getElem_idxOf hw_lt]; exact hadj.symm
          exact (huM (hclosed (M.idxOf w) hw_lt u hu hadj')).elim
        · simp only [c', huM, hwM, ↓reduceIte]
          exact hprop u (Finset.mem_sdiff.mpr ⟨hu, by simp [huM]⟩)
            w (Finset.mem_sdiff.mpr ⟨hw, by simp [hwM]⟩) hadj
      · intro i j
        have hcnt : ∀ q : Fin 2,
            (S.filter (fun v => c' v = q)).card =
            (T.filter (fun v => c v = q)).card +
              (if q = a then (M.length + 1) / 2 else M.length / 2) := by
          intro q
          rw [card_filter_union_color S M hP.2.2.1 c c' q (by
            intro v hv
            have hvn : v ∉ M := by
              have := (Finset.mem_sdiff.mp hv).2
              simpa using this
            simp [c', hvn])]
          have hMfil : M.toFinset.filter (fun v => c' v = q) =
              M.toFinset.filter (fun v =>
                (⟨(a.val + M.idxOf v) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = q) := by
            ext v
            simp only [Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨hv, hq⟩; exact ⟨hv, by simpa [c', hv] using hq⟩
            · rintro ⟨hv, hq⟩; exact ⟨hv, by simpa [c', hv] using hq⟩
          rw [hMfil, card_alt_color_list M hP.2.1 a q]
        have h01 := heq 0 1
        have h10 := heq 1 0
        rw [hcnt i, hcnt j]
        fin_cases i <;> fin_cases j <;> simp [a, c0, c1] <;> split_ifs <;> omega
    -- Case 4: every vertex in S has degree 2 (even cycle)
    · have hdeg2 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 2 := by
        intro v hv
        have hle := hdeg v hv
        have hne0 : (S.filter (G.Adj v)).card ≠ 0 := fun h => hdeg0 ⟨v, hv, h⟩
        have hne1 : (S.filter (G.Adj v)).card ≠ 1 := fun h => hdeg1 ⟨v, hv, h⟩
        omega
      obtain ⟨v₀, hv₀⟩ := hS
      obtain ⟨M, hP, hhead, hmax⟩ := exists_maximal_path (G := G) hv₀
      have hpos : 0 < M.length := List.length_pos_of_ne_nil hP.1
      have hM0 : M[0]'hpos = v₀ := hhead hpos
      have hm3 : 3 ≤ M.length := by
        by_contra hlt
        have hcases : M.length = 1 ∨ M.length = 2 := by omega
        rcases hcases with hm1 | hm2
        · have hne : (S.filter (G.Adj v₀)).Nonempty :=
            Finset.card_pos.mp (by rw [hdeg2 v₀ hv₀]; omega)
          rcases hne with ⟨u, hu⟩
          have ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
          have hlast_eq : M[M.length - 1]'(by omega) = v₀ := by
            have : M.length - 1 = 0 := by omega
            simpa [this] using hM0
          have huM : u ∈ M := hmax hP.1 u huS (hlast_eq ▸ hadj)
          have hu_lt := List.idxOf_lt_length_of_mem huM
          have hu_eq : u = v₀ := by
            have h0 : M.idxOf u = 0 := by omega
            calc
              u = M[M.idxOf u]'hu_lt := (List.getElem_idxOf hu_lt).symm
              _ = M[0]'hpos := by congr
              _ = v₀ := hM0
          exact G.loopless.irrefl v₀ (hu_eq ▸ hadj)
        · have hlast_mem : M[1]'(by omega) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
          have hcard2 : 1 < (S.filter (G.Adj (M[1]'(by omega)))).card := by
            rw [hdeg2 _ hlast_mem]; omega
          obtain ⟨u, hu, hune⟩ := Finset.exists_mem_ne hcard2 v₀
          have ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
          have hlast_eq : M[M.length - 1]'(by omega) = M[1]'(by omega) := by
            congr 1; omega
          have huM : u ∈ M := hmax hP.1 u huS (hlast_eq ▸ hadj)
          have hu_lt := List.idxOf_lt_length_of_mem huM
          have hidx_cases : M.idxOf u = 0 ∨ M.idxOf u = 1 := by omega
          rcases hidx_cases with h0 | h1
          · have : u = v₀ := by
              calc
                u = M[M.idxOf u]'hu_lt := (List.getElem_idxOf hu_lt).symm
                _ = M[0]'hpos := by congr
                _ = v₀ := hM0
            exact hune this
          · have : u = M[1]'(by omega) := by
              calc
                u = M[M.idxOf u]'hu_lt := (List.getElem_idxOf hu_lt).symm
                _ = M[1]'(by omega) := by congr
            exact G.loopless.irrefl _ (this ▸ hadj)
      have hback : G.Adj (M[M.length - 1]'(by omega)) (M[0]'hpos) := by
        have hlast_mem : M[M.length - 1]'(by omega) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
        have hcard2 : 1 < (S.filter (G.Adj (M[M.length - 1]'(by omega)))).card := by
          rw [hdeg2 _ hlast_mem]; omega
        obtain ⟨y, hy, hyne⟩ := Finset.exists_mem_ne hcard2 (M[M.length - 2]'(by omega))
        have ⟨hyS, hadj⟩ := Finset.mem_filter.mp hy
        have hyM : y ∈ M := hmax hP.1 y hyS hadj
        let j := M.idxOf y
        have hj_lt : j < M.length := List.idxOf_lt_length_of_mem hyM
        have hy_eq : M[j]'hj_lt = y := List.getElem_idxOf hj_lt
        have hj_ne_last : j ≠ M.length - 1 := by
          intro h
          have : y = M[M.length - 1]'(by omega) := by
            calc y = M[j]'hj_lt := hy_eq.symm
              _ = M[M.length - 1]'(by omega) := by congr
          exact G.loopless.irrefl _ (this ▸ hadj)
        have hj_ne_prev : j ≠ M.length - 2 := by
          intro h
          have : y = M[M.length - 2]'(by omega) := by
            calc y = M[j]'hj_lt := hy_eq.symm
              _ = M[M.length - 2]'(by omega) := by congr
          exact hyne this
        have hj0 : j = 0 := by
          by_contra h0
          have hnb := interior_neighbor_eq hdeg hP (show 0 < j by omega) (show j + 1 < M.length by omega)
            hlast_mem (hy_eq.symm ▸ hadj.symm)
          rcases hnb with hnb | hnb
          · have := (List.Nodup.getElem_inj_iff hP.2.1).mp hnb; omega
          · have := (List.Nodup.getElem_inj_iff hP.2.1).mp hnb; omega
        have : y = M[0]'hpos := by rw [← hy_eq]; congr
        exact this ▸ hadj
      have hcycle_nb : ∀ (i : ℕ) (hi : i < M.length) (z : V), z ∈ S →
          G.Adj (M[i]'hi) z →
          z = M[(i + M.length - 1) % M.length]'(Nat.mod_lt _ (by omega)) ∨
          z = M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega)) := by
        intro i hi z hz hadj
        by_cases hi0 : i = 0
        · subst hi0
          have h1m : M[1]'(by omega) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
          have hlm : M[M.length - 1]'(by omega) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
          have hne : M[M.length - 1]'(by omega) ≠ M[1]'(by omega) := by
            intro h
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp h
            omega
          have hnb := neighbor_eq_pair (hdeg _ (hP.2.2.1 _ (List.getElem_mem hi)))
            hlm h1m hne hback.symm (hP.2.2.2 0 (by omega)) hz hadj
          have hm1 : (0 + M.length - 1) % M.length = M.length - 1 := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          have hp1 : (0 + 1) % M.length = 1 := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rcases hnb with rfl | rfl
          · left; congr 1; exact hm1.symm
          · right; congr 1; exact hp1.symm
        · by_cases hil : i + 1 < M.length
          · have hnb := interior_neighbor_eq hdeg hP (by omega) hil hz hadj
            have hm1 : (i + M.length - 1) % M.length = i - 1 := by
              have : i + M.length - 1 = (i - 1) + M.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hp1 : (i + 1) % M.length = i + 1 := Nat.mod_eq_of_lt hil
            rcases hnb with rfl | rfl
            · left; congr 1; exact hm1.symm
            · right; congr 1; exact hp1.symm
          · have hieq : i = M.length - 1 := by omega
            have hpm : M[M.length - 2]'(by omega) ∈ S := hP.2.2.1 _ (List.getElem_mem _)
            have h0m : M[0]'hpos ∈ S := hP.2.2.1 _ (List.getElem_mem _)
            have hne : M[M.length - 2]'(by omega) ≠ M[0]'hpos := by
              intro h
              have := (List.Nodup.getElem_inj_iff hP.2.1).mp h
              omega
            have hadj_prev : G.Adj (M[M.length - 1]'(by omega)) (M[M.length - 2]'(by omega)) := by
              have hstep := hP.2.2.2 (M.length - 2) (by omega)
              have hidx : M.length - 2 + 1 = M.length - 1 := by omega
              have hstep' : G.Adj (M[M.length - 2]'(by omega)) (M[M.length - 1]'(by omega)) := by
                simpa [hidx] using hstep
              exact hstep'.symm
            have hadj_last : G.Adj (M[M.length - 1]'(by omega)) z := by
              convert hadj using 2
              exact hieq.symm
            have hnb := neighbor_eq_pair (hdeg _ (hP.2.2.1 _ (List.getElem_mem (show M.length - 1 < M.length by omega))))
              hpm h0m hne hadj_prev hback hz hadj_last
            have hm1 : (i + M.length - 1) % M.length = M.length - 2 := by
              have : i + M.length - 1 = (M.length - 2) + M.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hp1 : (i + 1) % M.length = 0 := by
              have : i + 1 = M.length := by omega
              rw [this, Nat.mod_self]
            rcases hnb with rfl | rfl
            · left; congr 1; exact hm1.symm
            · right; congr 1; exact hp1.symm
      have heven : M.length % 2 = 0 := by
        by_contra hodd_mod
        have hodd : Odd M.length := Nat.odd_iff.mpr (by omega)
        let f : Fin M.length → V := fun i => M[i.val]'i.isLt
        have hfinj : Function.Injective f := by
          intro i j hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hP.2.1).mp hij)
        have hfmem : ∀ i : Fin M.length, f i ∈ S := fun i => hP.2.2.1 _ (List.getElem_mem i.isLt)
        have hfadj : ∀ i : Fin M.length,
            G.Adj (f i) (f ⟨(i.val + 1) % M.length, Nat.mod_lt _ (by omega)⟩) := by
          intro i
          by_cases hlt : i.val + 1 < M.length
          · have hmod : (i.val + 1) % M.length = i.val + 1 := Nat.mod_eq_of_lt hlt
            show G.Adj (M[i.val]'i.isLt) (M[(i.val + 1) % M.length]'(Nat.mod_lt _ (by omega)))
            convert hP.2.2.2 i.val hlt using 2
          · have hieq : i.val = M.length - 1 := by omega
            have hmod : (i.val + 1) % M.length = 0 := by
              have : i.val + 1 = M.length := by omega
              rw [this, Nat.mod_self]
            show G.Adj (M[i.val]'i.isLt) (M[(i.val + 1) % M.length]'(Nat.mod_lt _ (by omega)))
            convert hback using 2
        exact hnoodd M.length hm3 hodd f hfinj hfmem hfadj
      let T : Finset V := S \ M.toFinset
      have hTcard : T.card < n := by
        rw [← hcard]
        have hMsub : M.toFinset ⊆ S := fun v hv => hP.2.2.1 v (List.mem_toFinset.mp hv)
        have hMpos : 0 < M.toFinset.card := by
          rw [List.toFinset_card_of_nodup hP.2.1]
          exact hpos
        rw [Finset.card_sdiff_of_subset hMsub]
        have hle := Finset.card_le_card hMsub
        omega
      have hTdeg : ∀ x ∈ T, (T.filter (G.Adj x)).card ≤ 2 := by
        intro x hx
        have hsub : T.filter (G.Adj x) ⊆ S.filter (G.Adj x) :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        exact (Finset.card_le_card hsub).trans (hdeg x (Finset.mem_sdiff.mp hx).1)
      have hTnoodd : ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ f : Fin k → V, Function.Injective f →
          (∀ i : Fin k, f i ∈ T) →
          (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) → False :=
        fun k hk hodd f hf hfm hadj =>
          hnoodd k hk hodd f hf (fun i => (Finset.mem_sdiff.mp (hfm i)).1) hadj
      obtain ⟨c, hprop, heq⟩ := ih T.card hTcard T rfl hTdeg hTnoodd
      let c' : V → Fin 2 := fun u =>
        if u ∈ M then ⟨((0 : Fin 2).val + M.idxOf u) % 2, Nat.mod_lt _ (by omega)⟩ else c u
      refine ⟨c', ?_, ?_⟩
      · intro u hu w hw hadj
        by_cases huM : u ∈ M <;> by_cases hwM : w ∈ M
        · have hu_lt := List.idxOf_lt_length_of_mem huM
          have hw_lt := List.idxOf_lt_length_of_mem hwM
          have h1 : M[M.idxOf u]'hu_lt = u := List.getElem_idxOf hu_lt
          have h2 : M[M.idxOf w]'hw_lt = w := List.getElem_idxOf hw_lt
          have hnb := hcycle_nb (M.idxOf u) hu_lt w hw (by rwa [h1])
          simp only [c', huM, hwM, ↓reduceIte, ne_eq, Fin.ext_iff]
          have h2dvd : 2 ∣ M.length := Nat.dvd_of_mod_eq_zero heven
          simp only [Fin.val_zero, zero_add]
          rcases hnb with hnb | hnb
          · have hidx := (List.Nodup.getElem_inj_iff hP.2.1).mp (h2.trans hnb)
            rw [hidx, Nat.mod_mod_of_dvd _ h2dvd]
            omega
          · have hidx := (List.Nodup.getElem_inj_iff hP.2.1).mp (h2.trans hnb)
            rw [hidx, Nat.mod_mod_of_dvd _ h2dvd]
            omega
        · have hu_lt := List.idxOf_lt_length_of_mem huM
          have hnb := hcycle_nb (M.idxOf u) hu_lt w hw (by rwa [List.getElem_idxOf hu_lt])
          rcases hnb with rfl | rfl <;> exact (hwM (List.getElem_mem _)).elim
        · have hw_lt := List.idxOf_lt_length_of_mem hwM
          have hnb := hcycle_nb (M.idxOf w) hw_lt u hu (by rw [List.getElem_idxOf hw_lt]; exact hadj.symm)
          rcases hnb with rfl | rfl <;> exact (huM (List.getElem_mem _)).elim
        · simp only [c', huM, hwM, ↓reduceIte]
          exact hprop u (Finset.mem_sdiff.mpr ⟨hu, by simp [huM]⟩)
            w (Finset.mem_sdiff.mpr ⟨hw, by simp [hwM]⟩) hadj
      · intro i j
        have hcnt : ∀ q : Fin 2,
            (S.filter (fun v => c' v = q)).card =
            (T.filter (fun v => c v = q)).card + M.length / 2 := by
          intro q
          rw [card_filter_union_color S M hP.2.2.1 c c' q (by
            intro v hv
            have hvn : v ∉ M := by
              have := (Finset.mem_sdiff.mp hv).2
              simpa using this
            simp [c', hvn])]
          have hMfil : M.toFinset.filter (fun v => c' v = q) =
              M.toFinset.filter (fun v =>
                (⟨((0 : Fin 2).val + M.idxOf v) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = q) := by
            ext v
            simp only [Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨hv, hq⟩; exact ⟨hv, by simpa [c', hv] using hq⟩
            · rintro ⟨hv, hq⟩; exact ⟨hv, by simpa [c', hv] using hq⟩
          rw [hMfil, card_alt_color_list M hP.2.1 0 q]
          dsimp only [T]
          split_ifs <;> omega
        have hij := heq i j
        rw [hcnt i, hcnt j]
        omega

private lemma no_odd_cycle_of_components {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ 2)
    (hcycle : ∀ C : G.ConnectedComponent, ∀ k : ℕ, 3 ≤ k → Odd k →
      IsEmpty (G.induce C.supp ≃g SimpleGraph.cycleGraph k))
    (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k)
    (f : Fin k → V) (hf : Function.Injective f)
    (hadj : ∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) :
    False := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have hdeg_all : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ 2 := by
    intro v
    have hle := (G.degree_le_maxDegree v).trans hdeg
    have heq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [heq, G.card_neighborFinset_eq_degree]
    exact hle
  have hf_next : ∀ i : Fin (n + 3), G.Adj (f i) (f (i + 1)) := by
    intro i
    have hval : (i + 1 : Fin (n + 3)).val = (i.val + 1) % (n + 3) := by
      simp [Fin.val_add]
    have hfin : (i + 1 : Fin (n + 3)) = ⟨(i.val + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext hval
    rw [hfin]
    exact hadj i
  have hf_prev : ∀ i : Fin (n + 3), G.Adj (f i) (f (i - 1)) := by
    intro i
    have h := hf_next (i - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  have hne_prev_next : ∀ i : Fin (n + 3), f (i - 1) ≠ f (i + 1) := by
    intro i h
    have hi := hf h
    have h2 : (2 : Fin (n + 3)) = 0 := by
      have := congrArg (fun x => x - (i - 1)) hi
      have hcalc : (i + 1) - (i - 1) = (2 : Fin (n + 3)) := by
        rw [sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_left]
        apply Fin.ext
        change (1 % (n + 3) + 1 % (n + 3)) % (n + 3) = 2 % (n + 3)
        simp [Nat.mod_eq_of_lt (show 1 < n + 3 by omega), Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
      rw [sub_self, hcalc] at this
      exact this.symm
    have hval : (2 : Fin (n + 3)).val = 2 := by
      change 2 % (n + 3) = 2
      exact Nat.mod_eq_of_lt (by omega)
    rw [h2] at hval
    change 0 = 2 at hval
    omega
  have hnb : ∀ (i : Fin (n + 3)) (z : V), G.Adj (f i) z → z = f (i - 1) ∨ z = f (i + 1) := by
    intro i z h
    exact neighbor_eq_pair (hdeg_all (f i)) (Finset.mem_univ _) (Finset.mem_univ _)
      (hne_prev_next i) (hf_prev i) (hf_next i) (Finset.mem_univ _) h
  let hhom : SimpleGraph.cycleGraph (n + 3) →g G :=
    { toFun := f
      map_rel' := by
        intro i j hij
        rw [SimpleGraph.cycleGraph_adj] at hij
        rcases hij with h | h
        · have : i = j + 1 := eq_add_of_sub_eq' h
          rw [this]
          exact (hf_next j).symm
        · have : j = i + 1 := eq_add_of_sub_eq' h
          rw [this]
          exact hf_next i }
  have hreach_range : ∀ i j : Fin (n + 3), G.Reachable (f i) (f j) := by
    intro i j
    change G.Reachable (hhom i) (hhom j)
    exact (SimpleGraph.cycleGraph_preconnected i j).map hhom
  have hclosed : ∀ {x y : V}, x ∈ Set.range f → G.Reachable x y → y ∈ Set.range f := by
    intro x y hx hxy
    rcases hxy with ⟨p⟩
    induction p with
    | nil => exact hx
    | cons h _ ih =>
      rcases hx with ⟨i, rfl⟩
      rcases hnb i _ h with rfl | rfl
      · exact ih ⟨i - 1, rfl⟩
      · exact ih ⟨i + 1, rfl⟩
  let C : G.ConnectedComponent := G.connectedComponentMk (f 0)
  have hmemC : ∀ i : Fin (n + 3), f i ∈ C.supp := by
    intro i
    change G.connectedComponentMk (f i) = G.connectedComponentMk (f 0)
    exact SimpleGraph.ConnectedComponent.eq.mpr (hreach_range i 0)
  let g : Fin (n + 3) → C.supp := fun i => ⟨f i, hmemC i⟩
  have hginj : Function.Injective g := fun i j h => hf (congrArg Subtype.val h)
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    have hr : G.Reachable (f 0) y :=
      (SimpleGraph.ConnectedComponent.eq.mp hy).symm
    obtain ⟨i, hi⟩ := hclosed ⟨0, rfl⟩ hr
    exact ⟨i, Subtype.ext hi⟩
  let e : SimpleGraph.cycleGraph (n + 3) ≃g G.induce C.supp :=
    { toEquiv := Equiv.ofBijective g ⟨hginj, hgsurj⟩
      map_rel_iff' := by
        intro i j
        change G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph (n + 3)).Adj i j
        rw [SimpleGraph.cycleGraph_adj]
        constructor
        · intro h
          rcases hnb i (f j) h with h' | h'
          · left
            have : j = i - 1 := hf h'
            subst this
            simp
          · right
            have : j = i + 1 := hf h'
            subst this
            simp
        · intro h
          rcases h with h | h
          · have : i = j + 1 := eq_add_of_sub_eq' h
            rw [this]
            exact (hf_next j).symm
          · have : j = i + 1 := eq_add_of_sub_eq' h
            rw [this]
            exact hf_next i }
  exact (hcycle C (n + 3) (by omega) hodd).false e.symm

end Helpers

theorem OMA.solution : OMA.R_prescribed_class_sizes_connected_max_degree_delta_R1.H2 := by
  intro V _ _ G _ hdeg hcycle
  classical
  have hdeg_univ : ∀ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card ≤ 2 := by
    intro v _
    have hle := (G.degree_le_maxDegree v).trans hdeg
    have heq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [heq, G.card_neighborFinset_eq_degree]
    exact hle
  have hnoodd : ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ f : Fin k → V, Function.Injective f →
      (∀ i : Fin k, f i ∈ (Finset.univ : Finset V)) →
      (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) → False :=
    fun k hk hodd f hf _ hadj =>
      no_odd_cycle_of_components hdeg hcycle k hk hodd f hf hadj
  obtain ⟨c, hprop, heq⟩ := eq2_color_subset (Finset.univ : Finset V).card Finset.univ rfl hdeg_univ hnoodd
  exact ⟨c, fun u v h => hprop u (Finset.mem_univ u) v (Finset.mem_univ v) h, heq⟩
