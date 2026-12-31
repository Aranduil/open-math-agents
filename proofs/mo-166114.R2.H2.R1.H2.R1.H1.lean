import OMAReductions.R_mo_166114_R2_H2_R1_H2_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/166114
-- A missing diameter edge permits a perturbation with two velocities.
open OMA.S_mo_166114 OMA.R_mo_166114_R2_H2_R1 Set Metric NormedSpace Filter Topology
open scoped RealInnerProductSpace

private lemma normal (S : Set E) (fin : S.Finite) (n : S.ncard < 4) :
    ∃ v : E, v ≠ 0 ∧ ∀ x ∈ S, ⟪x,v⟫ = 0 := by
  let := fin.fintype
  have hp : Submodule.span ℝ S ≠ ⊤ := by
    intro ht
    have h := finrank_span_le_card (R := ℝ) S
    rw [ht,finrank_top,finrank_euclideanSpace_fin,Set.toFinset_card] at h
    rw [Set.ncard_eq_toFinset_card S fin,fin.card_toFinset] at n
    omega
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hp)
  exact ⟨v,hn,fun x hx ↦ (Submodule.mem_orthogonal _ _).mp hv x (Submodule.subset_span hx)⟩

private lemma dualDir (S : Set E) (fin : S.Finite) (n : S.ncard ≤ 5)
    (full : ∀ v : E, v ≠ 0 → ∃ x ∈ S, ⟪x,v⟫ < 0)
    (a b : E) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    ∃ v : E, ⟪a,v⟫ = 1 ∧ ⟪b,v⟫ < 0 ∧ ∀ x ∈ S, x ≠ a → x ≠ b → ⟪x,v⟫ = 0 := by
  have h : b ∈ S \ {a} := ⟨hb,Ne.symm hne⟩
  obtain ⟨v,hv,orth⟩ := normal ((S \ {a}) \ {b}) ((fin.sdiff).sdiff)
    (by rw [ncard_sdiff_singleton_of_mem h,ncard_sdiff_singleton_of_mem ha]; omega)
  obtain ⟨x,hx,nx⟩ := full v hv
  obtain ⟨y,hy,ny⟩ := full (-v) (neg_ne_zero.mpr hv)
  rw [inner_neg_right,neg_lt_zero] at ny
  have cases' (z : E) (hz : z ∈ S) (nz : ⟪z,v⟫ ≠ 0) : z = a ∨ z = b := by
    by_contra! hh
    exact nz (orth z ⟨⟨hz,hh.1⟩,hh.2⟩)
  have opp : ⟪a,v⟫ * ⟪b,v⟫ < 0 := by
    rcases cases' x hx nx.ne with rfl | rfl <;> rcases cases' y hy ny.ne' with he | he <;>
      rw [he] at ny <;> first | exact mul_neg_of_neg_of_pos nx ny | exact mul_neg_of_pos_of_neg ny nx | linarith
  refine ⟨⟪a,v⟫⁻¹ • v, ?_, ?_, ?_⟩
  · rw [real_inner_smul_right, inv_mul_cancel₀ (left_ne_zero_of_mul opp.ne)]
  · rw [real_inner_smul_right,inv_mul_eq_div]
    rcases mul_neg_iff.mp opp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact div_neg_of_neg_of_pos h2 h1
    · exact div_neg_of_pos_of_neg h2 h1
  · intro z hz hza hzb
    rw [real_inner_smul_right,orth z ⟨⟨hz,hza⟩,hzb⟩,mul_zero]

private lemma shortPair (S : Set E) (fin : S.Finite) (n : S.ncard = 5)
    (unit : ∀ x ∈ S, ‖x‖ = 1) (D : ℝ) (hd' : 0 ≤ D) (hd : 5/2 < D^2) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dist a b < D := by
  classical
  by_contra! h
  let T := fin.toFinset
  have card : T.card = 5 := (Set.ncard_eq_toFinset_card S fin).symm.trans n
  have neg (x : E) (hx : x ∈ T) : ⟪x,∑ y ∈ T, y⟫ < 0 := by
    rw [inner_sum,← Finset.add_sum_erase T _ hx,real_inner_self_eq_norm_sq,
      unit x (fin.mem_toFinset.mp hx)]
    have hc : (T.erase x).card = 4 := by rw [Finset.card_erase_of_mem hx,card]
    have hs : ∑ y ∈ T.erase x, ⟪x,y⟫ < ∑ _y ∈ T.erase x, (-1/4:ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
      intro y hy
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
      have hh := h x (fin.mem_toFinset.mp hx) y (fin.mem_toFinset.mp hm) (Ne.symm hne)
      have hs := hd.trans_le (pow_le_pow_left₀ hd' hh 2)
      rw [dist_eq_norm,norm_sub_sq_real,unit x (fin.mem_toFinset.mp hx),
        unit y (fin.mem_toFinset.mp hm)] at hs
      linarith
    rw [Finset.sum_const,hc,nsmul_eq_mul] at hs
    norm_num at hs
    linarith
  have hl := Finset.sum_neg (fun x hx ↦ neg x hx) (Finset.card_pos.mp (by omega))
  rw [← sum_inner,real_inner_self_eq_norm_sq] at hl
  exact (sq_nonneg _).not_gt hl

private lemma velocities (S : Set E) (fin : S.Finite) (n : S.ncard ≤ 5)
    (full : ∀ v : E, v ≠ 0 → ∃ x ∈ S, ⟪x,v⟫ < 0)
    (a b : E) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    ∃ p q : E, p ≠ 0 ∧ q ≠ 0 ∧ 0 ≤ ⟪a,q⟫ ∧
      (∀ x ∈ S, x ≠ a → 0 ≤ ⟪x,p⟫) ∧
      ∀ x ∈ S, x ≠ a → x ≠ b → ⟪a-x,q-p⟫ = -1 := by
  classical
  let T := S \ {b}
  let ft : T.Finite := fin.sdiff
  have at' : a ∈ T := ⟨ha,hne⟩
  have basis (i : T) : ∃ v : E, ∀ x : T, ⟪x.val,v⟫ = if x = i then 1 else 0 := by
    obtain ⟨v,hv,_,ort⟩ := dualDir S fin n full i b i.property.1 hb i.property.2
    refine ⟨v,fun x ↦ ?_⟩
    split
    · subst x
      exact hv
    · rename_i h
      exact ort _ x.property.1 (fun e ↦ h (Subtype.ext e)) x.property.2
  choose v hv using basis
  let := ft.fintype
  let q := ∑ i : T, (if i.val = a then (1:ℝ) else 3) • v i
  have hq (x : E) (hx : x ∈ T) : ⟪x,q⟫ = if x = a then 1 else 3 := by
    unfold q
    rw [inner_sum]
    rw [Finset.sum_eq_single_of_mem (⟨x,hx⟩ : T) (Finset.mem_univ _)]
    · have h : ⟪x,v ⟨x,hx⟩⟫ = 1 := (hv ⟨x,hx⟩ ⟨x,hx⟩).trans (if_pos rfl)
      rw [real_inner_smul_right,h,mul_one]
    · intro i _ hi
      have h : ⟪x,v i⟫ = 0 := (hv i ⟨x,hx⟩).trans (if_neg (Ne.symm hi))
      rw [real_inner_smul_right,h,mul_zero]
  obtain ⟨u,hu,neg,orth⟩ := dualDir S fin n full a b ha hb hne
  have qa : ⟪a,q⟫ = 1 := by simpa using hq a at'
  refine ⟨-u,q,neg_ne_zero.mpr ?_,?_,by rw [qa]; norm_num,?_,?_⟩
  · intro h
    simp [h] at hu
  · intro h
    simp [h] at qa
  · intro x hx hxa
    rw [inner_neg_right]
    by_cases h : x = b
    · subst x
      linarith
    · rw [orth x hx hxa h,neg_zero]
  · intro x hx hxa hxb
    rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_neg_right,inner_neg_right,
      qa,hu,orth x hx hxa hxb,hq x ⟨hx,hxb⟩,if_neg hxa]
    norm_num

private lemma closer (a b p q : E) (D : ℝ) (hab : dist a b ≤ D)
    (h : dist a b < D ∨ ⟪a-b,q-p⟫ = -1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist (a + t • q) (b + t • p) ≤ D := by
  rcases h with lt | he
  · have hc : Continuous (fun t : ℝ ↦ dist (a + t • q) (b + t • p)) := by fun_prop
    exact ((hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (ge_mem_nhds (by simpa using lt)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖q-p‖^2 < 2 := by
    have hc : Continuous (fun t : ℝ ↦ t * ‖q-p‖^2) := by fun_prop
    exact (hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by simp))
  filter_upwards [ht,self_mem_nhdsWithin] with t ht ht0
  change 0 < t at ht0
  apply le_trans _ hab
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm,← smul_sub]
  have hs := norm_add_sq_real (a-b) (t • (q-p))
  rw [real_inner_smul_right,he,norm_smul,Real.norm_eq_abs,abs_of_pos ht0] at hs
  nlinarith [mul_lt_mul_of_pos_left ht ht0,norm_nonneg (a-b)]

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_166114_R2_H2_R1_H2_R1.H1 := by
  classical
  rintro K fin n full ⟨δ,hδ,test⟩
  let S := (K.1 : Set E)
  let D := diameter K
  have unit (x : E) (hx : x ∈ S) : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (K.2.1 hx)
  have card : S.ncard = 5 := by
    refine le_antisymm n ?_
    by_contra! h
    obtain ⟨a,ha⟩ := K.1.nonempty
    obtain ⟨v,hv,orth⟩ := normal (S \ {a}) fin.sdiff
      (by rw [ncard_sdiff_singleton_of_mem (show a ∈ S from ha)]; omega)
    obtain ⟨x,hx,nx⟩ := full v hv
    obtain ⟨y,hy,ny⟩ := full (-v) (neg_ne_zero.mpr hv)
    rw [inner_neg_right,neg_lt_zero] at ny
    have xa : x = a := by
      by_contra hn
      exact nx.ne (orth x ⟨hx,hn⟩)
    have ya : y = a := by
      by_contra hn
      exact ny.ne' (orth y ⟨hy,hn⟩)
    rw [xa] at nx
    rw [ya] at ny
    exact lt_asymm nx ny
  by_contra! hd
  have dn : 0 ≤ D := diam_nonneg
  have dp : 0 < D := by change 5/2 < D^2 at hd; nlinarith
  obtain ⟨a,ha,b,hb,ab,short⟩ := shortPair S fin card unit D dn hd
  obtain ⟨p,q,hp,hq,qa,px,diff⟩ := velocities S fin n full a b ha hb ab
  have pairs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S, x ≠ a → dist (a+t • q) (x+t • p) ≤ D := by
    apply (eventually_all_finite fin).mpr
    intro x hx
    by_cases h : x = a
    · exact Eventually.of_forall (fun _ hn ↦ (hn h).elim)
    have hx' : dist a x ≤ D := dist_le_diam_of_mem K.1.isCompact.isBounded ha hx
    have he : dist a x < D ∨ ⟪a-x,q-p⟫ = -1 := by
      by_cases he : x = b
      · exact Or.inl (he.symm ▸ short)
      · exact Or.inr (diff x hx h he)
    exact (closer a x p q D hx' he).mono (fun _ ht _ ↦ ht)
  have tiny (u : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * ‖t • u‖ ≤ δ := by
    have hc : Continuous (fun t : ℝ ↦ 2 * ‖t • u‖) := by fun_prop
    exact (hc.continuousWithinAt (x := 0)).eventually (ge_mem_nhds (by simpa using hδ))
  obtain ⟨t,ht,htp,htq,ht0⟩ := (pairs.and ((tiny p).and ((tiny q).and self_mem_nhdsWithin))).exists
  change 0 < t at ht0
  let w (x : E) := if x = a then t • q else t • p
  have move (x : E) (hx : x ∈ S) :
      1 < ‖x + w x‖ ∧ dist x (normalize (x + w x)) ≤ δ := by
    have nz : w x ≠ 0 := by
      unfold w
      split
      · exact smul_ne_zero ht0.ne' hq
      · exact smul_ne_zero ht0.ne' hp
    have nn : 0 ≤ ⟪x,w x⟫ := by
      unfold w
      split
      · subst x
        rw [real_inner_smul_right]
        exact mul_nonneg ht0.le qa
      · rename_i h
        rw [real_inner_smul_right]
        exact mul_nonneg ht0.le (px x hx h)
    obtain ⟨h1,h2⟩ := pole_move x (w x) (unit x hx) nz nn
    exact ⟨h1,h2.trans (by unfold w; split <;> assumption)⟩
  have bound (x y : E) (hx : x ∈ S) (hy : y ∈ S) :
      dist (x + w x) (y + w y) ≤ D := by
    have hh : dist x y ≤ D := dist_le_diam_of_mem K.1.isCompact.isBounded hx hy
    unfold w
    split <;> split
    · rwa [dist_add_right]
    · subst x
      exact ht y hy (by assumption)
    · subst y
      rw [dist_comm]
      exact ht x hx (by assumption)
    · rwa [dist_add_right]
  let y (x : S) := normalize (x.val + w x.val)
  have hy : D ≤ diam (range y) := by
    apply test y
    intro x
    obtain ⟨h1,h2⟩ := move x x.property
    exact ⟨mem_sphere_zero_iff_norm.mpr
      (norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by linarith))),h2⟩
  let : Finite S := fin
  let : Nonempty S := K.1.nonempty.to_subtype
  obtain ⟨⟨i,j⟩, _, hm⟩ := Set.exists_max_image (Set.univ : Set (S × S))
    (fun z ↦ dist (y z.1) (y z.2)) Set.finite_univ Set.univ_nonempty
  have hl : D ≤ dist (y i) (y j) := by
    apply hy.trans
    apply diam_le_of_forall_dist_le dist_nonneg
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact hm (u,v) (Set.mem_univ _)
  have he := radial _ _ (move i i.property).1 (move j j.property).1 (dist_pos.mp (dp.trans_le hl))
  exact (bound i j i.property j.property).not_gt (hl.trans_lt he)
