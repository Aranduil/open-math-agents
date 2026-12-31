import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy
-- Credit: @sashaMSU
-- Cover a minimal oversized subset by a separated family of tubes.
-- Label each centre by one point it sees. Other labels cost only two
-- caps each by Parseval in a frame adapted to the two normals.

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

private lemma twoCaps {x y : Space3} {θ r : ℝ} (ht : 0 < θ) (hr : 0 < r)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : θ < ‖x-y‖) (hp : θ < ‖x+y‖) :
    ∃ w : Space3, ∀ v : Space3, ‖v‖ = 1 → |inner ℝ v x| ≤ r →
      |inner ℝ v y| ≤ 2*r → ‖v-w‖ ≤ 20*r/θ ∨ ‖v-(-w)‖ ≤ 20*r/θ := by
  let u := fun z : Space3 => ‖z‖⁻¹ • z
  have un (z : Space3) (hz : 0 < ‖z‖) : ‖u z‖ = 1 := by
    change ‖‖z‖⁻¹ • z‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  have ort : inner ℝ (u (x+y)) (u (x-y)) = 0 := by
    have e : inner ℝ (x+y) (x-y) = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm x y,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy]
      ring
    unfold u
    rw [real_inner_smul_left, real_inner_smul_right, e, mul_zero, mul_zero]
  let f (i : Fin 3) := if i=0 then u (x+y) else u (x-y)
  let s : Set (Fin 3) := {0,1}
  have ortho : Orthonormal ℝ (s.domRestrict f) := by
    constructor
    · intro i
      change ‖f i.val‖ = 1
      unfold f
      split
      · exact un _ (ht.trans hp)
      · exact un _ (ht.trans hm)
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ ne
      change inner ℝ (f i) (f j) = 0
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (ne rfl).elim
      · exact ort
      · exact (real_inner_comm _ _).trans ort
      · exact (ne rfl).elim
  obtain ⟨B,hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space3]) ortho
  refine ⟨B 2, fun v hv h₁ h₂ => ?_⟩
  have proj (w : Space3) (hw : θ < ‖w‖) (h : |inner ℝ v w| ≤ 3*r) :
      (inner ℝ v (u w))^2 ≤ (3*r/θ)^2 := by
    have hpos := ht.trans hw
    unfold u
    rw [← sq_abs, real_inner_smul_right, abs_mul,
      abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul]
    exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (by positivity) h ht hw.le) 2
  have h₃ := proj (x+y) hp (by rw [inner_add_right]; exact (abs_add_le _ _).trans (by linarith))
  have h₄ := proj (x-y) hm (by rw [inner_sub_right]; exact (abs_sub _ _).trans (by linarith))
  have e := B.sum_sq_inner_left v
  rw [Fin.sum_univ_three, hv, hB 0 (by simp [s]), hB 1 (by simp [s])] at e
  simp [f] at e
  have hw := B.orthonormal.1 2
  have hab := abs_real_inner_le_norm v (B 2)
  rw [hv,hw,one_mul] at hab
  have hab' := abs_le.mp hab
  have hq : 0 ≤ 20*r/θ := by positivity
  have large : 4*(3*r/θ)^2 ≤ (20*r/θ)^2 := by
    rw [div_pow, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r]) (by positivity)
  rcases le_total 0 (inner ℝ v (B 2)) with l | l
  · left
    apply le_of_sq_le_sq _ hq
    rw [norm_sub_sq_real, hv, hw]
    nlinarith [mul_nonneg l (sub_nonneg.mpr hab'.2)]
  · right
    apply le_of_sq_le_sq _ hq
    rw [sub_neg_eq_add, norm_add_sq_real, hv, hw]
    nlinarith [mul_nonneg (neg_nonneg.mpr l) (sub_nonneg.mpr hab'.1)]

open Finset in
private lemma net {U : Type} [NormedAddCommGroup U] (F : Finset U)
    (r : ℝ) (hr : 0 < r) :
    ∃ W ⊆ F, (∀ v ∈ W, ∀ w ∈ W, v ≠ w → r < ‖v-w‖) ∧
      ∀ v ∈ F, ∃ w ∈ W, ‖v-w‖ ≤ r := by
  classical
  let L := F.powerset.filter fun W => ∀ v ∈ W, ∀ w ∈ W, v ≠ w → r < ‖v-w‖
  obtain ⟨W,hw,m⟩ := L.exists_max_image Finset.card ⟨∅,by simp [L]⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp hw
  have sub := mem_powerset.mp hs
  refine ⟨W,sub,hp,fun v hv => ?_⟩
  by_contra! h
  have vn : v ∉ W := fun he => (h v he).not_ge (by simpa using hr.le)
  have he : insert v W ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv sub),?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | xw <;> rcases mem_insert.mp hy with rfl | yw
    · exact (ne rfl).elim
    · exact h _ yw
    · rw [norm_sub_rev]; exact h _ xw
    · exact hp _ xw _ yw ne
  have hbad := m _ he
  rw [card_insert_of_notMem vn] at hbad
  omega

open Finset in
private lemma union_bound {ι U : Type} [DecidableEq U] (F : Finset ι) (G : ι → Finset U)
    (b : ℝ) (h : ∀ i ∈ F, ((G i).card : ℝ) ≤ b) :
    ((F.biUnion G).card : ℝ) ≤ F.card * b := by
  have h' := F.sum_le_card_nsmul (fun i => ((G i).card : ℝ)) b h
  rw [nsmul_eq_mul] at h'
  apply le_trans _ h'
  exact_mod_cast card_biUnion_le

private lemma error_bound {a N μ b : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ N)
    (hm : 0 < μ) (hb : 0 ≤ b) (hs : 160*a^2*N^2*b ≤ μ^3)
    {k : ℕ} (hk : (k : ℝ)*μ ≤ 4*a*N) : (k : ℝ)*(2*b) ≤ μ/2 := by
  by_cases h : k = 0
  · simp [h]; positivity
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h2 : μ ≤ 4*a*N := by nlinarith
  have t := mul_le_mul hk h2 hm.le (by positivity)
  have u := mul_le_mul_of_nonneg_right t hb
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  linarith only [u,hs,show 0 ≤ μ^3 by positivity]

open Finset in
set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  intro E X V Y n r θ a b N μ hr ht hm hdir hn hplane hmult ha hb hN hs z S hS hsep
  have a0 : 0 ≤ a := le_trans (by positivity) (ha 0 0)
  have b0 : 0 ≤ b := le_trans (by positivity) (hb 0 0)
  have N0 : 0 ≤ N := by
    simpa using hN z ∅ (empty_subset _) (by simp) (by simp)
  by_contra! contra
  let k := ⌊4*a*N/μ⌋₊
  have pos : 0 ≤ 4*a*N/μ := by positivity
  have lt : k < S.card := (Nat.floor_lt pos).mpr ((div_lt_iff₀ hm).mpr contra)
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show k+1 ≤ S.card from lt)
  have loss : (k : ℝ)*(2*b) ≤ μ/2 :=
    error_bound a0 N0 hm b0 hs ((le_div_iff₀ hm).mp (Nat.floor_le pos))
  let F := V.filter fun w => ∃ x ∈ T, x ∈ Y w
  obtain ⟨W,hw,sep,cover⟩ := net F r hr
  have Wsub : W ⊆ V := hw.trans (filter_subset _ _)
  have hit : ∀ w ∈ W, ∃ x ∈ T, x ∈ Y w := fun w h => (mem_filter.mp (hw h)).2
  choose! label hl hy using hit
  have wn : (W.card : ℝ) ≤ N := hN z W Wsub sep
    (fun w h => ⟨label w, hy w h, (hS _ (sub (hl w h))).1⟩)
  let cap (x w : E) (d : ℝ) := V.filter fun v => x ∈ Y v ∧ ‖v.2-w‖ ≤ d
  have capcard (x w : E) (d : ℝ) : (cap x w d).card =
      {v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2-w‖ ≤ d}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [cap]
  let group (x : E) := W.filter fun w => label w = x
  have each (x : E) (hx : x ∈ T) : μ/2 ≤ (group x).card * a := by
    let tubes := V.filter fun v => x ∈ Y v
    have low : μ ≤ (tubes.card : ℝ) := by
      obtain ⟨v,hv,hxv⟩ := (hS x (sub hx)).2
      have hh := hmult v hv x hxv
      have eq : {w | w ∈ V ∧ x ∈ Y w} = (tubes : Set X) := by ext; simp [tubes]
      rwa [eq, Set.ncard_coe_finset] at hh
    let bad (y : E) := tubes.filter fun v => |inner ℝ v.2 (n y)| ≤ 2*r
    have cost (y : E) (hy' : y ∈ T.erase x) : ((bad y).card : ℝ) ≤ 2*b := by
      obtain ⟨ne,hyT⟩ := mem_erase.mp hy'
      obtain ⟨h₁,h₂⟩ := hsep x (sub hx) y (sub hyT) ne.symm
      obtain ⟨w,hh⟩ := twoCaps ht hr (hn x) (hn y) h₁ h₂
      let d := 20*r/θ
      have incl : bad y ⊆ cap x w d ∪ cap x (-w) d := by
        intro v hv
        obtain ⟨hv',hvy⟩ := mem_filter.mp hv
        obtain ⟨vv,vx⟩ := mem_filter.mp hv'
        rcases hh v.2 (hdir _ vv) (hplane _ vv _ vx) hvy with l | l
        · exact mem_union_left _ (mem_filter.mpr ⟨vv,vx,l⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨vv,vx,l⟩)
      have bound := (card_le_card incl).trans (card_union_le _ _)
      rw [capcard, capcard] at bound
      apply le_trans (Nat.cast_le.mpr bound)
      rw [Nat.cast_add,two_mul]
      exact add_le_add (hb x w) (hb x (-w))
    let small (w : X) := cap x w.2 r
    have incl : tubes ⊆ (group x).biUnion small ∪ (T.erase x).biUnion bad := by
      intro v hv
      obtain ⟨vv,vx⟩ := mem_filter.mp hv
      obtain ⟨w,ww,close⟩ := cover v (mem_filter.mpr ⟨vv,x,hx,vx⟩)
      have dist : ‖v.2 - w.2‖ ≤ r := (norm_snd_le (v-w)).trans close
      by_cases eq : label w = x
      · exact mem_union_left _ (mem_biUnion.mpr
          ⟨w,mem_filter.mpr ⟨ww,eq⟩,mem_filter.mpr ⟨vv,vx,dist⟩⟩)
      · refine mem_union_right _ (mem_biUnion.mpr
          ⟨label w,mem_erase.mpr ⟨eq,hl w ww⟩,mem_filter.mpr ⟨hv,?_⟩⟩)
        have h := abs_real_inner_le_norm (v.2-w.2) (n (label w))
        rw [hn, mul_one, inner_sub_left] at h
        have h' := hplane _ (Wsub ww) _ (hy w ww)
        rw [abs_le] at h h' ⊢
        constructor <;> linarith
    have bound := (card_le_card incl).trans (card_union_le _ _)
    have hbad := union_bound _ _ _ cost
    rw [card_erase_of_mem hx,sz,Nat.add_sub_cancel] at hbad
    have hsmall := union_bound (group x) small a (fun w _ => by
      unfold small
      rw [capcard]
      exact ha _ _)
    have L := low.trans (Nat.cast_le.mpr bound)
    rw [Nat.cast_add] at L
    linarith only [L,hbad,hsmall,loss]
  have h := sum_le_sum each
  rw [sum_const, nsmul_eq_mul, ← sum_mul] at h
  have total : (∑ x ∈ T, ((group x).card : ℝ)) ≤ W.card := by
    exact_mod_cast (show ∑ x ∈ T, (group x).card ≤ W.card by
      unfold group
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _)
  have q := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one (4*a*N/μ))
  rw [sz,Nat.cast_add,Nat.cast_one] at h
  change 4*a*N < ((k : ℝ)+1)*μ at q
  linarith only [q,h,mul_le_mul_of_nonneg_right (total.trans wn) a0,mul_nonneg a0 N0]
