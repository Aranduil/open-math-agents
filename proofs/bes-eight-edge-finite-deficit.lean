import OMAStatements.S_bes_eight_edge_finite_deficit

-- 组合论思路参考 Wu–Peng, The (10,8)-problem of Brown, Erdős and Sós, §2、§4
-- https://hexagonmath.org/pdf/2612.07701v1
-- 以及 A proposed negative answer to the eight-edge deficit question
-- https://github.com/eugenewang5425/open-math-agents/blob/53c108ee34991bf3473149817436c1b9e6076d3f/eight-edge-five-thirds.md
-- 这里用整数权重和固定方向的路径计数，只需在 n = t^6 上排除猜想的上界。
open Finset OMA.S_bes_eight_edge_finite_deficit
namespace Eight

private theorem smallFibers {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (k : ℕ) (hf : ∀ i ∈ s, f i ∈ t)
    (hk : ∀ i ∈ s, (s.filter fun j => f j = f i).card ≤ k) :
    s.card ≤ t.card * k := by
  by_contra! h
  obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf h
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hb)
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  specialize hk i hi
  rw [he] at hk
  exact hb.not_ge hk

-- 将每个三边组的端点固定为一个顺序。只有同向重复的缺对参与计数。
theorem pathBound {α : Type} [DecidableEq α] {n k : ℕ}
    (hk : 0 < k) (hn : n ≤ k^3)
    (s : Finset α) (u : Finset (Fin n × Fin n)) (x y z : α → Fin n)
    (xy : ∀ i ∈ s, (x i, y i) ∈ u)
    (xz : ∀ i ∈ s, (x i, z i) ∈ u)
    (yz : ∀ i ∈ s, ∀ j ∈ s, y i = y j → z i = z j → i = j)
    (paths : ∀ a b : Fin n,
      (∑ i ∈ s.filter (fun i => (x i, z i) = (a,b)),
        ((s.filter fun j => (x j, y j) = (x i, y i)).erase i).card)
        ≤ (u.filter fun p => p.2 = b).card) :
    s.card ≤ 3 * u.card * k := by
  classical
  let r := fun i => (s.filter fun j => (x j, y j) = (x i, y i)).card
  let d := fun b => (u.filter fun p => p.2 = b).card
  let t := s.filter fun i => k < r i
  let w := t.filter fun i => d (z i) < k^2
  have ts : t ⊆ s := filter_subset _ _
  have wt : w ⊆ t := filter_subset _ _
  have ws : w ⊆ s := wt.trans ts
  have h₁ : (s \ t).card ≤ u.card * k := by
    apply smallFibers _ _ (fun i => (x i, y i)) _ (fun i hi => xy i (mem_sdiff.mp hi).1)
    intro i hi
    obtain ⟨hi, ht⟩ := mem_sdiff.mp hi
    have hr : r i ≤ k := le_of_not_gt fun h => ht (mem_filter.mpr ⟨hi,h⟩)
    exact le_trans (card_le_card (filter_subset_filter _ sdiff_subset)) hr
  have h₂ : w.card ≤ u.card * k := by
    apply smallFibers _ _ (fun i => (x i, z i)) _ (fun i hi => xz i (ws hi))
    intro i hi
    let f := fun j => (x j, z j) = (x i, z i)
    let g := fun j => ((s.filter fun l => (x l, y l) = (x j, y j)).erase j).card
    have h : (w.filter f).card * k ≤ d (z i) := calc
      _ = ∑ _j ∈ w.filter f, k := by simp
      _ ≤ ∑ j ∈ w.filter f, g j := by
        apply sum_le_sum
        intro j hj
        have hr := (mem_filter.mp (wt (mem_filter.mp hj).1)).2
        change k < r j at hr
        have hm : j ∈ s.filter fun l => (x l, y l) = (x j, y j) :=
          mem_filter.mpr ⟨ws (mem_filter.mp hj).1,rfl⟩
        dsimp [g]
        rw [card_erase_of_mem hm]
        unfold r at hr
        omega
      _ ≤ ∑ j ∈ s.filter f, g j :=
        sum_le_sum_of_subset (filter_subset_filter _ ws)
      _ ≤ _ := paths _ _
    exact le_of_lt (lt_of_mul_lt_mul_right (h.trans_lt
      (show d (z i) < k*k by simpa [pow_two] using (mem_filter.mp hi).2)) hk.le)
  have h₃ : (t \ w).card ≤ u.card * k := by
    let v := (univ : Finset (Fin n)).filter fun b => k^2 ≤ d b
    have hv : v.card * k^2 ≤ u.card := calc
      _ = ∑ _b ∈ v, k^2 := by simp
      _ ≤ ∑ b ∈ v, d b := sum_le_sum fun _ hb => (mem_filter.mp hb).2
      _ ≤ u.card := by
        unfold d
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le _ _
    refine le_trans (smallFibers (t \ w) v z n ?_ ?_) ?_
    · intro i hi
      obtain ⟨hi, hw⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun h => hw (mem_filter.mpr ⟨hi,h⟩)⟩
    · intro i _
      refine le_trans ?_ (show (univ : Finset (Fin n)).card ≤ n by simp)
      apply card_le_card_of_injOn y (fun _ _ => mem_univ _)
      intro a ha b hb he
      obtain ⟨ha, haz⟩ := mem_filter.mp ha
      obtain ⟨hb, hbz⟩ := mem_filter.mp hb
      exact yz a (ts (mem_sdiff.mp ha).1) b (ts (mem_sdiff.mp hb).1) he (haz.trans hbz.symm)
    · calc
        _ ≤ v.card * k^3 := Nat.mul_le_mul_left _ hn
        _ = v.card * k^2 * k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hv
  rw [card_sdiff_of_subset ts] at h₁
  rw [card_sdiff_of_subset wt] at h₃
  rw [mul_assoc]
  omega


-- 极值由有限边集取得。
private theorem attained (n : ℕ) :
    ∃ H : Finset (Finset (Fin n)), IsAdmissible H ∧ H.card = extremalCount n := by
  let A := {m : ℕ | ∃ H : Finset (Finset (Fin n)), IsAdmissible H ∧ H.card = m}
  have ne : A.Nonempty := by
    refine ⟨0, ∅, ⟨by simp, ?_⟩, rfl⟩
    intro S hs h8
    simp [subset_empty.mp hs] at h8
  have fin : A.Finite := by
    apply (Set.finite_Iic (Fintype.card (Finset (Fin n)))).subset
    rintro _ ⟨H, _, rfl⟩
    exact card_le_univ _
  exact ne.csSup_mem fin

-- 对所有 n ≤ k³ 的超图只需证明这个整数不等式。
theorem refute_of_bound {K : ℕ}
    (bound : ∀ n k : ℕ, 0 < k → n ≤ k^3 →
      ∀ H : Finset (Finset (Fin n)), IsAdmissible H →
      n.choose 2 + K*k*(8*H.card) ≤ K*k*(3*n.choose 2 + 16*n)) :
    ¬ (type_of% @OMA.S_bes_eight_edge_finite_deficit.main) := by
  rintro ⟨_, C, _, hC, h⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  obtain ⟨t, ht⟩ := exists_nat_gt (max (N:ℝ) (4*K*(8*C+16)+2))
  obtain ⟨hNt, hKt⟩ := max_lt_iff.mp ht
  have ht1 : 2 < (t:ℝ) := by
    have : 0 ≤ 4*(K:ℝ)*(8*C+16) := by positivity
    linarith
  have tp : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith)
  have nt : N ≤ t^6 := le_trans (by exact_mod_cast hNt.le : N ≤ t)
    (Nat.le_self_pow (by decide) _)
  obtain ⟨H, hH, hm⟩ := attained (t^6)
  have hb := bound (t^6) (t^2) (by positivity) (by rw [← pow_mul]) H hH
  rw [hm] at hb
  have hr : ((t^6 : ℕ).choose 2 : ℝ) + K*(t:ℝ)^2*(8*extremalCount (t^6)) ≤
      K*(t:ℝ)^2*(3*((t^6 : ℕ).choose 2 : ℝ) + 16*(t:ℝ)^6) := by exact_mod_cast hb
  have hd := (hN _ nt).2
  have hpow : ((↑(t^6 : ℕ) : ℝ) ^ (3/2 : ℝ)) = (t:ℝ)^9 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg t)]
    norm_num
  rw [hpow, deficit] at hd
  have h6 : 2 ≤ (t:ℝ)^6 := ht1.le.trans (le_self_pow₀ (by linarith) (by decide))
  have h69 : (t:ℝ)^6 ≤ (t:ℝ)^9 := pow_le_pow_right₀ (by linarith) (by decide)
  have aux : ((t^6 : ℕ).choose 2 : ℝ) ≤ K*(t:ℝ)^2*((8*C+16)*(t:ℝ)^9) := by
    linarith only [hr, mul_le_mul_of_nonneg_left hd (show 0 ≤ (K:ℝ)*t^2 by positivity),
      mul_le_mul_of_nonneg_left h69 (show 0 ≤ (K:ℝ)*t^2 by positivity)]
  rw [Nat.cast_choose_two, Nat.cast_pow] at aux
  have big : 4*(K:ℝ)*(8*C+16) < t := by linarith
  linarith only [aux, mul_lt_mul_of_pos_right big (show 0 < (t:ℝ)^11 by positivity),
    mul_le_mul_of_nonneg_right h6 (show 0 ≤ (t:ℝ)^6 by positivity)]


-- 两条路径有相同的起点和终点缺对时，其标签决定第二个组。
theorem countGroups {α : Type} [DecidableEq α] {n k : ℕ}
    (hk : 0 < k) (hn : n ≤ k^3)
    (s : Finset α) (u : Finset (Fin n × Fin n)) (x y z : α → Fin n)
    (labels : α → Finset (Fin n))
    (xy : ∀ i ∈ s, (x i, y i) ∈ u)
    (xz : ∀ i ∈ s, (x i, z i) ∈ u)
    (yz : ∀ i ∈ s, ∀ j ∈ s, y i = y j → z i = z j → i = j)
    (xl : ∀ i ∈ s, ∀ j ∈ s, x i = x j → ∀ l ∈ labels i, l ∈ labels j → i = j)
    (cross : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → (x j,y j) = (x i,y i) →
      ∃ l ∈ labels j, (l,z i) ∈ u) :
    s.card ≤ 3 * u.card * k := by
  classical
  apply pathBound hk hn s u x y z xy xz yz
  intro a b
  let t := s.filter (fun i => (x i, z i) = (a,b))
  let f := fun i => (s.filter fun j => (x j,y j) = (x i,y i)).erase i
  change ∑ i ∈ t, (f i).card ≤ _
  rw [← card_sigma]
  have pair (p : (Σ _i : α, α)) (hp : p ∈ t.sigma f) :
      p.1 ∈ s ∧ p.2 ∈ s ∧ x p.2 = a ∧ z p.1 = b ∧ y p.2 = y p.1 ∧
      ∃ l ∈ labels p.2, (l,b) ∈ u := by
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    obtain ⟨hj,hp'⟩ := mem_filter.mp hj
    have hz := (Prod.mk.inj he).2
    exact ⟨hi,hj,(Prod.mk.inj hp').1.trans (Prod.mk.inj he).1,hz,(Prod.mk.inj hp').2,
      hz ▸ cross _ hi _ hj hne hp'⟩
  have ex : ∀ p ∈ t.sigma f, ∃ l ∈ labels p.2, (l,b) ∈ u :=
    fun p hp => (pair p hp).2.2.2.2.2
  by_cases hu : s.Nonempty
  case neg =>
    have ht : t = ∅ := by simp [t, not_nonempty_iff_eq_empty.mp hu]
    simp [ht]
  have : Nonempty (Fin n) := ⟨x hu.choose⟩
  choose! L hL hU using ex
  refine card_le_card_of_injOn (fun p => (L p,b)) (fun p hp =>
    mem_filter.mpr ⟨hU p hp, rfl⟩) ?_
  intro p hp q hq he
  obtain ⟨hp1,hp2,hpx,hpz,hpy,_⟩ := pair p hp
  obtain ⟨hq1,hq2,hqx,hqz,hqy,_⟩ := pair q hq
  have ll : L p = L q := (Prod.mk.inj he).1
  have h₂ := xl _ hp2 _ hq2 (hpx.trans hqx.symm) _ (hL p hp) (ll.symm ▸ hL q hq)
  have h₁ := yz _ hp1 _ hq1 (hpy.symm.trans ((congrArg y h₂).trans hqy)) (hpz.trans hqz.symm)
  exact Sigma.ext h₁ (heq_of_eq h₂)


variable {V : Type} [DecidableEq V]
abbrev Fam (V : Type) := Finset (Finset V)
def vs (D : Fam V) : Finset V := D.biUnion id
def pp (X : Finset V) : Fam V := X.powersetCard 2
def sh (D : Fam V) : Fam V := D.biUnion pp

variable {G H L R D E Q : Fam V} {X Y Z p e f : Finset V}

omit [DecidableEq V] in
@[simp] lemma mem_pp : p ∈ pp X ↔ p ⊆ X ∧ p.card = 2 := mem_powersetCard
omit [DecidableEq V] in
@[simp] lemma pp_size (X : Finset V) : (pp X).card = X.card.choose 2 := card_powersetCard _ _
lemma pm (h : X ⊆ Y) : pp X ⊆ pp Y := fun _ hp =>
  mem_pp.mpr ⟨(mem_pp.mp hp).1.trans h,(mem_pp.mp hp).2⟩
lemma pinter (X Y : Finset V) : pp X ∩ pp Y = pp (X ∩ Y) := by
  ext p
  simp only [mem_inter, mem_pp, subset_inter_iff]
  tauto
lemma vm (h : D ⊆ H) : vs D ⊆ vs H := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨_,h he,hx⟩
lemma ve (h : e ∈ H) : e ⊆ vs H := fun _ hx => mem_biUnion.mpr ⟨_,h,hx⟩
@[simp] lemma vu (D E : Fam V) : vs (D ∪ E) = vs D ∪ vs E := by unfold vs; rw [union_biUnion]
@[simp] lemma vi (e : Finset V) (D : Fam V) : vs (insert e D) = e ∪ vs D := by simp [vs]
@[simp] lemma vone (e : Finset V) : vs {e} = e := by simp [vs]
@[simp] lemma su (D E : Fam V) : sh (D ∪ E) = sh D ∪ sh E := by unfold sh; rw [union_biUnion]
@[simp] lemma si (e : Finset V) (D : Fam V) : sh (insert e D) = pp e ∪ sh D := by simp [sh]
@[simp] lemma sone (e : Finset V) : sh {e} = pp e := by simp [sh]
lemma se (h : e ∈ H) : pp e ⊆ sh H := fun _ hx => mem_biUnion.mpr ⟨_,h,hx⟩
lemma sp (h : vs H ⊆ X) : sh H ⊆ pp X := by
  intro p hp
  obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
  exact pm ((ve he).trans h) hp
lemma overlap (a : p ∈ pp X) (b : p ∈ pp Y) : 2 ≤ (X ∩ Y).card := by
  have h := card_le_card (subset_inter (mem_pp.mp a).1 (mem_pp.mp b).1)
  rwa [(mem_pp.mp a).2] at h
lemma inter_eq (a : p ∈ pp X) (b : p ∈ pp Y) (h : (X ∩ Y).card ≤ 2) :
    p = X ∩ Y := eq_of_subset_of_card_le (subset_inter (mem_pp.mp a).1 (mem_pp.mp b).1)
      (by rw [(mem_pp.mp a).2]; exact h)
lemma subU (a : D ⊆ H) (b : E ⊆ H) : D ∪ E ⊆ H := union_subset a b
lemma minus (_h : D ⊆ H) : Disjoint D (H \ D) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
lemma splitSize (h : D ⊆ H) : D.card + (H \ D).card = H.card := by
  rw [card_sdiff_of_subset h]; have := card_le_card h; omega

structure Valid (G : Fam V) : Prop where
  edge : ∀ e ∈ G, e.card = 3
  sparse : ∀ D ⊆ G, 0 < D.card → D.card ≤ 8 →
    D.card + 2 ≤ (vs D).card ∧ (D.card = 8 → 10 < (vs D).card)

lemma Valid.sub (v : Valid G) (h : H ⊆ G) : Valid H :=
  ⟨fun e he => v.edge e (h he),fun D hd => v.sparse D (hd.trans h)⟩

structure Tight (L : Fam V) (j : ℕ) (D : Fam V) : Prop where
  sub : D ⊆ L
  size : D.card = j
  span : (vs D).card = j + 2

variable {i j : ℕ}
lemma Tight.up (a : Tight L i D) (b : L ⊆ G) : Tight G i D :=
  ⟨a.sub.trans b,a.size,a.span⟩
lemma Valid.one (v : Valid G) (a : e ∈ G) : Tight G 1 {e} :=
  ⟨singleton_subset_iff.mpr a,card_singleton _,by rw [vone, v.edge e a]⟩

lemma meet (v : Valid G) (a : Tight G i D) (b : Tight G j E)
    (d : Disjoint D E) (lo : 0 < i+j) (hi : i+j ≤ 8) :
    (vs D ∩ vs E).card ≤ 2 ∧ (i+j = 8 → (vs D ∩ vs E).card < 2) := by
  have hc : (D ∪ E).card = i + j := by rw [card_union_of_disjoint d,a.size,b.size]
  have h := v.sparse _ (subU a.sub b.sub) (by omega) (by omega)
  rw [vu] at h
  have := card_union_add_card_inter (vs D) (vs E)
  have := a.span
  have := b.span
  omega

structure Free (L : Fam V) : Prop extends Valid L where
  four : ∀ Q ⊆ L, Q.card = 4 → 6 < (vs Q).card

lemma Free.sub (v : Free L) (h : H ⊆ L) : Free H :=
  ⟨v.toValid.sub h,fun D hd => v.four D (hd.trans h)⟩
lemma apart (v : Free L) (a : Tight L i D) (b : Tight L j E)
    (d : Disjoint D E) (n : i+j = 4) : Disjoint (pp (vs D)) (pp (vs E)) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h := v.four _ (subU a.sub b.sub) (by rw [card_union_of_disjoint d,a.size,b.size,n])
  rw [vu] at h
  have := card_union_add_card_inter (vs D) (vs E)
  have := a.span
  have := b.span
  have := overlap hp hq
  omega
lemma isolated (v : Free L) (a : Tight L 3 D) (b : E ⊆ L) (d : Disjoint D E) :
    Disjoint (pp (vs D)) (sh E) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨e, he, hpe⟩ := mem_biUnion.mp hq
  have hh := apart v a (v.toValid.one (b he)) (d.mono_right (singleton_subset_iff.mpr he)) rfl
  rw [vone] at hh
  exact disjoint_left.mp hh hp hpe

noncomputable section
open Classical

def tips (L H : Fam V) : Fam V :=
  (pp (vs L)).filter fun p => p ∉ sh L ∧ ∃ D, Tight H 2 D ∧ p ∈ pp (vs D)
def bonus (L H : Fam V) : Fam V :=
  (pp (vs L)).filter fun p => p ∉ sh L ∧ ∃ D e, Tight H 2 D ∧ Tight L 3 (insert e D) ∧
    p ∈ pp (vs (insert e D))

lemma tipmem (h : H ⊆ L) (a : Tight H 2 D) (b : p ∈ pp (vs D)) (c : p ∉ sh L) :
    p ∈ tips L H := mem_filter.mpr ⟨pm (vm (a.sub.trans h)) b,c,D,a,b⟩
lemma tipinc (h : H ⊆ G) : tips L H ⊆ tips L G := by
  intro p hp
  obtain ⟨a,b,D,d,c⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,b,D,d.up h,c⟩
lemma boninc (h : H ⊆ G) : bonus L H ⊆ bonus L G := by
  intro p hp
  obtain ⟨a,b,D,e,d,t,c⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,b,D,e,d.up h,t,c⟩

lemma tips_sep (v : Free L) (a : D ⊆ L) (b : E ⊆ L) (h : Disjoint D E) :
    Disjoint (tips L D) (tips L E) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨_,_,_,c,u⟩ := mem_filter.mp hp
  obtain ⟨_,_,_,d,w⟩ := mem_filter.mp hq
  exact disjoint_left.mp (apart v (c.up a) (d.up b) (h.mono c.sub d.sub) rfl) u w

lemma add_count {α : Type} [DecidableEq α] {A B C : Finset α} (a : A ⊆ C) (b : B ⊆ C)
    (d : Disjoint A B) : A.card + B.card ≤ C.card :=
  by rw [← card_union_of_disjoint d]; exact card_le_card (union_subset a b)

lemma shinc (a : H ⊆ G) : sh H ⊆ sh G := by
  intro p hp
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hp
  exact se (a he) h

lemma splitSh (a : D ⊆ H) (d : Disjoint (sh D) (sh (H \ D))) :
    (sh D).card + (sh (H \ D)).card ≤ (sh H).card :=
  add_count (shinc a) (shinc sdiff_subset) d
lemma splitTips (v : Free L) (h : H ⊆ L) (a : D ⊆ H) :
    (tips L D).card + (tips L (H \ D)).card ≤ (tips L H).card :=
  add_count (tipinc a) (tipinc sdiff_subset)
    (tips_sep v (a.trans h) (sdiff_subset.trans h) (minus a))

lemma pair_shadow (v : Valid L) (a : Tight L 2 D) : (sh D).card = 5 := by
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp a.size
  have he := v.edge e (a.sub (by simp))
  have hf := v.edge f (a.sub (by simp))
  have hv := a.span
  rw [vi,vone] at hv
  have h : (e ∩ f).card = 2 := by have := card_union_add_card_inter e f; omega
  rw [si,sone,card_union,pinter,pp_size,pp_size,pp_size,he,hf,h]
  decide

lemma extend_two (v : Valid L) (a : Tight L 2 D) (b : e ∈ L) (c : e ∉ D)
    (p1 : p ∈ pp (vs D)) (p2 : p ∈ pp e) : Tight L 3 (insert e D) := by
  have hs := insert_subset b a.sub
  have hc : (insert e D).card = 3 := by rw [card_insert_of_notMem c,a.size]
  refine ⟨hs,hc,?_⟩
  have h := (v.sparse _ hs (by omega) (by omega)).1
  rw [vi] at h ⊢
  have := card_union_add_card_inter e (vs D)
  have := v.edge e b
  have := a.span
  have := overlap p2 p1
  omega

lemma two_of_meet (v : Valid L) (a : e ∈ L) (b : f ∈ L) (c : e ≠ f)
    (d : 2 ≤ (e ∩ f).card) : Tight L 2 {e,f} := by
  have hs : ({e,f} : Fam V) ⊆ L := insert_subset a (singleton_subset_iff.mpr b)
  have hc : ({e,f} : Fam V).card = 2 := by simp [c]
  refine ⟨hs,hc,?_⟩
  have h := (v.sparse _ hs (by omega) (by omega)).1
  rw [vi,vone] at h ⊢
  have := card_union_add_card_inter e f
  have := v.edge e a
  have := v.edge f b
  omega

set_option maxHeartbeats 800000 in
lemma three_shadow (v : Valid L) (a : Tight L 3 Q) (d : Tight Q 2 D) :
    7 ≤ (sh Q).card := by
  have hd := card_sdiff_of_subset d.sub
  rw [a.size,d.size] at hd
  obtain ⟨e,he⟩ := card_eq_one.mp hd
  have eq : insert e D = Q := by
    rw [← singleton_union, ← he, sdiff_union_of_subset d.sub]
  have heQ : e ∈ Q := eq ▸ mem_insert_self _ _
  have hv := a.span
  have hvs : vs Q = e ∪ vs D := by rw [← eq, vi]
  rw [hvs] at hv
  have h3 := v.edge e (a.sub heQ)
  have hi : (e ∩ vs D).card = 2 := by
    have := card_union_add_card_inter e (vs D)
    have := d.span
    omega
  have h := card_le_card (inter_subset_inter (Subset.refl (pp e)) (sp (Subset.refl (vs D))))
  rw [pinter,pp_size,hi] at h
  rw [← eq,si,card_union,pp_size,h3,pair_shadow v (d.up a.sub)]
  change _ ≤ 1 at h
  change 7 ≤ 3 + 5 - _
  omega

set_option maxHeartbeats 800000 in
lemma hasD (v : Valid L) (a : Tight L 3 Q) : ∃ D, Tight Q 2 D := by
  obtain ⟨e,f,g,ef,eg,fg,rfl⟩ := card_eq_three.mp a.size
  have w := v.sub a.sub
  by_contra! h
  have sm (x y : Finset V) (hx : x ∈ ({e,f,g} : Fam V)) (hy : y ∈ ({e,f,g} : Fam V))
      (ne : x ≠ y) : (x ∩ y).card ≤ 1 := by
    by_contra! h'
    exact h _ (two_of_meet w hx hy ne h')
  have a1 := sm e f (by simp) (by simp) ef
  have a2 := sm e g (by simp) (by simp) eg
  have a3 := sm f g (by simp) (by simp) fg
  have m := card_union_le (e ∩ f) (e ∩ g)
  rw [← inter_union_distrib_left] at m
  have := card_union_add_card_inter e (f ∪ g)
  have := card_union_add_card_inter f g
  have := w.edge e (by simp)
  have := w.edge f (by simp)
  have := w.edge g (by simp)
  have hv := a.span
  rw [vi,vi,vone] at hv
  omega


lemma confined (v : Free L) (a : Tight L 3 Q) (b : p ∈ pp (vs Q)) (c : p ∈ sh L) :
    p ∈ sh Q := by
  obtain ⟨e,he,hp⟩ := mem_biUnion.mp c
  by_cases h : e ∈ Q
  · exact se h hp
  have d := isolated v a (sdiff_subset : L \ Q ⊆ L) (minus a.sub)
  exact False.elim (disjoint_left.mp d b (se (mem_sdiff.mpr ⟨he,h⟩) hp))

set_option maxHeartbeats 800000 in
lemma twoD (v : Free L) (a : Tight L 3 Q) (d : Tight Q 2 D) (b : Tight Q 2 E)
    (ne : D ≠ E) : 9 ≤ (sh Q).card + (tips L Q).card := by
  have h : D ∪ E = Q := by
    have hle := subU d.sub b.sub
    have hs : D ⊂ D ∪ E := by
      refine ⟨subset_union_left, fun h => ne ?_⟩
      exact (eq_of_subset_of_card_le (subset_union_right.trans h)
        (by rw [d.size,b.size])).symm
    exact eq_of_subset_of_card_le hle (by
      have := card_lt_card hs; have := d.size; have := a.size; omega)
  have hv := a.span
  rw [← h,vu] at hv
  have hi : (vs D ∩ vs E).card = 3 := by
    have := card_union_add_card_inter (vs D) (vs E)
    have := d.span; have := b.span; omega
  have maps (F : Fam V) (c : Tight Q 2 F) : pp (vs F) ⊆ sh Q ∪ tips L Q := by
    intro p hp
    by_cases hs : p ∈ sh L
    · exact mem_union_left _ (confined v a (pm (vm c.sub) hp) hs)
    · exact mem_union_right _ (tipmem a.sub c hp hs)
  have hc := card_le_card (union_subset (maps D d) (maps E b))
  rw [card_union,pinter,pp_size,pp_size,pp_size,d.span,b.span,hi] at hc
  exact le_trans hc (card_union_le _ _)

structure Shape (L Q : Fam V) (x y z : V) (A : Finset V) : Prop where
  xy : ({x,y} : Finset V) ∈ pp (vs Q) \ sh L
  xz : ({x,z} : Finset V) ∈ pp (vs Q) \ sh L
  yz : ({y,z} : Finset V) ∈ sh Q
  labs : A.card = 2
  xl : ∀ l ∈ A, ({x,l} : Finset V) ∈ sh Q

def Good (L Q : Fam V) := ∃ x y z A, Shape L Q x y z A
lemma mkPair {x y : V} (a : x ∈ X) (b : y ∈ X) (c : x ≠ y) :
    ({x,y} : Finset V) ∈ pp X :=
  mem_pp.mpr ⟨insert_subset a (singleton_subset_iff.mpr b),by simp [c]⟩
lemma getPair {x y : V} (a : ({x,y} : Finset V) ∈ pp X) :
    x ∈ X ∧ y ∈ X ∧ x ≠ y := by
  obtain ⟨h,k⟩ := mem_pp.mp a
  exact ⟨h (by simp),h (by simp),by rintro rfl; simp at k⟩

set_option maxHeartbeats 800000 in
lemma copy_shape (v : Free L) (a : Tight L 3 (insert e D)) (d : Tight L 2 D)
    (b : Disjoint (pp e) (sh D)) : Good L (insert e D) := by
  have he : e ∈ L := a.sub (mem_insert_self _ _)
  have hc := v.edge _ he
  have hv := a.span
  rw [vi] at hv
  have hi : (e ∩ vs D).card = 2 := by
    have := card_union_add_card_inter e (vs D); have := d.span; omega
  have hx : (e \ vs D).card = 1 := by
    have := card_sdiff_add_card_inter e (vs D); omega
  have hy : (vs D \ e).card = 2 := by
    have hi' := card_sdiff_add_card_inter (vs D) e
    rw [inter_comm] at hi'
    have := d.span; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hx
  obtain ⟨y,z,ne,hy⟩ := card_eq_two.mp hy
  obtain ⟨xe,xd⟩ := mem_sdiff.mp (show x ∈ e \ vs D by rw [hx]; simp)
  obtain ⟨yd,ye⟩ := mem_sdiff.mp (show y ∈ vs D \ e by rw [hy]; simp)
  obtain ⟨zd,ze⟩ := mem_sdiff.mp (show z ∈ vs D \ e by rw [hy]; simp)
  have gap (w : V) (wd : w ∈ vs D) (we : w ∉ e) :
      ({x,w} : Finset V) ∈ pp (vs (insert e D)) \ sh L := by
    have h : ({x,w} : Finset V) ∈ pp (vs (insert e D)) := by
      rw [vi]
      exact mkPair (mem_union_left _ xe) (mem_union_right _ wd) (by rintro rfl; contradiction)
    refine mem_sdiff.mpr ⟨h,fun hs => ?_⟩
    have hq := confined v a h hs
    rw [si] at hq
    rcases mem_union.mp hq with t | t
    · exact we (getPair t).2.1
    · exact xd (getPair (sp (Subset.refl _) t)).1
  refine ⟨x,y,z,e ∩ vs D,gap y yd ye,gap z zd ze,?_,hi,?_⟩
  · rw [si]
    apply mem_union_right
    have hs := sp (Subset.refl (vs D))
    have hone : (pp (vs D) \ sh D).card = 1 := by
      rw [card_sdiff_of_subset hs,pp_size,d.span,pair_shadow v.toValid d]; decide
    have hm : e ∩ vs D ∈ pp (vs D) \ sh D :=
      mem_sdiff.mpr ⟨mem_pp.mpr ⟨inter_subset_right,hi⟩,
        disjoint_left.mp b (mem_pp.mpr ⟨inter_subset_left,hi⟩)⟩
    by_contra h
    have heq := card_le_one.mp hone.le _ (mem_sdiff.mpr ⟨mkPair yd zd ne,h⟩) _ hm
    exact ye (mem_inter.mp (show y ∈ e ∩ vs D by rw [← heq]; simp)).1
  · intro l hl
    obtain ⟨le,ld⟩ := mem_inter.mp hl
    rw [si]
    exact mem_union_left _ (mkPair xe le (by rintro rfl; contradiction))

set_option maxHeartbeats 800000 in
lemma classify (v : Free L) (a : Tight L 3 Q) :
    (8 ≤ (sh Q).card ∧ Good L Q) ∨ 73*3 ≤ 27*(sh Q).card + 18*(tips L Q).card := by
  obtain ⟨D,d⟩ := hasD v.toValid a
  have h := three_shadow v.toValid a d
  have hc := card_sdiff_of_subset d.sub
  rw [a.size,d.size] at hc
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have eq : insert e D = Q := by rw [← singleton_union, ← he, sdiff_union_of_subset d.sub]
  obtain ⟨heQ,heD⟩ := mem_sdiff.mp (show e ∈ Q \ D by rw [he]; simp)
  by_cases t : Disjoint (pp e) (sh D)
  · left
    have e3 := v.edge _ (a.sub heQ)
    have td := d.up a.sub
    rw [← eq] at a ⊢
    refine ⟨?_,copy_shape v a td t⟩
    rw [si,card_union_of_disjoint t,pp_size,e3,pair_shadow v.toValid td]
    decide
  · right
    obtain ⟨p,hp,hq⟩ := not_disjoint_iff.mp t
    obtain ⟨f,hf,hpf⟩ := mem_biUnion.mp hq
    have dd := two_of_meet (v.toValid.sub a.sub) heQ (d.sub hf)
      (by rintro rfl; contradiction) (overlap hp hpf)
    have r := twoD v a d dd (by intro eq; apply heD; rw [eq]; simp)
    omega


set_option maxHeartbeats 800000 in
lemma five_three (v : Valid L) (a : Tight L 5 Q) (b : Tight L 3 (insert e E))
    (d : Disjoint Q E) (h : E.card = 2)
    (u : p ∈ pp (vs Q)) (w : p ∈ pp (vs (insert e E))) (c : p ∉ sh L) : False := by
  by_cases he : e ∈ Q
  · have hc : (Q ∪ insert e E).card = 7 := by
      rw [union_insert,insert_eq_of_mem (mem_union_left _ he),card_union_of_disjoint d,a.size,h]
    have hs := (v.sparse _ (subU a.sub b.sub) (by omega) (by omega)).1
    rw [vu] at hs
    have x : e ⊆ vs Q ∩ vs (insert e E) := subset_inter (ve he) (ve (mem_insert_self _ _))
    have y : e = vs Q ∩ vs (insert e E) := by
      apply eq_of_subset_of_card_le x
      have := v.edge _ (a.sub he)
      have := card_union_add_card_inter (vs Q) (vs (insert e E))
      have := a.span; have := b.span; omega
    apply c
    apply se (a.sub he)
    rw [y,← pinter]
    exact mem_inter.mpr ⟨u,w⟩
  · have di : Disjoint Q (insert e E) := by
      refine disjoint_left.mpr fun f hf hf' => ?_
      rcases mem_insert.mp hf' with rfl | t
      · contradiction
      · exact disjoint_left.mp d hf t
    exact (meet v a b di (by decide) (by decide)).2 rfl |>.not_ge (overlap u w)

def Past (L H : Fam V) : Prop :=
  ∀ e ∈ L, e ∉ H → ∃ C, Tight L 3 C ∧ e ∈ C ∧ Disjoint C H

set_option maxHeartbeats 800000 in
lemma orphan (v : Free L) (r : R ⊆ L) (hist : Past L R) (hr : H ⊆ R)
    (d : Tight H 2 D) (he : e ∉ R) (t : Tight L 3 (insert e D)) :
    2 + (bonus L (H \ D)).card ≤ (bonus L H).card := by
  have h := hr.trans r
  have el := t.sub (mem_insert_self _ _)
  obtain ⟨C,a,ec,dis⟩ := hist e el he
  have disD := dis.mono_right (d.sub.trans hr)
  have hc : (C ∪ D).card = 5 := by rw [card_union_of_disjoint disD,a.size,d.size]
  have ds := d.sub.trans h
  have ins : insert e D ⊆ C ∪ D := insert_subset (mem_union_left _ ec) subset_union_right
  have b : Tight L 5 (C ∪ D) := by
    refine ⟨subU a.sub ds,hc,?_⟩
    have lw := (v.sparse _ (subU a.sub ds) (by omega) (by omega)).1
    rw [vu] at lw ⊢
    have hi : 3 ≤ (vs C ∩ vs (insert e D)).card := by
      have := card_le_card (subset_inter (ve ec) (ve (mem_insert_self e D)))
      rwa [v.edge e el] at this
    have um : vs C ∪ vs D ⊆ vs C ∪ vs (insert e D) :=
      union_subset_union (Subset.refl _) (vm (subset_insert _ _))
    have := card_le_card um
    have := card_union_add_card_inter (vs C) (vs (insert e D))
    have := a.span; have := t.span; omega
  let B := pp (vs (insert e D)) \ sh (insert e D)
  have bm (p : Finset V) (hp : p ∈ B) : p ∈ bonus L H := by
    obtain ⟨u,w⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨pm (vm t.sub) u,fun hs => w (confined v t u hs),D,e,d,t,u⟩
  have bd : Disjoint B (bonus L (H \ D)) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨_,ns,E,f,u,w,z⟩ := mem_filter.mp hp'
    have dx : Disjoint (C ∪ D) E := by
      rw [disjoint_union_left]
      exact ⟨dis.mono_right (u.sub.trans (sdiff_subset.trans hr)),(minus d.sub).mono_right u.sub⟩
    exact five_three v.toValid b w dx u.size (pm (vm ins) (mem_sdiff.mp hp).1) z ns
  have lc : 2 ≤ B.card := by
    dsimp [B]
    rw [card_sdiff_of_subset (sp (Subset.refl _)),pp_size,t.span,si]
    have k := card_union_le (pp e) (sh D)
    rw [pp_size,v.edge e el,pair_shadow v.toValid (d.up h)] at k
    change _ ≤ 3 + 5 at k
    change 2 ≤ 10 - _
    omega
  exact (Nat.add_le_add_right lc _).trans (add_count (fun p hp => bm p hp) (boninc sdiff_subset) bd)

-- 普通点对权重为 27，两边见证的缺对为 18，三边见证的额外缺对为 6。
def cost (L H : Fam V) : ℕ := 27*(sh H).card + 18*(tips L H).card + 6*(bonus L H).card

set_option maxHeartbeats 800000 in
lemma tail_cost (v : Free L) (r : R ⊆ L) (hist : Past L R)
    (no3 : ∀ T, ¬ Tight R 3 T) (H : Fam V) (hr : H ⊆ R) :
    73*H.card ≤ cost L H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    have h := hr.trans r
    by_cases hd : ∃ D, Tight H 2 D
    · obtain ⟨D,d⟩ := hd
      have dl := d.up h
      have ds := d.sub
      have hc := splitSize ds
      have de := d.size
      have ih' := ih (H \ D) ⟨sdiff_subset,fun a => by have := card_le_card a; omega⟩
        (sdiff_subset.trans hr)
      have iso : Disjoint (pp (vs D)) (sh (R \ D)) := by
        refine disjoint_left.mpr fun p hp hp' => ?_
        obtain ⟨e,he,pe⟩ := mem_biUnion.mp hp'
        obtain ⟨he,ne⟩ := mem_sdiff.mp he
        exact no3 _ (extend_two (v.toValid.sub r) (d.up hr) he ne hp pe)
      have hs := splitSh ds (iso.mono (sp (Subset.refl _)) (shinc (sdiff_subset_sdiff hr (Subset.refl _))))
      rw [pair_shadow v.toValid dl] at hs
      have ht := splitTips v h ds
      unfold cost at ih' ⊢
      by_cases t : ∃ p ∈ pp (vs D), p ∉ sh L
      · obtain ⟨p,hp,hq⟩ := t
        have := card_pos.mpr (show (tips L D).Nonempty from
          ⟨p,tipmem dl.sub (show Tight D 2 D from ⟨Subset.refl _,d.size,d.span⟩) hp hq⟩)
        have := card_le_card (boninc (L:=L) (sdiff_subset : H \ D ⊆ H))
        omega
      · have hx : (pp (vs D) \ sh D).Nonempty := by
          rw [← card_pos,card_sdiff_of_subset (sp (Subset.refl _)),pp_size,d.span,pair_shadow v.toValid dl]
          decide
        obtain ⟨p,hp⟩ := hx
        obtain ⟨u,w⟩ := mem_sdiff.mp hp
        have hx : p ∈ sh L := Classical.byContradiction fun hn => t ⟨p,u,hn⟩
        obtain ⟨e,he,pe⟩ := mem_biUnion.mp hx
        have ne : e ∉ D := fun heD => w (se heD pe)
        have er : e ∉ R := fun heR => disjoint_left.mp iso u (se (mem_sdiff.mpr ⟨heR,ne⟩) pe)
        have := orphan v r hist hr d er (extend_two v.toValid dl he ne u pe)
        omega
    · by_cases h0 : H = ∅
      · simp [h0]
      obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h0
      have ds := singleton_subset_iff.mpr he
      have hc := splitSize ds
      rw [card_singleton] at hc
      have ih' := ih (H \ {e}) ⟨sdiff_subset,fun a => by have := card_le_card a; omega⟩
        (sdiff_subset.trans hr)
      have iso : Disjoint (sh {e}) (sh (H \ {e})) := by
        rw [sone]
        refine disjoint_left.mpr fun p hp hp' => ?_
        obtain ⟨f,hf,pf⟩ := mem_biUnion.mp hp'
        obtain ⟨hf,ne⟩ := mem_sdiff.mp hf
        exact hd ⟨_,two_of_meet (v.toValid.sub h) he hf
          (by rintro rfl; exact ne (mem_singleton_self _)) (overlap hp pf)⟩
      have hs := splitSh ds iso
      rw [sone,pp_size,v.edge e (h he)] at hs
      change 3 + _ ≤ _ at hs
      have := splitTips v h ds
      have := card_le_card (boninc (L:=L) (sdiff_subset : H \ {e} ⊆ H))
      unfold cost at ih' ⊢
      omega

def Pack (L H : Fam V) (s : Finset (Fam V)) : Prop :=
  (∀ Q ∈ s, Tight H 3 Q ∧ Good L Q) ∧
  ∀ Q ∈ s, ∀ T ∈ s, Q ≠ T → Disjoint Q T

set_option maxHeartbeats 800000 in
lemma decomp (v : Free L) (H : Fam V) (h : H ⊆ L) (hist : Past L H) :
    ∃ s, Pack L H s ∧ 3*s.card ≤ H.card ∧ 73*H.card ≤ cost L H + 3*s.card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases t : ∃ Q, Tight H 3 Q
    case neg =>
      have hc := tail_cost v h hist (not_exists.mp t) H (Subset.refl _)
      exact ⟨∅,by simp [Pack],by simp,by simpa using hc⟩
    obtain ⟨Q,a⟩ := t
    have sub := a.sub
    have hc := splitSize sub
    have h3 := a.size
    have past : Past L (H \ Q) := by
      intro e he hn
      by_cases heH : e ∈ H
      · exact ⟨Q,a.up h,Classical.byContradiction fun hx => hn (mem_sdiff.mpr ⟨heH,hx⟩),minus sub⟩
      obtain ⟨C,b,c,d⟩ := hist e he heH
      exact ⟨C,b,c,d.mono_right sdiff_subset⟩
    obtain ⟨s,⟨u,w⟩,le,hw⟩ := ih (H \ Q)
      ⟨sdiff_subset,fun b => by have := card_le_card b; omega⟩ (sdiff_subset.trans h) past
    have u' : ∀ T ∈ s, Tight H 3 T ∧ Good L T :=
      fun T ht => ⟨(u T ht).1.up sdiff_subset,(u T ht).2⟩
    have hs := splitSh sub ((isolated v (a.up h) (sdiff_subset.trans h) (minus sub)).mono_left
      (sp (Subset.refl _)))
    have ht := splitTips v h sub
    have := card_le_card (boninc (L:=L) (sdiff_subset : H \ Q ⊆ H))
    unfold cost at hw ⊢
    rcases classify v (a.up h) with ⟨h8,g⟩ | hpay
    · have dj (T) (ht : T ∈ s) := (minus sub).mono_right (u T ht).1.sub
      have nq : Q ∉ s := by
        intro hq
        have h0 := disjoint_self.mp (dj Q hq)
        simp [h0] at h3
      refine ⟨insert Q s,⟨?_,?_⟩,by rw [card_insert_of_notMem nq]; omega,
        by rw [card_insert_of_notMem nq]; omega⟩
      · intro T ht
        rcases mem_insert.mp ht with rfl | t
        · exact ⟨a,g⟩
        · exact u' T t
      · intro T ht F hf ne
        rcases mem_insert.mp ht with rfl | tt <;> rcases mem_insert.mp hf with rfl | ff
        · contradiction
        · exact dj _ ff
        · exact (dj _ tt).symm
        · exact w T tt F ff ne
    · exact ⟨s,⟨u',w⟩,by omega,by omega⟩

-- 对四边紧块的支撑集作局部计数。
structure Block (G Q L : Fam V) : Prop where
  v : Valid G
  q : Tight G 4 Q
  l : L ⊆ G
  dj : Disjoint Q L

lemma Block.bound (a : Block G Q L) (b : H ⊆ L) (c : H.card ≤ 4) :
    6 + H.card ≤ (vs Q ∪ vs H).card ∧
    (H.card = 4 → 10 < (vs Q ∪ vs H).card) := by
  have hc := card_union_of_disjoint (a.dj.mono_right b)
  rw [a.q.size] at hc
  have h := a.v.sparse _ (subU a.q.sub (b.trans a.l)) (by omega) (by omega)
  rw [vu] at h
  omega

lemma Block.cut (a : Block G Q L) (t : Tight L i D) (h : i ≤ 4) :
    (vs Q ∩ vs D).card ≤ 2 :=
  (meet a.v a.q (t.up a.l) (a.dj.mono_right t.sub) (by omega) (by omega)).1

lemma grow (h : 2 ≤ (X ∩ Y).card) (s : X ⊆ Z) :
    (Z ∪ Y).card + 2 ≤ Z.card + Y.card := by
  have := card_le_card (inter_subset_inter s (Subset.refl Y))
  have := card_union_add_card_inter Z Y
  omega

lemma touching (A : Fam V) (X : Finset V)
    (ha : ∀ e ∈ A, e.card = 3 ∧ 2 ≤ (X ∩ e).card) :
    (X ∪ vs A).card ≤ X.card + A.card := by
  induction A using Finset.induction_on with
  | empty => simp [vs]
  | @insert e A ne ih =>
    obtain ⟨h1,h2⟩ := ha e (mem_insert_self _ _)
    specialize ih (fun f hf => ha f (mem_insert_of_mem hf))
    have h := grow h2 (subset_union_left (s₂ := vs A))
    rw [vi,union_comm e,← union_assoc,card_insert_of_notMem ne]
    omega

set_option maxHeartbeats 800000 in
lemma Block.shadow (a : Block G Q L) : (pp (vs Q) ∩ sh L).card ≤ 3 := by
  let A := L.filter (fun e => 2 ≤ (vs Q ∩ e).card)
  have s : A ⊆ L := filter_subset _ _
  have sm : A.card ≤ 3 := by
    by_contra! h
    have pos : 0 < (A.powersetCard 4).card := by
      rw [card_powersetCard]; exact Nat.choose_pos h
    obtain ⟨D,hD⟩ := card_pos.mp pos
    obtain ⟨d,c⟩ := mem_powersetCard.mp hD
    have hu := touching D (vs Q) (fun e he =>
      ⟨a.v.edge e (a.l (s (d he))),(mem_filter.mp (d he)).2⟩)
    have := (a.bound (d.trans s) c.le).2 c
    have := a.q.span
    omega
  have m : pp (vs Q) ∩ sh L ⊆ A.biUnion (fun e => pp (vs Q ∩ e)) := by
    intro p hp
    obtain ⟨hq,hl⟩ := mem_inter.mp hp
    obtain ⟨e,he,pe⟩ := mem_biUnion.mp hl
    refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,overlap hq pe⟩,?_⟩
    rw [← pinter]
    exact mem_inter.mpr ⟨hq,pe⟩
  refine (card_le_card m).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => (1:ℕ)) ?_).trans (by simpa using sm)
  intro e he
  have hm := a.cut ((a.v.sub a.l).one (s he)) (by decide)
  rw [vone] at hm
  have hm' := (mem_filter.mp he).2
  rw [pp_size,le_antisymm hm hm']
  decide


set_option maxHeartbeats 800000 in
lemma Block.tip (a : Block G Q L) : (pp (vs Q) ∩ tips L L).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨pQ,pm'⟩ := mem_inter.mp hp
  obtain ⟨rQ,rm'⟩ := mem_inter.mp hr
  obtain ⟨_,_,D,d,pD⟩ := mem_filter.mp pm'
  obtain ⟨_,_,E,b,rE⟩ := mem_filter.mp rm'
  have u := a.bound (subU d.sub b.sub) (by
    have := card_union_le D E; have := d.size; have := b.size; omega)
  rw [vu] at u
  by_cases de : Disjoint D E
  · have h4 : (D ∪ E).card = 4 := by rw [card_union_of_disjoint de,d.size,b.size]
    have h1 := grow (overlap pQ pD) (Subset.refl _)
    have h2 := grow (overlap rQ rE) (show vs Q ⊆ vs Q ∪ vs D from subset_union_left)
    rw [union_assoc] at h2
    have := a.q.span; have := d.span; have := b.span
    omega
  · by_cases h : D = E
    · subst E
      exact (inter_eq pQ pD (a.cut d (by decide))).trans (inter_eq rQ rE (a.cut d (by decide))).symm
    obtain ⟨f,hf,hf'⟩ := not_disjoint_iff.mp de
    have lo : 3 ≤ (D ∪ E).card := by
      have ht : D ⊂ D ∪ E := by
        refine ⟨subset_union_left, fun hle => h ?_⟩
        exact (eq_of_subset_of_card_le (subset_union_right.trans hle)
          (by rw [d.size,b.size])).symm
      have := card_lt_card ht; have := d.size; omega
    have y := card_le_card (subset_inter (ve hf) (ve hf'))
    rw [a.v.edge _ (a.l (d.sub hf))] at y
    have hw : (vs Q ∩ (vs D ∪ vs E)).card ≤ 2 := by
      have := card_union_add_card_inter (vs D) (vs E)
      have := card_union_add_card_inter (vs Q) (vs D ∪ vs E)
      have := a.q.span; have := d.span; have := b.span; omega
    exact (inter_eq pQ (pm subset_union_left pD) hw).trans
      (inter_eq rQ (pm subset_union_right rE) hw).symm

set_option maxHeartbeats 800000 in
lemma Block.mark (a : Block G Q L) (h : (pp (vs Q) ∩ bonus L L).Nonempty) :
    (pp (vs Q) ∩ sh L).card = 0 := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨pQ,pb⟩ := mem_inter.mp hp
  obtain ⟨_,ns,D,e,_,t,pT⟩ := mem_filter.mp pb
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun r hr => ?_
  obtain ⟨rQ,rS⟩ := mem_inter.mp hr
  obtain ⟨f,hf,rf⟩ := mem_biUnion.mp rS
  have ne : f ∉ insert e D := by
    intro hf'
    have k := a.cut t (by decide)
    have eq := (inter_eq pQ pT k).trans (inter_eq rQ (pm (ve hf') rf) k).symm
    exact ns (eq.symm ▸ se hf rf)
  have s := insert_subset hf t.sub
  have hc : (insert f (insert e D)).card = 4 := by rw [card_insert_of_notMem ne,t.size]
  have lw := (a.bound s hc.le).2 hc
  rw [vi,union_comm f,← union_assoc] at lw
  have := grow (overlap pQ pT) (Subset.refl _)
  have := grow (overlap rQ rf) (show vs Q ⊆ vs Q ∪ vs (insert e D) from subset_union_left)
  have := a.q.span; have := t.span; have := a.v.edge _ (a.l hf)
  omega

def paid (L U : Fam V) : ℕ :=
  27*(U ∩ sh L).card + 18*(U ∩ tips L L).card + 6*(U ∩ bonus L L).card

lemma Block.bill (a : Block G Q L) : paid L (pp (vs Q)) ≤ 108 := by
  have t := a.tip
  unfold paid
  by_cases h : (pp (vs Q) ∩ bonus L L).Nonempty
  · have := a.mark h
    have hw := card_le_card (inter_subset_left (s₁ := pp (vs Q)) (s₂ := bonus L L))
    rw [pp_size,a.q.span] at hw
    change _ ≤ 15 at hw
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    have := a.shadow; omega


lemma add_paid {A B : Fam V} (d : Disjoint A B) :
    paid L (A ∪ B) = paid L A + paid L B := by
  have h (C : Fam V) : ((A ∪ B) ∩ C).card = (A ∩ C).card + (B ∩ C).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (d.mono inter_subset_left inter_subset_left)]
  unfold paid
  rw [h,h,h]
  omega

set_option maxHeartbeats 800000 in
lemma reserve (G : Fam V) (v : Valid G) :
    ∃ L U : Fam V, L ⊆ G ∧ Free L ∧
      (∀ p ∈ U, ∃ Q, Tight G 4 Q ∧ p ∈ pp (vs Q)) ∧
      3*paid L U + 219*G.card ≤ 80*U.card + 219*L.card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : ∃ Q, Tight G 4 Q
    case neg =>
      refine ⟨G,∅,Subset.refl _,⟨v,?_⟩,by simp,by simp [paid]⟩
      intro Q s c
      have := (v.sparse _ s (by omega) (by omega)).1
      exact lt_of_not_ge fun h' => h ⟨Q,s,c,by omega⟩
    obtain ⟨Q,a⟩ := h
    have hc := splitSize a.sub
    have h4 := a.size
    obtain ⟨L,U,l,fr,w,hb⟩ := ih (G \ Q)
      ⟨sdiff_subset,fun b => by have := card_le_card b; omega⟩ (v.sub sdiff_subset)
    have lg := l.trans (sdiff_subset : G \ Q ⊆ G)
    have b : Block G Q L := ⟨v,a,lg,(minus a.sub).mono_right l⟩
    have dis : Disjoint (pp (vs Q)) U := by
      refine disjoint_left.mpr fun p hp hU => ?_
      obtain ⟨F,f,pf⟩ := w p hU
      have hm := meet v a (f.up sdiff_subset) ((minus a.sub).mono_right f.sub)
        (by decide) (by decide)
      exact (hm.2 rfl).not_ge (overlap hp pf)
    refine ⟨L,pp (vs Q) ∪ U,lg,fr,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with q | u
      · exact ⟨Q,a,q⟩
      obtain ⟨F,f,pf⟩ := w p u
      exact ⟨F,f.up sdiff_subset,pf⟩
    · have n : (pp (vs Q)).card = 15 := by rw [pp_size,a.span]; decide
      rw [add_paid dis,card_union_of_disjoint dis,n]
      have := b.bill
      omega

lemma outside (L U : Fam V) : 3*paid L U + (U \ sh L).card ≤ 81*U.card := by
  have ht : U ∩ tips L L ⊆ U \ sh L := by
    intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    exact mem_sdiff.mpr ⟨a,(mem_filter.mp b).2.1⟩
  have hb : U ∩ bonus L L ⊆ U \ sh L := by
    intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    exact mem_sdiff.mpr ⟨a,(mem_filter.mp b).2.1⟩
  have := card_le_card ht; have := card_le_card hb
  have := card_sdiff_add_card_inter U (sh L)
  unfold paid
  omega

-- 仅保留边集互不相交的标准三边组。总亏损控制未覆盖的点对数和组外的边数。
set_option maxHeartbeats 800000 in
lemma stable (v : Valid G) (w : vs G ⊆ X) :
    ∃ L s, Free L ∧ vs L ⊆ X ∧ Pack L L s ∧ 3*s.card ≤ G.card ∧
      219*G.card + (pp X \ sh L).card ≤ 81*X.card.choose 2 + 9*s.card := by
  obtain ⟨L,U,l,fr,u,h⟩ := reserve G v
  obtain ⟨s,g,k,hL⟩ := decomp fr L (Subset.refl _) (by intro e he hn; contradiction)
  have wl := (vm l).trans w
  have le := card_le_card l
  refine ⟨L,s,fr,wl,g,k.trans le,?_⟩
  have ux : U ⊆ pp X := by
    intro p hp
    obtain ⟨Q,q,pq⟩ := u p hp
    exact pm ((vm q.sub).trans w) pq
  have all : paid L (pp X) = cost L L := by
    have ht : tips L L ⊆ pp X := (filter_subset _ _).trans (pm wl)
    have hb : bonus L L ⊆ pp X := (filter_subset _ _).trans (pm wl)
    unfold paid cost
    rw [inter_eq_right.mpr (sp wl),inter_eq_right.mpr ht,inter_eq_right.mpr hb]
  have eq := add_paid (L:=L) (minus ux)
  rw [union_sdiff_of_subset ux,all] at eq
  have ho := outside L (pp X \ U)
  have hm : pp X \ sh L ⊆ U ∪ ((pp X \ U) \ sh L) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    by_cases c : p ∈ U
    · exact mem_union_left _ c
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,c⟩,b⟩)
  have := (card_le_card hm).trans (card_union_le _ _)
  have hn := splitSize ux
  rw [pp_size] at hn
  omega

set_option maxHeartbeats 800000 in
lemma six_unique (v : Valid L) (a : Tight L 6 Q) {r : Finset V}
    (pQ : p ∈ pp (vs Q)) (rQ : r ∈ pp (vs Q)) (pS : p ∉ sh Q) (rS : r ∉ sh Q)
    (hp : p ∈ sh L) (hr : r ∈ sh L) : p = r := by
  obtain ⟨e,he,pe⟩ := mem_biUnion.mp hp
  obtain ⟨f,hf,rf⟩ := mem_biUnion.mp hr
  have en : e ∉ Q := fun h => pS (se h pe)
  have fn : f ∉ Q := fun h => rS (se h rf)
  by_cases ef : e = f
  · subst f
    have hh := (meet v a (v.one he) (by simp [en]) (by decide) (by decide)).1
    rw [vone] at hh
    exact (inter_eq pQ pe hh).trans (inter_eq rQ rf hh).symm
  have h : (insert e (insert f Q)).card = 8 := by
    rw [card_insert_of_notMem (by simp [ef,en]),card_insert_of_notMem fn,a.size]
  have b := (v.sparse _ (insert_subset he (insert_subset hf a.sub)) (by omega) h.le).2 h
  rw [vi,vi,union_comm f,union_comm e] at b
  have := grow (overlap pQ pe) (show vs Q ⊆ vs Q ∪ f from subset_union_left)
  have := grow (overlap rQ rf) (Subset.refl _)
  have := a.span; have := v.edge _ he; have := v.edge _ hf
  omega

set_option maxHeartbeats 800000 in
lemma cross_pair (v : Free L) (d : Tight L 3 D) (b : Tight L 3 E) (dj : Disjoint D E)
    {x y z t : V} {A B : Finset V}
    (i : Shape L D x y z A) (j : Shape L E x y t B) :
    ∃ l ∈ B, ({l,z} : Finset V) ∈ pp (vs (D ∪ E)) \ sh L := by
  have xyD := (mem_sdiff.mp i.xy).1
  have xyE := (mem_sdiff.mp j.xy).1
  have h := inter_eq xyD xyE (meet v.toValid d b dj (by decide) (by decide)).1
  have yz := getPair (sp (Subset.refl _) i.yz)
  have zD := yz.2.1
  have zE : z ∉ vs E := by
    intro hz
    have hm := mem_inter.mpr ⟨zD,hz⟩
    rw [← h] at hm
    rcases mem_insert.mp hm with eq | eq
    · exact (getPair (mem_sdiff.mp i.xz).1).2.2 eq.symm
    · exact yz.2.2 (mem_singleton.mp eq).symm
  have ht : Tight L 6 (D ∪ E) := by
    refine ⟨subU d.sub b.sub,by rw [card_union_of_disjoint dj,d.size,b.size],?_⟩
    rw [vu,card_union,← h,(mem_pp.mp xyD).2,d.span,b.span]
  have props (l : V) (hl : l ∈ B) :
      ({l,z} : Finset V) ∈ pp (vs (D ∪ E)) ∧ ({l,z} : Finset V) ∉ sh (D ∪ E) := by
    have xl := j.xl l hl
    obtain ⟨_,lE,xlne⟩ := getPair (sp (Subset.refl _) xl)
    have lD : l ∉ vs D := by
      intro u
      have hm := mem_inter.mpr ⟨u,lE⟩
      rw [← h] at hm
      rcases mem_insert.mp hm with eq | eq
      · exact xlne eq.symm
      · have ly := mem_singleton.mp eq
        exact (mem_sdiff.mp j.xy).2 (shinc b.sub (ly ▸ xl))
    rw [vu,su]
    refine ⟨mkPair (mem_union_right _ lE) (mem_union_left _ zD)
      (by rintro rfl; contradiction),?_⟩
    intro hh
    rcases mem_union.mp hh with hd | he
    · exact lD (getPair (sp (Subset.refl _) hd)).1
    · exact zE (getPair (sp (Subset.refl _) he)).2.1
  obtain ⟨u,w,ne,eq⟩ := card_eq_two.mp j.labs
  have hu : u ∈ B := by rw [eq]; simp
  have hw : w ∈ B := by rw [eq]; simp
  obtain ⟨pu,nu⟩ := props u hu
  obtain ⟨pw,nw⟩ := props w hw
  by_cases h1 : ({u,z} : Finset V) ∈ sh L
  · refine ⟨w,hw,mem_sdiff.mpr ⟨pw,fun h2 => ?_⟩⟩
    have q := six_unique v.toValid ht pu pw nu nw h1 h2
    have mem : u ∈ ({w,z} : Finset V) := by rw [← q]; simp
    simp [ne,(getPair pu).2.2] at mem
  · exact ⟨u,hu,mem_sdiff.mpr ⟨pu,h1⟩⟩

set_option maxHeartbeats 800000 in
lemma pack_bound {n k : ℕ} (hk : 0 < k) (hn : n ≤ k^3)
    {L : Fam (Fin n)} {s : Finset (Fam (Fin n))} {X : Finset (Fin n)}
    (v : Free L) (w : vs L ⊆ X) (g : Pack L L s) :
    s.card ≤ 12*(pp X \ sh L).card*k := by
  by_cases hs : s.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hs]
  have good : ∀ i ∈ s, ∃ x y z A, Shape L i x y z A := fun i hi => (g.1 i hi).2
  obtain ⟨i₀,h₀⟩ := hs
  obtain ⟨x₀,_⟩ := good i₀ h₀
  have : Nonempty (Fin n) := ⟨x₀⟩
  choose! x y z A h using good
  let M := pp X \ sh L
  let U := (univ : Finset (Fin n × Fin n)).filter fun p => ({p.1,p.2} : Finset (Fin n)) ∈ M
  have mu : U.card ≤ M.card * 4 := by
    apply smallFibers U M (fun p => ({p.1,p.2} : Finset (Fin n))) 4 (fun p hp => (mem_filter.mp hp).2)
    intro p hp
    let P : Finset (Fin n) := {p.1,p.2}
    have hp2 : P.card = 2 := (mem_pp.mp (mem_sdiff.mp (mem_filter.mp hp).2).1).2
    have hsub : (U.filter fun q => ({q.1,q.2} : Finset (Fin n)) = P) ⊆ P ×ˢ P := by
      intro q hq
      rw [mem_product,← (mem_filter.mp hq).2]
      simp
    exact (card_le_card hsub).trans (by rw [card_product,hp2])
  have um {D : Fam (Fin n)} (d : D ⊆ L) {a b : Fin n}
      (p : ({a,b} : Finset (Fin n)) ∈ pp (vs D) \ sh L) : (a,b) ∈ U :=
    mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨pm ((vm d).trans w) (mem_sdiff.mp p).1,
      (mem_sdiff.mp p).2⟩⟩
  have unique (i) (hi : i ∈ s) (j) (hj : j ∈ s) (p) (pi : p ∈ sh i) (pj : p ∈ sh j) :
      i = j := by
    by_contra ne
    have dj := isolated v (g.1 i hi).1 (g.1 j hj).1.sub (g.2 i hi j hj ne)
    exact disjoint_left.mp dj (sp (Subset.refl _) pi) pj
  have hh : s.card ≤ 3*U.card*k := by
    apply countGroups hk hn s U x y z A
    · exact fun i hi => um (g.1 i hi).1.sub (h i hi).xy
    · exact fun i hi => um (g.1 i hi).1.sub (h i hi).xz
    · intro i hi j hj hy hz
      exact unique i hi j hj _ (h i hi).yz (by rw [hy,hz]; exact (h j hj).yz)
    · intro i hi j hj hx l u b
      exact unique i hi j hj _ ((h i hi).xl l u) (by rw [hx]; exact (h j hj).xl l b)
    · intro i hi j hj ne eq
      obtain ⟨hx,hy⟩ := Prod.mk.inj eq
      have hj' := h j hj
      rw [hx,hy] at hj'
      obtain ⟨l,hl,hp⟩ := cross_pair v (g.1 i hi).1 (g.1 j hj).1
        (g.2 i hi j hj ne.symm) (h i hi) hj'
      exact ⟨l,hl,um (subU (g.1 i hi).1.sub (g.1 j hj).1.sub) hp⟩
  exact hh.trans (Nat.mul_le_mul_right k (show 3*U.card ≤ 12*M.card by omega))

set_option maxHeartbeats 800000 in
lemma valid_bound {n k : ℕ} (hk : 0 < k) (hn : n ≤ k^3)
    {G : Fam (Fin n)} {X : Finset (Fin n)} (v : Valid G) (w : vs G ⊆ X) :
    X.card.choose 2 + 4000*k*(8*G.card) ≤ 4000*k*(3*X.card.choose 2) := by
  obtain ⟨L,s,fr,wl,g,le,b⟩ := stable v w
  have t := pack_bound hk hn fr wl g
  have d : 216*G.card + (pp X \ sh L).card ≤ 81*X.card.choose 2 := by omega
  have d' : 8*G.card ≤ 3*X.card.choose 2 := by omega
  have u := Nat.mul_le_mul_left k d
  have t' := Nat.mul_le_mul_left (3*X.card.choose 2 - 8*G.card) hk
  rw [Nat.mul_one,Nat.mul_comm _ k,Nat.mul_sub_left_distrib] at t'
  have t'' := Nat.mul_le_mul_left k d'
  linarith only [t,b,d',u,t',t'',Nat.sub_add_cancel d',Nat.sub_add_cancel t'']

-- 降到至多七条边的非空子族均至少跨越边数加二个顶点的情形。
def Dense (G D : Fam V) :=
  D ⊆ G ∧ 0 < D.card ∧ D.card < 8 ∧ (vs D).card ≤ D.card + 1

structure MaxDense (G D : Fam V) : Prop where
  bad : Dense G D
  top : ∀ C, Dense G C → C.card ≤ D.card
  eight : ∀ C ⊆ G, C.card = 8 → 10 < (vs C).card

lemma MaxDense.inc (a : MaxDense G D) (s : E ⊆ G \ D) (ne : 0 < E.card)
    (hi : D.card + E.card ≤ 8) (lo : (vs E \ vs D).card ≤ E.card+1) :
    D.card + E.card < 8 ∧ E.card + 1 ≤ (vs E \ vs D).card := by
  have h := a.bad
  obtain ⟨sub,_,_,c⟩ := h
  have se := subU (s.trans sdiff_subset) sub
  have hc := card_union_of_disjoint ((minus sub).mono_right s).symm
  have he := card_sdiff_add_card_inter (vs E) (vs D)
  have hu := card_union_add_card_inter (vs E) (vs D)
  have h8 : D.card + E.card < 8 := by
    by_contra! hh
    have hm := a.eight _ se (by omega)
    rw [vu] at hm
    omega
  refine ⟨h8,?_⟩
  by_contra! k
  have t := a.top (E ∪ D) ⟨se,by omega,by omega,by rw [vu]; omega⟩
  omega

set_option maxHeartbeats 800000 in
lemma MaxDense.forest (a : MaxDense G D) (E : Fam V) (s : E ⊆ G \ D)
    (hit : ∀ e ∈ E, (e \ vs D).card ≤ 2) : E.card ≤ (vs E \ vs D).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h0 : E = ∅
    · simp [h0]
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h0
    let F := E.powerset.filter fun T => 0 < T.card ∧ D.card + T.card ≤ 8 ∧
      (vs T \ vs D).card ≤ T.card + 1
    have jd := a.bad.2.2.1
    have ex : F.Nonempty := by
      refine ⟨{e},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr he),?_⟩⟩
      rw [card_singleton,vone]
      exact ⟨by decide,by omega,hit e he⟩
    obtain ⟨T,hT,top⟩ := exists_max_image F Finset.card ex
    obtain ⟨ts,ne,hi,lo⟩ := mem_filter.mp hT
    have st := mem_powerset.mp ts
    obtain ⟨lt8,sz⟩ := a.inc (st.trans s) ne hi lo
    have step := splitSize st
    have recu := ih (E \ T) ⟨sdiff_subset,fun h => by have := card_le_card h; omega⟩
      (sdiff_subset.trans s) (fun f hf => hit f (mem_sdiff.mp hf).1)
    have dis : Disjoint (vs T \ vs D) (vs (E \ T) \ vs D) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨xt,xd⟩ := mem_sdiff.mp hx
      obtain ⟨f,hf,xf⟩ := mem_biUnion.mp (mem_sdiff.mp hx').1
      obtain ⟨fe,ft⟩ := mem_sdiff.mp hf
      have ci := card_insert_of_notMem ft
      have xi : x ∈ (f \ vs D) ∩ (vs T \ vs D) :=
        mem_inter.mpr ⟨mem_sdiff.mpr ⟨xf,xd⟩,mem_sdiff.mpr ⟨xt,xd⟩⟩
      have ht : insert f T ∈ F := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset fe st),by omega,by omega,?_⟩
        rw [vi,union_sdiff_distrib]
        have := card_pos.mpr (show ((f \ vs D) ∩ (vs T \ vs D)).Nonempty from ⟨x,xi⟩)
        have := card_union_add_card_inter (f \ vs D) (vs T \ vs D)
        have := hit f fe
        omega
      have := top _ ht
      omega
    have z := add_count (sdiff_subset_sdiff (vm st) (Subset.refl (vs D)))
      (sdiff_subset_sdiff (vm sdiff_subset) (Subset.refl _)) dis
    omega

set_option maxHeartbeats 800000 in
lemma increase {m n k u t : ℕ} (hk : 3 ≤ k) (h : m + 3 ≤ n) (he : t ≤ u + 7 + m)
    (ih : m.choose 2 + k*(8*u) ≤ k*(3*m.choose 2 + 16*m)) :
    n.choose 2 + k*(8*t) ≤ k*(3*n.choose 2 + 16*n) := by
  have step (r : ℕ) : (r+1).choose 2 = r + r.choose 2 := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
  have diff : m.choose 2 + 3*(m+1) ≤ n.choose 2 := by
    have hw : (m + 3).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 h
    rw [step,step,step] at hw
    omega
  have prod := Nat.mul_le_mul_left k diff
  have prod' := Nat.mul_le_mul_left k h
  have prod'' := Nat.mul_le_mul_left k he
  have small := Nat.mul_le_mul_right (m+1) hk
  linarith only [ih,prod,prod',prod'',small,diff,
    Nat.mul_le_mul_left (n.choose 2 - (m.choose 2 + 3*(m+1))) hk,
    Nat.sub_add_cancel diff,congrArg (fun x : ℕ => k*x) (Nat.sub_add_cancel diff)]

set_option maxHeartbeats 800000 in
lemma total_bound {n k : ℕ} (hk : 0 < k) (hn : n ≤ k^3)
    (G : Fam (Fin n)) (v : IsAdmissible G) (X : Finset (Fin n)) (w : vs G ⊆ X) :
    X.card.choose 2 + 4000*k*(8*G.card) ≤ 4000*k*(3*X.card.choose 2 + 16*X.card) := by
  induction G using Finset.strongInductionOn generalizing X with
  | _ G ih =>
    by_cases ex : ∃ D, Dense G D
    case neg =>
      have vg : Valid G := by
        refine ⟨v.1,?_⟩
        intro D h lo hi
        have b : D.card = 8 → 10 < (vs D).card := v.2 D h
        exact ⟨by
          by_contra! hu
          have lt : D.card < 8 := by omega
          exact ex ⟨D,h,lo,lt,by omega⟩,b⟩
      exact (valid_bound hk hn vg w).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    let F := G.powerset.filter (Dense G)
    have hx : F.Nonempty := by
      obtain ⟨D,d⟩ := ex
      exact ⟨D,mem_filter.mpr ⟨mem_powerset.mpr d.1,d⟩⟩
    obtain ⟨D,d,top⟩ := exists_max_image F Finset.card hx
    have bad := (mem_filter.mp d).2
    have a : MaxDense G D := ⟨bad,fun C hc =>
      top C (mem_filter.mpr ⟨mem_powerset.mpr hc.1,hc⟩),v.2⟩
    obtain ⟨ds,dp,du,_⟩ := bad
    have wx := (vm ds).trans w
    have sz : 3 ≤ (vs D).card := by
      obtain ⟨e,he⟩ := card_pos.mp dp
      have := card_le_card (ve he)
      rwa [v.1 _ (ds he)] at this
    let E := (G \ D).filter (fun e => 2 < (e \ vs D).card → False)
    let R := (G \ D) \ E
    have s : E ⊆ G \ D := filter_subset _ _
    have r : R ⊆ G \ D := sdiff_subset
    have r' := r.trans (sdiff_subset : G \ D ⊆ G)
    have cw : vs R ⊆ X \ vs D := by
      intro x hx
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
      have en := (mem_sdiff.mp he).2
      have hg := r he
      have h3 := v.1 _ (r' he)
      refine mem_sdiff.mpr ⟨w (ve (r' he) xe),fun xd => en (mem_filter.mpr ⟨hg,?_⟩)⟩
      have := card_pos.mpr (show (e ∩ vs D).Nonempty from ⟨x,mem_inter.mpr ⟨xe,xd⟩⟩)
      have := card_sdiff_add_card_inter e (vs D)
      omega
    have c1 := splitSize ds
    have c2 : E.card + R.card = (G \ D).card := splitSize s
    have c3 : (vs D).card + (X \ vs D).card = X.card := by
      rw [card_sdiff_of_subset wx]; have := card_le_card wx; omega
    have er := a.forest E s (fun e he => le_of_not_gt (mem_filter.mp he).2)
    have ew := er.trans (card_le_card (sdiff_subset_sdiff
      ((vm (s.trans sdiff_subset)).trans w) (Subset.refl (vs D))))
    have vr : IsAdmissible R :=
      ⟨fun e he => v.1 _ (r' he),fun T ht => v.2 T (ht.trans r')⟩
    have ih' := ih R ⟨r',fun h => by have := card_le_card h; omega⟩ vr _ cw
    exact increase (by omega) (by omega) (by omega) ih'

end
end Eight

theorem OMA.disproof : ¬ (type_of% @OMA.S_bes_eight_edge_finite_deficit.main) := by
  apply Eight.refute_of_bound (K := 4000)
  intro n k hk hn H hH
  simpa using Eight.total_bound hk hn H hH univ (subset_univ _)
