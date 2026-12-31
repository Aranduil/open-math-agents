import OMAStatements.S_mo_423313

open OMA.S_mo_423313 Finset Set Module
open scoped BigOperators
noncomputable section
namespace Obstruction

/- 在齐次坐标中，七个点必有非零线性关系，正负系数各至多三个。 -/
abbrev I := Fin 7
abbrev V := EuclideanSpace ℝ (Fin 4) × ℝ
abbrev D := V →L[ℝ] ℝ

open Filter Topology
open scoped Classical

lemma dim : finrank ℝ V = 5 := by simp [V, Module.finrank_prod]

def rel (x : I → V) : (I → ℝ) →ₗ[ℝ] V :=
  ∑ i, (LinearMap.proj i).smulRight (x i)

lemma rel_apply (x : I → V) (w : I → ℝ) : rel x w = ∑ i, w i • x i := by
  simp [rel, LinearMap.sum_apply]

def pos (w : I → ℝ) := univ.filter fun i => 0 < w i

set_option maxHeartbeats 1600000 in
lemma balanced (x : I → V) :
    ∃ w : I → ℝ, w ≠ 0 ∧ rel x w = 0 ∧ #(pos w) ≤ 3 ∧ #(pos (-w)) ≤ 3 := by
  let K := LinearMap.ker (rel x)
  have hd : 1 < finrank ℝ K := by
    have h := (rel x).finrank_range_add_finrank_ker
    have h' := (rel x).range.finrank_le
    rw [dim] at h'
    change 1 < finrank ℝ (rel x).ker
    rw [finrank_pi, Fintype.card_fin] at h
    omega
  have hconn := isConnected_compl_singleton_of_one_lt_rank
    (E := K) (by exact one_lt_rank_of_one_lt_finrank hd) 0
  let U : Set K := {w | 3 < #(pos w.val)}
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    have h : ∀ᶠ z : K in 𝓝 w, ∀ i ∈ (pos w.val : Set I), 0 < z.val i := by
      apply (eventually_all_finite (pos w.val).finite_toSet).mpr
      intro i hi
      exact (isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val : Continuous fun z : K => z.val i)).eventually_mem
        (mem_filter.mp hi).2
    filter_upwards [h] with z hz
    exact lt_of_lt_of_le (show 3 < #(pos w.val) from hw)
      (Finset.card_le_card (show pos w.val ⊆ pos z.val from
        fun i hi => mem_filter.mpr ⟨mem_univ _, hz i hi⟩))
  by_contra! h
  have cover : ∀ z : K, z ≠ 0 → z ∈ U ∨ -z ∈ U := by
    intro z hz
    by_cases hp : 3 < #(pos z.val)
    · exact .inl hp
    exact .inr (h z.val (fun e => hz (Subtype.ext e)) z.property (le_of_not_gt hp))
  obtain ⟨w, hw⟩ := hconn.nonempty
  obtain ⟨z, hz, hu⟩ : ∃ z : K, z ≠ 0 ∧ z ∈ U := by
    rcases cover w hw with a|a
    · exact ⟨w, hw, a⟩
    · exact ⟨-w, neg_ne_zero.mpr hw, a⟩
  obtain ⟨y, _, hy, hy'⟩ := hconn.isPreconnected U (Neg.neg ⁻¹' U)
    ho (ho.preimage continuous_neg) cover ⟨z, hz, hu⟩
      ⟨-z, neg_ne_zero.mpr hz, by simpa using hu⟩
  change 3 < #(pos y.val) at hy
  change 3 < #(pos (-y.val)) at hy'
  have he : Disjoint (pos y.val) (pos (-y.val)) := by
    simp [Finset.disjoint_left, pos]; intros; linarith
  have hle := card_le_univ (pos y.val ∪ pos (-y.val))
  rw [card_union_of_disjoint he, Fintype.card_fin] at hle
  omega

/- 用 Helly 定理选取中心点。逐个处理有限多个符号条件，每次保留足够大的子集。 -/
set_option maxHeartbeats 1600000 in
lemma center {α : Type} [Fintype α] (s : Finset α) (x : α → V) (k : ℕ)
    (hs : 6*k < #s) : ∃ z : V, ∀ f : D, 0 ≤ f z → k < #(s.filter fun i => 0 ≤ f (x i)) := by
  let T := s.powerset.filter (fun a => #a ≤ k)
  let F := fun a => convexHull ℝ (x '' (↑(s \ a) : Set α))
  have hh : (⋂ a ∈ T, F a).Nonempty := by
    apply Convex.helly_theorem' (fun a _ => convex_convexHull ℝ _)
    intro J hJ hn
    rw [dim] at hn
    have hu := card_biUnion_le_card_mul J id k (fun a ha => (mem_filter.mp (hJ ha)).2)
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp (show ¬ s ⊆ J.biUnion id from fun h =>
      hs.not_ge ((Finset.card_le_card h).trans (hu.trans (Nat.mul_le_mul_right k hn))))
    exact ⟨x i, Set.mem_biInter fun a ha => subset_convexHull ℝ _ ⟨i,
      mem_sdiff.mpr ⟨hi, fun h => hni (mem_biUnion.mpr ⟨a,ha,h⟩)⟩,rfl⟩⟩
  obtain ⟨z,hz⟩ := hh
  refine ⟨z, fun f hf => ?_⟩
  by_contra! h
  let a := s.filter fun i => 0 ≤ f (x i)
  have hm : a ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩
  have he : F a ⊆ {y | f y < 0} := by
    apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact lt_of_not_ge fun hi' => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hi'⟩)
    · exact convex_halfSpace_lt (f.toLinearMap.isLinear) _
  exact hf.not_gt (he (Set.mem_iInter₂.mp hz a hm))

set_option maxHeartbeats 1600000 in
lemma weak (s : Finset I) (hs : #s ≤ 5) (z : I → V) :
    ∃ (f : D) (u : V), 0 < f u ∧ ∀ i ∈ s, 0 ≤ f (z i) := by
  let A := V →ₗ[ℝ] ℝ
  let L : A →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun i => Module.Dual.eval ℝ V (z i)
  have hdim : finrank ℝ A = 5 := by unfold A; rw [finrank_linearMap_self, dim]
  have hne : ∃ f : A, f ≠ 0 ∧ ∀ i ∈ s, 0 ≤ f (z i) := by
    by_cases hk : L.ker = ⊥
    · have he := L.finrank_range_add_finrank_ker
      rw [hk, finrank_bot, add_zero, hdim] at he
      have hr : L.range = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [he, finrank_pi, Fintype.card_coe]
        have ht := L.range.finrank_le
        rw [he, finrank_pi, Fintype.card_coe] at ht
        omega)
      obtain ⟨f,hf⟩ := LinearMap.range_eq_top.mp hr (fun _ => 1)
      have h1 : ∀ i ∈ s, f (z i) = 1 := fun i hi => congrFun hf ⟨i,hi⟩
      refine ⟨f, ?_, fun i hi => (h1 i hi).symm ▸ zero_le_one⟩
      intro e
      have ht := L.range.finrank_le
      rw [he, finrank_pi, Fintype.card_coe] at ht
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #s)
      exact zero_ne_one ((show (0 : ℝ) = f (z i) by rw [e]; rfl).trans (h1 i hi))
    obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    exact ⟨f, hn, fun i hi => le_of_eq (congrFun (show L f = 0 from hf) ⟨i,hi⟩).symm⟩
  obtain ⟨f,hn,hh⟩ := hne
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  rcases hv.lt_or_gt with h|h
  · exact ⟨LinearMap.toContinuousLinearMap f, -v, by change 0 < f (-v); simpa using h,hh⟩
  exact ⟨LinearMap.toContinuousLinearMap f, v,h,hh⟩

abbrev Test := Finset I × (I → Bool)
def sign (t : Test) (i : I) : ℝ := if t.2 i then 1 else -1

variable {α : Type} [Fintype α]
abbrev Data (α : Type) := I → α → V
abbrev Box (α : Type) := I → Finset α

def Pass (t : Test) (B : Box α) (x : Data α) :=
  ∃ f : D, ∀ i ∈ t.1, ∀ j ∈ B i, 0 < sign t i * f (x i j)

omit [Fintype α] in
lemma pass_open (t : Test) (B : Box α) : IsOpen {x : Data α | Pass t B x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨f,hf⟩
  suffices ∀ᶠ y : Data α in 𝓝 x, ∀ i ∈ t.1, ∀ j ∈ B i, 0 < sign t i * f (y i j) from
    this.mono fun _ h => ⟨f,h⟩
  apply (eventually_all_finite t.1.finite_toSet).mpr
  intro i hi
  apply (eventually_all_finite (B i).finite_toSet).mpr
  intro j hj
  exact (isOpen_lt continuous_const
    (by fun_prop : Continuous fun y : Data α => sign t i * f (y i j))).eventually_mem (hf i hi j hj)

set_option maxHeartbeats 1600000 in
lemma step (t : Test) (ht : #t.1 ≤ 5) (B : Box α) (k : ℕ) (hB : ∀ i, 6*k < #(B i))
    (U : Set (Data α)) (ho : IsOpen U) (x : Data α) (hx : x ∈ U) :
    ∃ C : Box α, C ≤ B ∧ (∀ i, k < #(C i)) ∧ ∃ y ∈ U, Pass t C y := by
  choose z hz using fun i => center (B i) (fun j => sign t i • x i j) k (hB i)
  obtain ⟨f,u,hu,hf⟩ := weak t.1 ht z
  let C := fun i => if i ∈ t.1 then (B i).filter (fun j => 0 ≤ sign t i * f (x i j)) else B i
  refine ⟨C, fun i => ?_, fun i => ?_, ?_⟩
  · change C i ⊆ B i
    unfold C
    split
    · exact filter_subset _ _
    exact Finset.Subset.rfl
  · by_cases h : i ∈ t.1
    · simpa [C,h,smul_eq_mul] using hz i f (hf i h)
    · simpa [C,h] using (show k < #(B i) by specialize hB i; omega)
  let y : ℝ → Data α := fun r i j => x i j + (sign t i * r) • u
  have h0 : y 0 = x := by funext i j; simp [y]
  have hy : Continuous y := by unfold y; fun_prop
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ∈ U :=
    ((hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (ho.eventually_mem (h0.symm ▸ hx)))
  obtain ⟨r,hr,hr'⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨y r, hr, f, ?_⟩
  intro i hi j hj
  rw [show C i = _ from if_pos hi] at hj
  have hb := (mem_filter.mp hj).2
  change 0 < r at hr'
  dsimp [y]
  rw [map_add,map_smul,smul_eq_mul]
  unfold sign at *
  by_cases hh : t.2 i = true <;> simp [hh] at hb ⊢ <;> nlinarith

set_option maxHeartbeats 1600000 in
lemma refine_box (T : Finset Test) (ht : ∀ t ∈ T, #t.1 ≤ 5)
    (B : Box α) (k : ℕ) (hB : ∀ i, 6 ^ (#T)*k < #(B i))
    (U : Set (Data α)) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ C : Box α, C ≤ B ∧ (∀ i, k < #(C i)) ∧ ∃ y ∈ U, ∀ t ∈ T, Pass t C y := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    exact ⟨B, le_rfl, by simpa using hB, hu.choose,hu.choose_spec, by simp⟩
  | @insert t T h ih =>
    simp only [card_insert_of_notMem h,pow_succ,mul_assoc] at hB
    obtain ⟨C,hc,hc',x,hx,hp⟩ := ih (fun a ha => ht a (mem_insert_of_mem ha)) (6*k) hB
    let W := U ∩ ⋂ a ∈ T, {y | Pass a C y}
    have hw : IsOpen W := ho.inter (isOpen_biInter_finset fun a _ => pass_open a C)
    obtain ⟨E,he,he',y,hy,hy'⟩ := step t (ht t (mem_insert_self _ _)) C k hc' W hw x
      ⟨hx,Set.mem_biInter hp⟩
    refine ⟨E,he.trans hc,he',y,hy.1,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hy'
    obtain ⟨f,hf⟩ := (show Pass a C y from Set.mem_iInter₂.mp hy.2 a ha)
    exact ⟨f,fun i hi j hj => hf i hi j (he i hj)⟩

lemma finite_pred {β : Type} [Finite β] (P : β → Prop) : ∃ s : Finset β, ∀ x, x ∈ s ↔ P x :=
  ⟨(Set.finite_univ.subset (Set.subset_univ {x | P x})).toFinset, by simp⟩

def tests := (finite_pred (fun t : Test => #t.1 ≤ 5)).choose
lemma mem_tests (t : Test) : t ∈ tests ↔ #t.1 ≤ 5 :=
  (finite_pred (fun a : Test => #a.1 ≤ 5)).choose_spec t
def Good (B : Box α) (x : Data α) := ∀ t ∈ tests, Pass t B x
def pick (x : Data α) (u : I → α) : I → V := fun i => x i (u i)
def supp (w : I → ℝ) := univ.filter fun i => w i ≠ 0
@[simp] lemma mem_supp {w : I → ℝ} {i : I} : i ∈ supp w ↔ w i ≠ 0 := by simp [supp]

omit [Fintype α] in
set_option maxHeartbeats 1600000 in
lemma independent {B : Box α} {x : Data α} (h : Good B x)
    {a : I → V} (ha : ∀ i, a i ∈ convexHull ℝ (x i '' ↑(B i)))
    {w : I → ℝ} (hr : rel a w = 0) (hn : w ≠ 0) : 6 ≤ #(supp w) := by
  by_contra! he
  let t : Test := (supp w, fun i => decide (0 < w i))
  have ht : t ∈ tests := (mem_tests t).mpr (show #(supp w) ≤ 5 by omega)
  obtain ⟨f,hf⟩ := h t ht
  have hp : ∀ i, w i ≠ 0 → 0 < w i * f (a i) := by
    intro i hi
    have h1 : convexHull ℝ (x i '' ↑(B i)) ⊆ {p | 0 < (w i • f) p} := by
      apply convexHull_min
      · rintro _ ⟨j,hj,rfl⟩
        have hh := hf i (mem_supp.mpr hi) j hj
        change 0 < w i * f (x i j)
        rcases hi.lt_or_gt with hh'|hh'
        · exact mul_pos_of_neg_of_neg hh' (by simpa [sign,t,hh'.not_gt] using hh)
        · exact mul_pos hh' (by simpa [sign,t,hh'] using hh)
      exact convex_halfSpace_gt (w i • f).toLinearMap.isLinear 0
    exact h1 (ha i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi' := hp i hi
  have hz : 0 < ∑ j, w j * f (a j) := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,hi'⟩
    by_cases hj : w j = 0
    · simp [hj]
    exact (hp j hj).le
  have := congrArg f hr
  simp only [rel_apply,map_sum,map_smul,smul_eq_mul,map_zero] at this
  exact hz.ne this.symm

lemma six (a : I → V) (s : Finset I) (hs : #s = 6) :
    ∃ w, w ≠ 0 ∧ rel a w = 0 ∧ supp w ⊆ s := by
  let L : (I → ℝ) →ₗ[ℝ] V × (↥(sᶜ) → ℝ) :=
    (rel a).prod (LinearMap.pi fun i => LinearMap.proj i.val)
  have hf : finrank ℝ (V × (↥(sᶜ) → ℝ)) < finrank ℝ (I → ℝ) := by
    rw [Module.finrank_prod,dim,finrank_pi,finrank_pi,Fintype.card_coe,Finset.card_compl,hs]
    simp [I]
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hf)
  change L w = 0 at hw
  refine ⟨w,hn,congrArg Prod.fst hw,?_⟩
  intro i hi
  by_contra hn'
  exact mem_supp.mp hi (congrFun (congrArg Prod.snd hw) ⟨i,mem_compl.mpr hn'⟩)

/- 若每种选法的任意五个向量都线性无关，则逐点更换代表元时，六元关系的符号不变。 -/
omit [Fintype α] in
set_option maxHeartbeats 1600000 in
lemma sign_change {B : Box α} {x : Data α} (h : Good B x)
    (u v : I → α) (hu : ∀ i, u i ∈ B i) (hv : ∀ i, v i ∈ B i)
    (k : I) (hk : ∀ i, i ≠ k → u i = v i)
    (w : I → ℝ) (hw : rel (pick x u) w = 0) (hs : #(supp w) = 6) :
    ∃ d, rel (pick x v) d = 0 ∧ supp d = supp w ∧ ∀ i ∈ supp w, 0 < w i * d i := by
  have ha : ∀ i, pick x v i ∈ convexHull ℝ (x i '' ↑(B i)) :=
    fun i => subset_convexHull ℝ _ ⟨v i,hv i,rfl⟩
  obtain ⟨d,hn,hd,hsub⟩ := six (pick x v) _ hs
  have he := Finset.eq_of_subset_of_card_le hsub (hs.le.trans (independent h ha hd hn))
  by_cases hh : w k = 0
  · refine ⟨w,?_,rfl,fun i hi => mul_self_pos.mpr (mem_supp.mp hi)⟩
    rw [rel_apply] at hw ⊢
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hw
    by_cases e : i = k
    · simp [e,hh]
    simp [pick,hk i e]
  have hdk : d k ≠ 0 := mem_supp.mp (he.symm ▸ mem_supp.mpr hh)
  obtain ⟨b,hb,hbe,hbk⟩ : ∃ b, rel (pick x v) b = 0 ∧ supp b = supp w ∧ w k * b k > 0 := by
    rcases (mul_ne_zero hh hdk).lt_or_gt with e|e
    · exact ⟨-d,by rw [map_neg,hd,neg_zero],by simpa [supp] using he,by simpa⟩
    exact ⟨d,hd,he,e⟩
  refine ⟨b,hb,hbe,?_⟩
  intro j hj
  have hjw := mem_supp.mp hj
  have hjb := mem_supp.mp (show j ∈ supp b by rwa [hbe])
  by_contra! he'
  let r := -(w j / b j)
  have hr : 0 < r := by
    have : w j * b j < 0 := lt_of_le_of_ne he' (mul_ne_zero hjw hjb)
    rcases mul_neg_iff.mp this with e|e
    · exact neg_pos.mpr (div_neg_of_pos_of_neg e.1 e.2)
    exact neg_pos.mpr (div_neg_of_neg_of_pos e.1 e.2)
  let c := w + r • b
  have hc : c k ≠ 0 ∧ 0 ≤ w k / c k ∧ 0 ≤ r * b k / c k := by
    change w k + r * b k ≠ 0 ∧ 0 ≤ w k / (w k + r * b k) ∧ 0 ≤ r * b k / (w k + r * b k)
    rcases mul_pos_iff.mp hbk with e|e
    · have := e.1; have := e.2; exact ⟨by positivity,by positivity,by positivity⟩
    have e' := mul_neg_of_pos_of_neg hr e.2
    have e'' := add_neg e.1 e'
    exact ⟨e''.ne, (div_pos_of_neg_of_neg e.1 e'').le, (div_pos_of_neg_of_neg e' e'').le⟩
  let a := fun i => if i = k then (w k / c k) • pick x u k + (r * b k / c k) • pick x v k
    else pick x v i
  have haa : ∀ i, a i ∈ convexHull ℝ (x i '' ↑(B i)) := by
    intro i
    unfold a
    split
    · subst i
      exact convex_convexHull ℝ (x k '' ↑(B k)) (subset_convexHull ℝ (x k '' ↑(B k)) ⟨u k,hu k,rfl⟩)
        (ha k) hc.2.1 hc.2.2 (by rw [← add_div]; exact div_self hc.1)
    exact ha i
  have hrel : rel a c = 0 := by
    rw [rel_apply] at hw hb ⊢
    calc
      _ = ∑ i, (w i • pick x u i + r • b i • pick x v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold a
        split
        · subst i
          rw [smul_add,smul_smul,smul_smul, mul_div_cancel₀ _ hc.1, mul_div_cancel₀ _ hc.1, smul_smul]
        next hi => simp [c, add_smul, smul_smul, pick, hk i hi]
      _ = 0 := by rw [Finset.sum_add_distrib,← Finset.smul_sum,hw,hb,smul_zero,add_zero]
  have hjc : c j = 0 := by simp [c,r,hjb]
  have hss : supp c ⊆ (supp w).erase j := by
    intro i hi
    simp only [mem_erase,mem_supp] at *
    refine ⟨by rintro rfl; contradiction, ?_⟩
    intro e
    have eb : b i = 0 := by
      by_contra ne
      exact mem_supp.mp (hbe ▸ mem_supp.mpr ne) e
    exact hi (by simp [c,e,eb])
  have ht := (independent h haa hrel (fun e => hc.1 (congrFun e k))).trans (Finset.card_le_card hss)
  rw [card_erase_of_mem hj,hs] at ht
  omega

omit [Fintype α] in
set_option maxHeartbeats 1600000 in
lemma transfer {B : Box α} {x : Data α} (h : Good B x)
    (u v : I → α) (hu : ∀ i, u i ∈ B i) (hv : ∀ i, v i ∈ B i)
    (w : I → ℝ) (hw : rel (pick x u) w = 0) (hs : #(supp w) = 6) :
    ∃ d, rel (pick x v) d = 0 ∧ pos d = pos w ∧ pos (-d) = pos (-w) := by
  suffices ∀ s : Finset I, ∃ z : I → α, (∀ i, z i ∈ B i) ∧ (∀ i ∈ s, z i = v i) ∧
      ∃ d, rel (pick x z) d = 0 ∧ supp d = supp w ∧ pos d = pos w ∧ pos (-d) = pos (-w) by
    obtain ⟨z,_,hz,d,hd,_,hp,hm⟩ := this univ
    rw [show z = v from funext (fun i => hz i (mem_univ _))] at hd
    exact ⟨d,hd,hp,hm⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨u,hu,by simp,w,hw,rfl,rfl,rfl⟩
  | @insert k s _ ih =>
    obtain ⟨z,hz,he,d,hd,hd',hp,hm⟩ := ih
    let z' := Function.update z k (v k)
    have hz' : ∀ i, z' i ∈ B i := by
      intro i
      by_cases e : i = k
      · simpa [e,z'] using hv k
      simpa [z',e] using hz i
    obtain ⟨b,hb,hsb,hsg⟩ := sign_change h z z' hz hz' k
      (fun i hi => by simp [z',hi]) d hd ((congrArg Finset.card hd').trans hs)
    refine ⟨z',hz',?_,b,hb,hsb.trans hd',?_,?_⟩
    · intro i hi
      by_cases e : i = k
      · simp [z',e]
      simpa [z',e] using he i ((mem_insert.mp hi).resolve_left e)
    all_goals
      first | rw [← hp] | rw [← hm]
    all_goals
      ext i
      by_cases e : d i = 0
      · have eb : b i = 0 := by
          by_contra hn
          exact mem_supp.mp (hsb ▸ mem_supp.mpr hn) e
        simp [pos,eb,e]
      rcases mul_pos_iff.mp (hsg i (mem_supp.mpr e)) with a|a <;> simp [pos] <;> grind

def factor : ℕ := 6 ^ (Finset.card tests)

def Rich {n : ℕ} (K : Set (Finset (Fin n))) (p : I → α → Fin n) (k : ℕ) :=
  ∀ B : Box α, (∀ i, k < #(B i)) → ∀ s : Finset I, #s = 3 →
    ∃ u : I → α, (∀ i, u i ∈ B i) ∧ s.image (fun i => p i (u i)) ∈ K

def Apart {n : ℕ} (K : Set (Finset (Fin n))) (p : I → α → Fin n) (x : Data α) :=
  ∀ (a b : Finset I) (u : I → α), Disjoint a b →
    a.image (fun i => p i (u i)) ∈ K → b.image (fun i => p i (u i)) ∈ K →
    ∃ f : D, (∀ i ∈ a, 0 < f (x i (u i))) ∧ ∀ i ∈ b, f (x i (u i)) < 0

lemma apart_open {n : ℕ} (K : Set (Finset (Fin n))) (p : I → α → Fin n) :
    IsOpen {x | Apart K p x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change ∀ᶠ y in 𝓝 x, Apart K p y
  unfold Apart
  simp only [Filter.eventually_all]
  intro a b u h h1 h2
  obtain ⟨f,hf,hf'⟩ := hx a b u h h1 h2
  have hp : ∀ᶠ y in 𝓝 x, ∀ i ∈ a, 0 < f (y i (u i)) := by
    simp only [Filter.eventually_all]
    intro i hi
    exact (isOpen_lt continuous_const
      (by fun_prop : Continuous fun y : Data α => f (y i (u i)))).eventually_mem (hf i hi)
  have hm : ∀ᶠ y in 𝓝 x, ∀ i ∈ b, f (y i (u i)) < 0 := by
    simp only [Filter.eventually_all]
    intro i hi
    exact (isOpen_lt (by fun_prop : Continuous fun y : Data α => f (y i (u i)))
      continuous_const).eventually_mem (hf' i hi)
  exact (hp.and hm).mono fun _ ht => ⟨f,ht⟩

set_option maxHeartbeats 1600000 in
theorem no_apart {n k : ℕ} {K : Set (Finset (Fin n))} {p : I → α → Fin n}
    (hk : factor * k < Fintype.card α) (rich : Rich K p k) (x : Data α) (hx : Apart K p x) :
    False := by
  obtain ⟨B,_,hb,y,hy,hh⟩ := refine_box tests (fun t ht => (mem_tests t).mp ht)
    (fun _ => (univ : Finset α)) k (fun _ => by rw [card_univ]; exact hk) _
      (apart_open K p) ⟨x,hx⟩
  choose u hu using fun i => Finset.card_pos.mp (Nat.zero_lt_of_lt (hb i))
  obtain ⟨w,hn,hw,hp,hm⟩ := balanced (pick y u)
  have hh' := independent (B := B) (x := y) hh (a := pick y u)
    (fun i => subset_convexHull ℝ _ ⟨u i,hu i,rfl⟩) hw hn
  have he : supp w = pos w ∪ pos (-w) := by
    ext i
    simp [pos]; grind
  have hdis : Disjoint (pos w) (pos (-w)) := by
    simp [Finset.disjoint_left,pos]; intros; linarith
  have hcard := congrArg Finset.card he
  rw [card_union_of_disjoint hdis] at hcard
  obtain ⟨a,ha,ha'⟩ := rich B hb (pos w) (by omega)
  obtain ⟨b,hb',hb''⟩ := rich B hb (pos (-w)) (by omega)
  let v := fun i => if i ∈ pos w then a i else b i
  have hv : ∀ i, v i ∈ B i := fun i => by unfold v; split <;> [exact ha i;exact hb' i]
  have h1 : (pos w).image (fun i => p i (v i)) ∈ K := by
    rw [Finset.image_congr (g := fun i => p i (a i)) (fun i hi => by simp [v,show i ∈ pos w from hi])]
    exact ha'
  have h2 : (pos (-w)).image (fun i => p i (v i)) ∈ K := by
    rw [Finset.image_congr (g := fun i => p i (b i))
      (fun i hi => by simp [v,Finset.disjoint_right.mp hdis hi])]
    exact hb''
  obtain ⟨f,hf,hf'⟩ := hy _ _ v hdis h1 h2
  obtain ⟨d,hd,h1',h2'⟩ := transfer hh u v hu hv w hw (by omega)
  rw [← h1'] at hf
  rw [← h2'] at hf'
  have hpos : ∀ i, d i ≠ 0 → 0 < d i * f (pick y v i) := by
    intro i hi
    rcases hi.lt_or_gt with e|e
    · exact mul_pos_of_neg_of_neg e (hf' i (by simp [pos,e]))
    exact mul_pos e (hf i (by simp [pos,e]))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < #(pos d) by rw [h1'];omega)
  have hi' : 0 < d i := (mem_filter.mp hi).2
  have hz : 0 < ∑ j, d j * f (pick y v j) := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,hpos i hi'.ne'⟩
    by_cases hj : d j = 0
    · simp [hj]
    exact (hpos j hj).le
  have := congrArg f hd
  simp only [rel_apply,map_sum,map_smul,smul_eq_mul,map_zero] at this
  exact hz.ne this.symm

set_option maxHeartbeats 1600000 in
theorem obstruction {n k : ℕ} {K : Set (Finset (Fin n))} {p : I → α → Fin n}
    (hk : factor * k < Fintype.card α) (rich : Rich K p k)
    (inj : ∀ i j a b, p i a = p j b → i = j)
    (v : Fin n → EuclideanSpace ℝ (Fin 4)) (he : IsLinearEmbedding K v) : False := by
  apply no_apart hk rich (fun i j => (v (p i j),1))
  intro a b u hd ha hb
  let q := fun i => p i (u i)
  have heq := he.2 _ ha _ hb
  have hdis : Disjoint (a.image q) (b.image q) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hz'
    exact Finset.disjoint_left.mp hd hi (inj j i _ _ he' ▸ hj)
  change convexHull ℝ (v '' ↑(a.image q)) ∩ convexHull ℝ (v '' ↑(b.image q)) =
    convexHull ℝ (v '' ↑(a.image q ∩ b.image q)) at heq
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdis,coe_empty,Set.image_empty,convexHull_empty] at heq
  obtain ⟨f,r,s,hn,hrs,hp⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (((a.image q).finite_toSet.image v).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) (((b.image q).finite_toSet.image v).isCompact_convexHull ℝ).isClosed
    (Set.disjoint_iff_inter_eq_empty.mpr heq)
  refine ⟨r • ContinuousLinearMap.snd ℝ _ _ - f.comp (ContinuousLinearMap.fst ℝ _ _),?_,?_⟩
  · intro i hi
    have h := hn _ (subset_convexHull ℝ _ ⟨q i,Finset.mem_image_of_mem _ hi,rfl⟩)
    change 0 < r * 1 - f (v (q i))
    linarith
  intro i hi
  have h := hp _ (subset_convexHull ℝ _ ⟨q i,Finset.mem_image_of_mem _ hi,rfl⟩)
  change r * 1 - f (v (q i)) < 0
  linarith

/- 贪心选择稀疏三角形族。每个大直积都含有指定颜色的三角形，且任意两个三角形至多共用一个顶点。 -/
section Greedy
variable {R A : Type} [Fintype A] [DecidableEq A]
def missed (T : Finset R) (E : R → Finset A) (H : Finset A) : Finset R :=
  T.filter fun r => Disjoint H (E r)

set_option maxHeartbeats 1600000 in
lemma greedy (T : Finset R) (E : R → Finset A) (bad : A → Finset A)
    (D m : ℕ) (hd : 0 < D) (ha : 0 < Fintype.card A)
    (hgood : ∀ H : Finset A, #H < m → ∀ r ∈ T,
        Fintype.card A ≤ D * #(E r \ H.biUnion bad)) :
    ∀ i ≤ m, ∃ H : Finset A, #H ≤ i ∧
        (∀ a ∈ H, ∀ b ∈ H, a ≠ b → b ∉ bad a ∨ a ∉ bad b) ∧
        D ^ i * #(missed T E H) ≤ (D-1)^i * #T := by
  intro i hi
  induction i with
  | zero =>
    exact ⟨∅,by simp,by simp,by simp [missed]⟩
  | succ i ih =>
    obtain ⟨H,hc,hl,hi'⟩ := ih (by omega)
    let M := missed T E H
    by_cases hm : #M = 0
    · exact ⟨H,by omega,hl,by rw [show #(missed T E H) = 0 from hm,mul_zero];omega⟩
    let N := fun r => E r \ H.biUnion bad
    let g := fun a => M.filter fun r => a ∈ N r
    have hg : ∃ a, #M ≤ D * #(g a) := by
      by_contra! h
      have ha' : (univ : Finset A).Nonempty := Finset.card_pos.mp (by simpa using ha)
      have hs := Finset.sum_lt_sum_of_nonempty ha' (fun a _ => h a)
      have he : ∑ a, #(g a) = ∑ r ∈ M, #(N r) := by
        simp only [g,Finset.card_filter]
        rw [Finset.sum_comm]
        simp
      rw [← Finset.mul_sum,he,Finset.sum_const,card_univ,smul_eq_mul] at hs
      have hh := Finset.sum_le_sum (s := M) (fun r hr =>
        hgood H (by omega) r (mem_filter.mp hr).1)
      rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum,mul_comm] at hh
      exact hs.not_ge hh
    obtain ⟨a,ha'⟩ := hg
    have han : a ∉ H.biUnion bad := by
      obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < #(g a) by
        by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at ha';omega)
      exact (mem_sdiff.mp (mem_filter.mp hr).2).2
    refine ⟨insert a H,(card_insert_le _ _).trans (by omega),?_,?_⟩
    · intro b hb c hc' hne
      rcases mem_insert.mp hb with eb | hbb
      · subst b
        exact .inr (fun h => han (mem_biUnion.mpr ⟨c,(mem_insert.mp hc').resolve_left (Ne.symm hne),h⟩))
      rcases mem_insert.mp hc' with ec | hcc
      · subst c
        exact .inl (fun h => han (mem_biUnion.mpr ⟨b,hbb,h⟩))
      exact hl b hbb c hcc hne
    have hsub : missed T E (insert a H) ⊆ M \ g a := by
      intro r hr
      obtain ⟨hr,hdr⟩ := mem_filter.mp hr
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr, hdr.mono_left (Finset.subset_insert _ _)⟩,
        fun hh => Finset.disjoint_left.mp hdr (mem_insert_self _ _) (mem_sdiff.mp (mem_filter.mp hh).2).1⟩
    have hle := Finset.card_le_card hsub
    have hg' : g a ⊆ M := filter_subset _ _
    rw [card_sdiff_of_subset hg'] at hle
    have hc' := Finset.card_le_card hg'
    have hlt : D * #(missed T E (insert a H)) ≤ (D-1) * #M := by
      rw [Nat.sub_mul,one_mul,Nat.le_sub_iff_add_le (by simpa using Nat.mul_le_mul_right (#M) hd)]
      nlinarith [Nat.mul_le_mul_left D (show #(missed T E (insert a H)) + #(g a) ≤ #M by omega)]
    rw [pow_succ,pow_succ,mul_assoc]
    apply (Nat.mul_le_mul_left _ hlt).trans
    calc
      _ = (D-1) * (D ^ i * #(missed T E H)) := by unfold M;ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hi').trans (by exact le_of_eq (by ring))

end Greedy

lemma halves (d : ℕ) (hd : 0 < d) : 2 * (d-1)^d ≤ d^d := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h := (Commute.one_right a).pow_add_mul_le_add_pow_of_sq_nonneg
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (a+1)
  simp only [Nat.cast_id,Nat.add_sub_cancel,mul_one] at h
  change 2 * a ^ (a+1) ≤ (a+1)^(a+1)
  exact le_trans (by rw [pow_succ' a a]; nlinarith [Nat.zero_le (a^a)]) h

abbrev Row (n : ℕ) := Finset I × (I → Fin n)
abbrev Task (n : ℕ) := Finset I × Box (Fin n)

def choices {n : ℕ} (r : Task n) : Finset (Row n) :=
  ({r.1} : Finset (Finset I)) ×ˢ Fintype.piFinset r.2

def clashes {n : ℕ} (a : Row n) : Finset (Row n) :=
  univ.filter fun b => ∃ i j, i ≠ j ∧ a.2 i = b.2 i ∧ a.2 j = b.2 j

set_option maxHeartbeats 1600000 in
lemma clashes_bound {n : ℕ} (a : Row n) : #(clashes a) ≤ 49 * (128 * n^5) := by
  let Q := (univ : Finset (I × I)).filter fun p => p.1 ≠ p.2
  let F (p : I × I) := (univ : Finset (Finset I)) ×ˢ
    Fintype.piFinset (fun i : I => if i ∈ ({p.1,p.2} : Finset I) then {a.2 i} else (univ : Finset (Fin n)))
  have h : clashes a ⊆ Q.biUnion F := by
    intro b hb
    obtain ⟨i,j,hij,hi,hj⟩ := (mem_filter.mp hb).2
    refine mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,
      mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr ?_⟩⟩
    intro l
    simp
    grind
  refine (Finset.card_le_card h).trans ((card_biUnion_le_card_mul Q F (128*n^5) ?_).trans
    (Nat.mul_le_mul_right _ ((card_le_univ Q).trans (by simp [I]))))
  intro p hp
  have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2
  have he : Fintype.card (Finset I) = 128 := by simp [I]
  let s : Finset I := {p.1,p.2}
  have hc : #s = 2 := by simp [s,hne]
  unfold F
  rw [card_product,card_univ,he,Fintype.card_piFinset]
  apply Nat.mul_le_mul_left
  calc
    _ = ∏ i : I, (if i ∉ s then n else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [show ({p.1,p.2} : Finset I) = s from rfl,hi]
    _ = n ^ 5 := by
      rw [← Finset.prod_filter,Finset.prod_const,← Finset.sdiff_eq_filter,
        card_sdiff_of_subset (subset_univ s),hc]
      simp [I]
    _ ≤ n ^ 5 := le_rfl

def RowsOK {n : ℕ} (H : Finset (Row n)) :=
  ∀ a ∈ H, ∀ b ∈ H, a ≠ b → ∀ i j, a.2 i = b.2 i → a.2 j = b.2 j → i = j

set_option maxHeartbeats 1600000 in
theorem sparse (c : ℕ) (hc : 0 < c) :
    ∃ n k : ℕ, c*k < n ∧ ∃ H : Finset (Row n), RowsOK H ∧
      ∀ B : Box (Fin n), (∀ i, k < #(B i)) → ∀ s : Finset I,
        ∃ u : I → Fin n, (∀ i, u i ∈ B i) ∧ (s,u) ∈ H := by
  let d := 256 * c^7
  let k := 2 * d * 15 * c * 49 * 128 * c^5
  let n := c*k
  let m := d * (15*n)
  have hd : 1 < d := by unfold d; have := Nat.one_le_pow 7 c hc;omega
  have hk : 0 < k := by unfold k;positivity
  have hn : 0 < n := by unfold n;positivity
  let T := (univ : Finset (Task n)).filter fun r => ∀ i, k ≤ #(r.2 i)
  have hA : Fintype.card (Row n) = 128 * n^7 := by simp [Row,I]
  have hu : ∀ H : Finset (Row n), #H < m → ∀ r ∈ T,
      Fintype.card (Row n) ≤ d * #(choices r \ H.biUnion clashes) := by
    intro H hH r hr
    have hsm : 2 * #(H.biUnion clashes) ≤ k^7 := by
      refine le_trans (Nat.mul_le_mul_left 2 ((card_biUnion_le_card_mul H clashes
        (49*(128*n^5)) (fun a _ => clashes_bound a)).trans (Nat.mul_le_mul_right _ hH.le))) ?_
      change 2 * (d * (15 * (c*k)) * (49 * (128 * (c*k)^5))) ≤ k^7
      calc
        _ = (2 * d * 15 * c * 49 * 128 * c^5) * k^6 := by ring
        _ = k^7 := by rw [pow_succ' k 6]
        _ ≤ k^7 := le_rfl
    have hbig : k^7 ≤ #(choices r) := by
      unfold choices
      rw [card_product,Finset.card_singleton,one_mul,Fintype.card_piFinset]
      have he : k^7 = ∏ _ : I, k := by simp [I]
      rw [he]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (mem_filter.mp hr).2 i)
    have hcut := card_sdiff_add_card_inter (choices r) (H.biUnion clashes)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := choices r) (s₂ := H.biUnion clashes))
    have hlarge : k^7 ≤ 2 * #(choices r \ H.biUnion clashes) := by omega
    rw [hA]
    refine le_trans (show 128*n^7 = 128*c^7*k^7 by unfold n;ring).le ?_
    exact (Nat.mul_le_mul_left (128*c^7) hlarge).trans (by unfold d; exact le_of_eq (by ring))
  obtain ⟨H,_,hcl,hnum⟩ := greedy T choices clashes d m (by omega)
    (by rw [hA];positivity) hu m le_rfl
  have hzero : #(missed T choices H) = 0 := by
    have ht : #T < 2 ^ (15*n) := by
      refine lt_of_le_of_lt (card_le_univ T) ?_
      simp only [Task,Box,Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,I,Fintype.card_fin]
      rw [← pow_mul,← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have hl : (d - 1)^m * #T < d^m := by
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht (pow_pos (show 0 < d-1 by omega) m)) ?_
      unfold m
      rw [pow_mul (d-1) d (15*n),pow_mul d d (15*n),← mul_pow,mul_comm ((d-1)^d)]
      exact Nat.pow_le_pow_left (halves d (by omega)) _
    by_contra hne
    exact hl.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)).trans hnum)
  refine ⟨n,k-1,by unfold n;exact Nat.mul_lt_mul_of_pos_left (by omega) hc,H,?_,?_⟩
  · intro a ha b hb hne i j hi hj
    by_contra hij
    rcases hcl a ha b hb hne with h|h
    · exact h (mem_filter.mpr ⟨mem_univ _,i,j,hij,hi,hj⟩)
    exact h (mem_filter.mpr ⟨mem_univ _,i,j,hij,hi.symm,hj.symm⟩)
  intro B hB s
  have hr : (s,B) ∈ T := mem_filter.mpr ⟨mem_univ _,fun i => by dsimp; specialize hB i;omega⟩
  have hh : ¬Disjoint H (choices (n := n) (s,B)) := fun h =>
    (card_pos.mpr (show (missed T choices H).Nonempty from
      ⟨(s,B),mem_filter.mpr ⟨hr,h⟩⟩)).ne' hzero
  obtain ⟨⟨t,u⟩,ht,he⟩ := Finset.not_disjoint_iff.mp hh
  have heq : t = s := mem_singleton.mp (mem_product.mp he).1
  exact ⟨u,Fintype.mem_piFinset.mp (mem_product.mp he).2,heq ▸ ht⟩

def Triangles {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  (∀ a ∈ F, #a = 3) ∧
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ i ∈ a, ∀ j ∈ a, i ∈ b → j ∈ b → i = j

def Blocks {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  ∀ {n : ℕ} (e : Fin m ↪ Fin n) (K : Set (Finset (Fin n))),
    (∀ a ∈ F, a.image e ∈ K) →
    ∀ v : Fin n → EuclideanSpace ℝ (Fin 4), ¬ IsLinearEmbedding K v

set_option maxHeartbeats 1600000 in
theorem triangle_obstruction : ∃ m, ∃ F : Finset (Finset (Fin m)), Triangles F ∧ Blocks F := by
  obtain ⟨n,k,hk,H,hH,hh⟩ := sparse factor (by unfold factor; positivity)
  let m := Fintype.card (I × Fin n)
  let p : I × Fin n ≃ Fin m := Fintype.equivFin _
  let verts := fun a : Row n => a.1.image (fun i => p (i,a.2 i))
  let F := (H.filter fun a => #a.1 = 3).image verts
  refine ⟨m,F,⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    unfold verts
    rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst (p.injective h))]
    exact (mem_filter.mp hr).2
  · intro a ha b hb hne i hi j hj hi' hj'
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hj
    have eq : ∀ z, p (z,r.2 z) ∈ verts t → r.2 z = t.2 z := by
      intro z hz
      obtain ⟨q,_,he⟩ := Finset.mem_image.mp hz
      have hpair := p.injective he
      change (q,t.2 q) = (z,r.2 z) at hpair
      obtain ⟨rfl,he'⟩ := Prod.mk.inj hpair
      exact he'.symm
    have hxy := hH r (mem_filter.mp hr).1 t (mem_filter.mp ht).1
      (fun e => hne (congrArg verts e)) x y (eq x hi') (eq y hj')
    exact congrArg (fun i => p (i,r.2 i)) hxy
  · intro N e K he v
    refine obstruction (k := k) (p := fun i a => e (p (i,a))) (by simpa using hk) ?_
      (fun i j a b h => congrArg Prod.fst (p.injective (e.injective h))) v
    intro B hB s hs
    obtain ⟨u,hu,hu'⟩ := hh B hB s
    refine ⟨u,hu,?_⟩
    have h := he (verts (s,u)) (Finset.mem_image.mpr
      ⟨(s,u),mem_filter.mpr ⟨hu',hs⟩,rfl⟩)
    rw [show verts (s,u) = s.image (fun i => p (i,u i)) from rfl,Finset.image_image] at h
    exact h

def ExtendsInSphere : Prop :=
  ∀ {m : ℕ} (F : Finset (Finset (Fin m))), Triangles F →
    ∃ n, ∃ e : Fin m ↪ Fin n, ∃ K : Set (Finset (Fin n)),
      IsSimplicialComplex K ∧
      Nonempty (realization K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ∀ a ∈ F, a.image e ∈ K

theorem reduction (hs : ExtendsInSphere) : ¬ (type_of% @OMA.S_mo_423313.main) := by
  intro h
  obtain ⟨_,F,hF,hb⟩ := triangle_obstruction
  obtain ⟨n,e,K,hK,ht,he⟩ := hs F hF
  obtain ⟨v,hv⟩ := h 3 n K hK ht
  exact hb e K he v hv


end Obstruction

namespace Atlas
open Set Function
open scoped Classical
variable {A : Type}
/- 为处理锥和粘合，面族在这里包含空面。R K 由非负权重向量组成，其非零坐标集是 K 的面。 -/
abbrev Family (A : Type) := Set (Set A)
abbrev W (A : Type) := A → ℝ
def Down (K : Family A) := ∀ ⦃s t⦄, s ∈ K → t ⊆ s → t ∈ K
def R (K : Family A) : Set (W A) := {x | 0 ≤ x ∧ support x ∈ K}
variable {K L M N B C D : Family A} {f g p q : W A → W A}

lemma closedR [Fintype A] (h : Down K) : IsClosed (R K) := by
  have e : R K = Set.Ici (0 : W A) ∩ ⋃ s ∈ K, ⋂ i ∈ sᶜ, {x : W A | x i = 0} := by
    ext x
    simp only [R, mem_ofPred_eq,mem_inter_iff,Set.mem_Ici,mem_iUnion,mem_iInter,mem_compl_iff]
    exact and_congr_right fun _ => ⟨fun hx => ⟨_,hx,fun i hi => not_ne_iff.mp hi⟩,
      fun ⟨_,hs,he⟩ => h hs fun i hi => by by_contra hn; exact hi (he i hn)⟩
  rw [e]
  exact isClosed_Ici.inter ((Set.toFinite K).isClosed_biUnion fun s _ =>
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

lemma scaleR {x : W A} {r : ℝ} (hx : x ∈ R K) (hr : 0 < r) : r • x ∈ R K := by
  refine ⟨smul_nonneg hr.le hx.1,?_⟩
  rw [show support (r • x) = support x by ext; simp [hr.ne']] ; exact hx.2

/- Dir 记录一个方向的连续齐次映射和左逆。Rel 还要求双向映射在指定子复形上逐点固定。 -/
structure Dir (K L : Family A) (f g : W A → W A) : Prop where
  down : Down K
  map : MapsTo f (R K) (R L)
  cont : ContinuousOn f (R K)
  hom : ∀ ⦃x⦄, x ∈ R K → ∀ ⦃r : ℝ⦄, 0 < r → f (r • x) = r • f x
  inv : LeftInvOn g f (R K)

def Fix (K B : Family A) (f : W A → W A) :=
  ∀ ⦃x⦄, x ∈ R K → support x ∈ B → f x = x

def Rel (K L B : Family A) : Prop :=
  ∃ f g, Dir K L f g ∧ Dir L K g f ∧ Fix K B f ∧ Fix L B g

lemma Rel.down (h : Rel K L B) : Down K := by
  obtain ⟨_,_,h,_⟩ := h
  exact h.down

lemma Rel.symm (h : Rel K L B) : Rel L K B := by
  obtain ⟨f,g,a,b,c,d⟩ := h
  exact ⟨g,f,b,a,d,c⟩

lemma Rel.refl (h : Down K) (B : Family A) : Rel K K B :=
  have a : Dir K K id id := ⟨h,mapsTo_id _,continuousOn_id,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  ⟨id,id,a,a,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

lemma Rel.weaken (h : Rel K L B) (a : ∀ s ∈ K, s ∈ D → s ∈ B)
    (b : ∀ s ∈ L, s ∈ D → s ∈ B) : Rel K L D := by
  obtain ⟨f,g,h,k,u,v⟩ := h
  exact ⟨f,g,h,k,fun _ hx hs => u hx (a _ hx.2 hs),fun _ hx hs => v hx (b _ hx.2 hs)⟩

lemma Dir.comp (a : Dir K L f g) (b : Dir L M p q) : Dir K M (p ∘ f) (g ∘ q) :=
  ⟨a.down,b.map.comp a.map,b.cont.comp a.cont a.map,
    fun _ hx _ hr => by simp only [comp_apply,a.hom hx hr,b.hom (a.map hx) hr],
    fun _ hx => by simp only [comp_apply,b.inv (a.map hx),a.inv hx]⟩

lemma Rel.trans (a : Rel K L B) (b : Rel L M B) : Rel K M B := by
  obtain ⟨f,g,a,a',u,v⟩ := a
  obtain ⟨p,q,b,b',w,z⟩ := b
  refine ⟨_,_,a.comp b,b'.comp a',?_,?_⟩
  · intro x hx hs
    have hl := a.map hx
    rw [u hx hs] at hl
    exact (congrArg p (u hx hs)).trans (w hl hs)
  intro x hx hs
  have hl := b'.map hx
  rw [z hx hs] at hl
  exact (congrArg g (z hx hs)).trans (v hl hs)

def glue (K : Family A) (f p : W A → W A) (x : W A) := if x ∈ R K then f x else p x
lemma gl {x : W A} (hx : x ∈ R K) : glue K f p x = f x := if_pos hx
lemma gr (a : Fix K B f) (b : Fix M C p) (h : ∀ s ∈ K, s ∈ M → s ∈ B ∧ s ∈ C)
    {x : W A} (hx : x ∈ R M) : glue K f p x = p x := by
  by_cases hk : x ∈ R K
  · obtain ⟨u,v⟩ := h _ hk.2 hx.2
    exact (gl hk).trans ((a hk u).trans (b hx v).symm)
  exact if_neg hk

lemma Dir.union [Fintype A] {u v : W A → W A} (a : Dir K L f g) (b : Dir M N p q)
    (e : EqOn u f (R K)) (e' : EqOn v g (R L)) (d : EqOn u p (R M)) (d' : EqOn v q (R N)) :
    Dir (K ∪ M) (L ∪ N) u v := by
  have eq (S T : Family A) : R (S ∪ T) = R S ∪ R T := by
    ext; simp [R,and_or_left]
  constructor
  · intro s t hs ht
    exact Or.imp (fun h => a.down h ht) (fun h => b.down h ht) hs
  · rw [eq,eq]
    rintro x (hx|hx)
    · rw [e hx]; exact .inl (a.map hx)
    rw [d hx]; exact .inr (b.map hx)
  · rw [eq]
    exact (a.cont.congr e).union_of_isClosed (b.cont.congr d) (closedR a.down) (closedR b.down)
  · rw [eq]
    rintro x (hx|hx) r hr
    · rw [e (scaleR hx hr),e hx,a.hom hx hr]
    rw [d (scaleR hx hr),d hx,b.hom hx hr]
  · rw [eq]
    rintro x (hx|hx)
    · rw [e hx,e' (a.map hx),a.inv hx]
    rw [d hx,d' (b.map hx),b.inv hx]

lemma Rel.union [Fintype A] (a : Rel K L B) (b : Rel M N C)
    (h : ∀ s ∈ K, s ∈ M → s ∈ B ∧ s ∈ C) (i : ∀ s ∈ L, s ∈ N → s ∈ B ∧ s ∈ C)
    (j : ∀ s ∈ K ∪ L, s ∈ D → s ∈ B) (k : ∀ s ∈ M ∪ N, s ∈ D → s ∈ C) :
    Rel (K ∪ M) (L ∪ N) D := by
  obtain ⟨f,g,a,a',u,v⟩ := a
  obtain ⟨p,q,b,b',w,z⟩ := b
  have e : EqOn (glue K f p) f (R K) := fun _ hx => gl hx
  have e' : EqOn (glue L g q) g (R L) := fun _ hx => gl hx
  have d : EqOn (glue K f p) p (R M) := fun _ hx => gr u w h hx
  have d' : EqOn (glue L g q) q (R N) := fun _ hx => gr v z i hx
  refine ⟨_,_,a.union b e e' d d',a'.union b' e' e d' d,?_,?_⟩
  · rintro x ⟨hx,ha|ha⟩ hs
    · exact (e ⟨hx,ha⟩).trans (u ⟨hx,ha⟩ (j _ (.inl ha) hs))
    exact (d ⟨hx,ha⟩).trans (w ⟨hx,ha⟩ (k _ (.inl ha) hs))
  rintro x ⟨hx,ha|ha⟩ hs
  · exact (e' ⟨hx,ha⟩).trans (v ⟨hx,ha⟩ (j _ (.inr ha) hs))
  exact (d' ⟨hx,ha⟩).trans (z ⟨hx,ha⟩ (k _ (.inr ha) hs))

def On (K : Family A) (S : Set A) := ∀ ⦃s⦄, s ∈ K → s ⊆ S
def join (S : Set A) (K L : Family A) : Family A := {s | s ∩ S ∈ K ∧ s \ S ∈ L}
def cut (S : Set A) (x : W A) : W A := fun i => if i ∈ S then x i else 0
def liftF (S : Set A) (f : W A → W A) (x : W A) : W A :=
  fun i => if i ∈ S then f (cut S x) i else x i
variable {S T : Set A}

lemma cut_mem {x : W A} (hx : x ∈ R (join S K M)) : cut S x ∈ R K := by
  refine ⟨fun i => ?_,?_⟩
  · change 0 ≤ if i ∈ S then x i else 0
    split <;> [exact hx.1 i;exact le_rfl]
  rw [show support (cut S x) = support x ∩ S by
    ext i; by_cases hi : i ∈ S <;> simp [cut,hi]]
  exact hx.2.1

lemma lift_eq {x : W A} (a : Dir K L f g) (hl : On L S) (hx : x ∈ R (join S K M)) :
    cut S (liftF S f x) = f (cut S x) := by
  ext i
  by_cases hi : i ∈ S
  · simp [cut,liftF,hi]
  have he : f (cut S x) i = 0 := not_ne_iff.mp (fun h => hi (hl (a.map (cut_mem hx)).2 h))
  simp only [cut,if_neg hi] at he ⊢
  exact he.symm

lemma Dir.joinL (a : Dir K L f g) (hl : On L S) (hm : Down M) :
    Dir (join S K M) (join S L M) (liftF S f) (liftF S g) := by
  have hc : Continuous (cut S) := by
    apply continuous_pi; intro i
    by_cases hi : i ∈ S <;> simp [cut,hi,continuous_apply,continuous_const]
  constructor
  · intro s t hs ht
    exact ⟨a.down hs.1 (fun _ hi => ⟨ht hi.1,hi.2⟩),hm hs.2 (fun _ hi => ⟨ht hi.1,hi.2⟩)⟩
  · intro x hx
    have hy := a.map (cut_mem hx)
    refine ⟨fun i => ?_,?_,?_⟩
    · change 0 ≤ if i ∈ S then f (cut S x) i else x i
      split <;> [exact hy.1 i;exact hx.1 i]
    · rw [show support (liftF S f x) ∩ S = support (cut S (liftF S f x)) by
        ext i; by_cases hi : i ∈ S <;> simp [cut,hi],lift_eq a hl hx]
      exact hy.2
    rw [show support (liftF S f x) \ S = support x \ S by
      ext i; by_cases hi : i ∈ S <;> simp [liftF,hi]]
    exact hx.2.2
  · apply continuousOn_pi.mpr
    intro i
    by_cases hi : i ∈ S
    · simp only [liftF,if_pos hi]
      exact (continuous_apply i).comp_continuousOn (a.cont.comp hc.continuousOn (fun _ h => cut_mem h))
    simp only [liftF,if_neg hi]
    exact (continuous_apply i).continuousOn
  · intro x hx r hr
    have e : cut S (r • x) = r • cut S x := by
      ext i; by_cases hi : i ∈ S <;> simp [cut,hi]
    ext i
    by_cases hi : i ∈ S <;> simp [liftF,hi,e,a.hom (cut_mem hx) hr]
  · intro x hx
    have e := lift_eq a hl hx
    ext i
    by_cases hi : i ∈ S
    · change (if i ∈ S then g (cut S (liftF S f x)) i else _) = _
      rw [if_pos hi,e,a.inv (cut_mem hx)]
      simp [cut,hi]
    simp [liftF,hi]

lemma Fix.lift (u : Fix K B f) : Fix (join S K M) (join S B M) (liftF S f) := by
  intro x hx hs
  have hb : support (cut S x) ∈ B := (cut_mem (K := B) (M := M) (S := S) ⟨hx.1,hs⟩).2
  ext i
  by_cases hi : i ∈ S <;> simp only [liftF,u (cut_mem hx) hb] <;> simp [cut,hi]

lemma Rel.joinL (h : Rel K L B) (hk : On K S) (hl : On L S) (hm : Down M) :
    Rel (join S K M) (join S L M) (join S B M) := by
  obtain ⟨f,g,a,b,u,v⟩ := h
  exact ⟨_,_,a.joinL hl hm,b.joinL hk hm,u.lift,v.lift⟩

def cone (a : A) (K : Family A) : Family A := {s | s \ {a} ∈ K}
def Flat (S : Set A) : Family A := {s | s ⊆ S}
def E (a b : A) := Flat ({a,b} : Set A)
def Ends (a b : A) := Flat ({a} : Set A) ∪ Flat {b}
def Bd (a b c : A) := E a b ∪ E b c ∪ E c a
def Avoid (K : Family A) (a : A) := ∀ ⦃s⦄, s ∈ K → a ∉ s
variable {a b c o z : A}
lemma downFlat (S : Set A) : Down (Flat S) := fun _ _ h i => i.trans h
lemma Down.union (h : Down K) (k : Down L) : Down (K ∪ L) :=
  fun _ _ hs ht => Or.imp (fun u => h u ht) (fun u => k u ht) hs
lemma Down.cone (h : Down K) (a : A) : Down (cone a K) :=
  fun _ _ hs ht => h hs (fun _ hi => ⟨ht hi.1,hi.2⟩)
lemma cone_join (a : A) (K : Family A) : cone a K = join {a}ᶜ K Set.univ := by
  ext s; simp [cone,join,sdiff_eq]

/- 在两组顶点之间移动最小权重。此操作同时给出星形细分和四边形换边。 -/
def Cell (S T : Set A) : Family A := {s | s ⊆ S ∪ T ∧ ¬ T ⊆ s}
def mu [Fintype A] (hs : S.Nonempty) (x : W A) : ℝ :=
  S.toFinset.inf' (by simpa using hs) x
lemma mu_spec [Fintype A] (hs : S.Nonempty) (x : W A) :
    (∃ i ∈ S, mu hs x = x i) ∧ ∀ i ∈ S, mu hs x ≤ x i := by
  constructor
  · obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_inf' (s := S.toFinset) (by simpa using hs) x
    exact ⟨i,by simpa using hi,h⟩
  exact fun i hi => Finset.inf'_le x (by simpa using hi : i ∈ S.toFinset)
def shift [Fintype A] (hs : S.Nonempty) (T : Set A) (x : W A) : W A := fun i =>
  if i ∈ S then x i - mu hs x else if i ∈ T then x i + mu hs x else x i

set_option maxHeartbeats 1600000 in
lemma shift_dir [Fintype A] (hs : S.Nonempty) (ht : T.Nonempty) (hd : Disjoint S T) :
    Dir (Cell S T) (Cell T S) (shift hs T) (shift ht S) := by
  have hh {x : W A} (hx : x ∈ R (Cell S T)) : 0 ≤ mu hs x := by
    obtain ⟨i,_,hi⟩ := (mu_spec hs x).1
    rw [hi]; exact hx.1 _
  constructor
  · intro s t h i
    exact ⟨i.trans h.1,fun u => h.2 (u.trans i)⟩
  · intro x hx
    refine ⟨fun i => ?_,fun i hi => ?_,?_⟩
    · have hi : 0 ≤ x i := hx.1 _
      change 0 ≤ shift hs T x i
      unfold shift
      split
      next h => exact sub_nonneg.mpr ((mu_spec hs x).2 _ h)
      split <;> [exact add_nonneg hi (hh hx);exact hi]
    · by_contra he
      have iT : i ∉ T := fun h => he (.inl h)
      have iS : i ∉ S := fun h => he (.inr h)
      exact hi (by
        have hz : x i = 0 := not_ne_iff.mp (fun h => he (Or.symm (hx.2.1 h)))
        simp [shift,iS,iT,hz])
    obtain ⟨i,hi,e⟩ := (mu_spec hs x).1
    exact fun h => h hi (by simp [shift,hi,e])
  · have hm : Continuous (mu hs) := Continuous.finset_inf'_apply _
      (fun i _ => continuous_apply i)
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    by_cases h : i ∈ S
    · simp only [shift,if_pos h]
      exact (continuous_apply _).sub hm
    by_cases h' : i ∈ T
    · simp only [shift,if_neg h,if_pos h']
      exact (continuous_apply _).add hm
    simp only [shift,if_neg h,if_neg h']
    exact continuous_apply _
  · intro x _ r hr
    obtain ⟨i,hi,e⟩ := (mu_spec hs x).1
    obtain ⟨j,hj,d⟩ := (mu_spec hs (r • x)).1
    have he : mu hs (r • x) = r * mu hs x :=
      le_antisymm (by rw [e];exact (mu_spec hs (r • x)).2 i hi)
        (by rw [d];exact mul_le_mul_of_nonneg_left ((mu_spec hs x).2 j hj) hr.le)
    ext k
    simp only [shift,he,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  · intro x hx
    have e : mu ht (shift hs T x) = mu hs x := by
      obtain ⟨i,hi,hz⟩ := Set.not_subset.mp hx.2.2
      have hz' : x i = 0 := not_ne_iff.mp hz
      have u := (mu_spec ht (shift hs T x)).2 i hi
      simp [shift,hi,Set.disjoint_right.mp hd hi,hz'] at u
      obtain ⟨j,hj,d⟩ := (mu_spec ht (shift hs T x)).1
      refine le_antisymm u ?_
      rw [d]
      simpa [shift,hj,Set.disjoint_right.mp hd hj] using
        (le_add_of_nonneg_left (show 0 ≤ x j from hx.1 _) : mu hs x ≤ x j + mu hs x)
    ext i
    unfold shift at e ⊢; rw [e]
    by_cases h : i ∈ S
    · simp [h,Set.disjoint_left.mp hd h]
    by_cases h' : i ∈ T <;> simp [h,h']

lemma shift_fix [Fintype A] (hs : S.Nonempty) (T : Set A) (u : ∀ s ∈ B, ¬ S ⊆ s) :
    Fix (Cell S T) B (shift hs T) := by
  intro x hx h
  obtain ⟨i,hi,hz⟩ := Set.not_subset.mp (u _ h)
  obtain ⟨j,_,e⟩ := (mu_spec hs x).1
  have he : mu hs x = 0 := le_antisymm (((mu_spec hs x).2 i hi).trans_eq (not_ne_iff.mp hz))
    (by rw [e];exact hx.1 _)
  ext; simp [shift,he]
lemma flip [Fintype A] (hs : S.Nonempty) (ht : T.Nonempty) (hd : Disjoint S T)
    (h : ∀ s ∈ B, ¬ S ⊆ s ∧ ¬ T ⊆ s) : Rel (Cell S T) (Cell T S) B :=
  ⟨_,_,shift_dir hs ht hd,shift_dir ht hs hd.symm,shift_fix _ _ (fun s h' => (h s h').1),
    shift_fix _ _ (fun s h' => (h s h').2)⟩

lemma cone_flat (a : A) (S : Set A) : cone a (Flat S) = Flat (insert a S) := by
  ext s; simp [cone,Flat,Set.subset_def]; grind

lemma cone_union (a : A) (K L : Family A) : cone a (K ∪ L) = cone a K ∪ cone a L := rfl

lemma cell_one (ha : a ∉ S) : Cell S {a} = Flat S := by
  ext s; simp [Cell,Flat,Set.subset_def]; grind

lemma cell_two (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    Cell S {a,b} = cone a (Flat S) ∪ cone b (Flat S) := by
  rw [cone_flat,cone_flat]
  ext s; simp [Cell,Flat,Set.subset_def]; grind

lemma edge_split [Fintype A] (hab : a ≠ b) (ha : o ≠ a) (hb : o ≠ b) :
    Rel (E a b) (E a o ∪ E o b) (Ends a b) := by
  have e : E a o ∪ E o b = Cell {o} {a,b} := by
    rw [cell_two (S := {o}) hab (by simpa using ha.symm) (by simpa using hb.symm),cone_flat,cone_flat]
    simp [E,Set.pair_comm b o]
  rw [e, E,← cell_one (show o ∉ ({a,b} : Set A) by simp [ha,hb])]
  apply flip (by simp) (by simp) (by simp [ha,hb])
  intro s
  simp [Ends,Flat,Set.subset_def]; grind

set_option maxHeartbeats 1600000 in
lemma tri_split [Fintype A] (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : o ≠ a) (hb : o ≠ b) (hc : o ≠ c) :
    Rel (Flat {a,b,c}) (cone o (Bd a b c)) (Bd a b c) := by
  have e : cone o (Bd a b c) = Cell {o} {a,b,c} := by
    simp only [Bd,E,cone_union,cone_flat]
    ext s; simp [Cell,Flat,Set.subset_def]; grind
  rw [e,← cell_one (show o ∉ ({a,b,c} : Set A) by simp [ha,hb,hc])]
  apply flip (by simp) (by simp) (by simp [ha,hb,hc])
  intro s
  simp [Bd,E,Flat,Set.subset_def]; grind

set_option maxHeartbeats 1600000 in
lemma quad [Fintype A] (hab : a ≠ b) (hoz : o ≠ z) (ha : o ≠ a) (hb : o ≠ b)
    (za : z ≠ a) (zb : z ≠ b) :
    Rel (cone z (cone o (Ends a b))) (cone o (E a b) ∪ cone z (E a b))
      (cone o (Ends a b) ∪ cone z (Ends a b)) := by
  have e : cone z (cone o (Ends a b)) = Cell {o,z} {a,b} := by
    rw [cell_two (S := {o,z}) hab (by simp [ha.symm,za.symm]) (by simp [hb.symm,zb.symm])]
    simp only [Ends,cone_union,cone_flat]
    ext s; simp [Flat,Set.subset_def]; grind
  rw [e, E,← cell_two (S := {a,b}) hoz (by simp [ha,hb]) (by simp [za,zb])]
  apply flip (by simp) (by simp) (by simp [ha.symm,hb.symm,za.symm,zb.symm])
  intro s
  simp only [Ends,cone_union,cone_flat]
  simp [Flat,Set.subset_def]; grind

lemma Ends.sub : Ends a b ⊆ E a b := by
  intro s; simp [Ends,E,Flat,Set.subset_def]; grind
lemma Ends.down (a b : A) : Down (Ends a b) := (downFlat _).union (downFlat _)

lemma conemem {s : Set A} (h : s ∈ K) (d : Down K) (a : A) : s ∈ cone a K :=
  d h Set.sdiff_subset
lemma cone_out {s : Set A} (h : s ∈ cone a K) (hn : a ∉ s) : s ∈ K := by
  change s \ {a} ∈ K at h
  rwa [Set.sdiff_singleton_eq_self hn] at h
lemma Avoid.cone (h : Avoid K a) (hn : a ≠ b) : Avoid (cone b K) a :=
  fun _ hs hi => h hs ⟨hi,hn⟩
lemma Avoid.edge (ha : o ≠ a) (hb : o ≠ b) : Avoid (E a b) o := by
  intro s hs ho
  exact (show o ∉ ({a,b} : Set A) by simp [ha,hb]) (hs ho)
lemma Dir.cone (h : Dir K L f g) (hl : Avoid L o) :
    Dir (cone o K) (cone o L) (liftF {o}ᶜ f) (liftF {o}ᶜ g) := by
  rw [cone_join,cone_join]
  exact h.joinL (fun _ hs _ hi he => hl hs ((mem_singleton_iff.mp he) ▸ hi)) (fun _ _ _ _ => trivial)
lemma Fix.cone (h : Fix K B f) (o : A) : Fix (cone o K) (cone o B) (liftF {o}ᶜ f) := by
  rw [cone_join,cone_join]
  exact h.lift
lemma lift_base (h : Dir K L f g) (hk : Avoid K o) (hl : Avoid L o)
    {x : W A} (hx : x ∈ R K) : liftF {o}ᶜ f x = f x := by
  have e : x o = 0 := not_ne_iff.mp (hk hx.2)
  have e' : f x o = 0 := not_ne_iff.mp (hl (h.map hx).2)
  have he : cut {o}ᶜ x = x := by
    ext i; by_cases hi : i = o <;> simp [cut,hi,e]
  ext i; by_cases hi : i = o <;> simp [liftF,he,hi,e,e']

lemma Dir.attach [Fintype A] (h : Dir K L f g) (u : Fix K B f) (v : Fix L B g)
    (d : Down M) (i : ∀ s ∈ K, s ∈ M → s ∈ B) (j : ∀ s ∈ L, s ∈ M → s ∈ B) :
    Dir (K ∪ M) (L ∪ M) (glue K f id) (glue L g id) := by
  have e : Dir M M id id := ⟨d,mapsTo_id _,continuousOn_id,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  have w : Fix M Set.univ id := fun _ _ _ => rfl
  exact h.union e (fun _ hx => gl hx) (fun _ hx => gl hx)
    (fun _ hx => gr u w (fun s a b => ⟨i s a b,trivial⟩) hx)
    (fun _ hx => gr v w (fun s a b => ⟨j s a b,trivial⟩) hx)

lemma spoke_inter (hk : Avoid K o) (_ho : o ≠ z) :
    ∀ s ∈ cone z K, s ∈ cone z (cone o B) → s ∈ cone z B :=
  fun s h k => cone_out (s := s \ {z}) k (hk h)

/- 先将边界弧拉直成一条边，再细分三角形，最后恢复原弧。两个方向在边界上的作用相消。 -/
set_option maxHeartbeats 1600000 in
lemma inflate [Fintype A] (h : Rel K (E a b) (Ends a b)) (ends : Ends a b ⊆ K)
    (hab : a ≠ b) (hoz : o ≠ z) (ha : o ≠ a) (hb : o ≠ b)
    (za : z ≠ a) (zb : z ≠ b) (ko : Avoid K o) (kz : Avoid K z) :
    Rel (cone o K) (cone z K ∪ cone z (cone o (Ends a b))) (K ∪ cone o (Ends a b)) := by
  have eo := Avoid.edge ha hb
  have ez := Avoid.edge za zb
  have r : Rel (cone o (E a b)) (cone z (E a b) ∪ cone z (cone o (Ends a b)))
      (E a b ∪ cone o (Ends a b)) := by
    have eq : Bd o a b = E a b ∪ cone o (Ends a b) := by
      simp only [Bd,Ends,cone_union,cone_flat,E]
      ext s; simp [Flat,Set.subset_def]; grind
    have e := tri_split ha hb hab hoz.symm za zb
    rw [eq,cone_union] at e
    simp only [E,cone_flat] at e ⊢; exact e
  obtain ⟨f,g,h,h',u,v⟩ := h
  obtain ⟨p,q,r,r',w,_⟩ := r
  have d := ((Ends.down a b).cone o).cone z
  have i := spoke_inter (B := Ends a b) ko hoz
  have j := spoke_inter (B := Ends a b) eo hoz
  have m := (h.cone ez).attach (u.cone z) (v.cone z) d i j
  have n := (h'.cone kz).attach (v.cone z) (u.cone z) d j i
  have t := ((h.cone eo).comp r).comp n
  have t' := (m.comp r').comp (h'.cone ko)
  have bnd : K ∪ cone o (Ends a b) ⊆ cone o K := by
    rintro s (hs|hs)
    · exact conemem hs h.down _
    exact ends hs
  have fix : Fix (cone o K) (K ∪ cone o (Ends a b))
      (glue (cone z (E a b)) (liftF {z}ᶜ g) id ∘ p ∘ liftF {o}ᶜ f) := by
    intro x hx hs
    rcases hs with hs|hs
    · have hx' : x ∈ R K := ⟨hx.1,hs⟩
      have hy := h.map hx'
      have hy' : f x ∈ R (cone o (E a b)) := ⟨hy.1,conemem hy.2 h'.down _⟩
      have hy'' : f x ∈ R (cone z (E a b)) := ⟨hy.1,conemem hy.2 h'.down _⟩
      simp only [comp_apply,lift_base h ko eo hx',w hy' (.inl hy.2),gl hy'',
        lift_base h' ez kz hy,h.inv hx']
    have he : x ∈ R (cone o (E a b)) := ⟨hx.1,Ends.sub hs⟩
    simp only [comp_apply,(u.cone o) hx hs,w he (.inr hs)]
    by_cases hh : x ∈ R (cone z (E a b))
    · exact (gl hh).trans ((v.cone z) hh (j _ hh.2 (conemem hs ((Ends.down _ _).cone _) _)))
    exact if_neg hh
  refine ⟨_,_,t,t',fix,?_⟩
  intro y hy hs
  have hx : y ∈ R (cone o K) := ⟨hy.1,bnd hs⟩
  have e := t.inv hx
  rw [fix hx hs] at e
  exact e

structure Panel (K L B : Family A) : Prop where
  rel : Rel K L B
  sub : B ⊆ K
  sub' : B ⊆ L

def Meet (K M B C : Family A) := ∀ ⦃s⦄, s ∈ K → s ∈ M → s ∈ B ∧ s ∈ C
lemma Meet.symm (h : Meet K M B C) : Meet M K C B := fun _ u v => (h v u).symm
lemma Meet.union (h : Meet K M B C) (k : Meet L M D C) :
    Meet (K ∪ L) M (B ∪ D) C := by
  rintro s (u|u) v
  · exact ⟨.inl (h u v).1,(h u v).2⟩
  exact ⟨.inr (k u v).1,(k u v).2⟩
lemma Panel.union [Fintype A] (h : Panel K L B) (k : Panel M N C) (i : Meet K M B C)
    (j : Meet L N B C) : Panel (K ∪ M) (L ∪ N) (B ∪ C) := by
  refine ⟨h.rel.union k.rel (fun _ x y => i x y) (fun _ x y => j x y) ?_ ?_,
    Set.union_subset_union h.sub k.sub,Set.union_subset_union h.sub' k.sub'⟩
  · rintro s u (v|v)
    · exact v
    exact Or.elim u (fun t => (i t (k.sub v)).1) (fun t => (j t (k.sub' v)).1)
  rintro s u (v|v)
  · exact Or.elim u (fun t => (i (h.sub v) t).2) (fun t => (j (h.sub' v) t).2)
  exact v
lemma Panel.refl (h : Down K) : Panel K K K := ⟨Rel.refl h _,Set.Subset.rfl,Set.Subset.rfl⟩
lemma Panel.shrink (h : Panel K L B) (u : C ⊆ B) : Panel K L C :=
  ⟨h.rel.weaken (fun _ _ v => u v) (fun _ _ v => u v),u.trans h.sub,u.trans h.sub'⟩

def Short (K : Family A) (a b : A) := ∀ ⦃s⦄, s ∈ K → a ∈ s → b ∉ s
lemma edgeEnd (h : Short K a b) {s : Set A} (hs : s ∈ K) (he : s ∈ E a b) : s ∈ Ends a b := by
  have hn := h hs
  simp [Ends,E,Flat,Set.subset_def] at he ⊢
  grind

def Side (a b z : A) (K : Family A) := cone z (E a b) ∪ cone z K
def Cap (a b o z : A) (K : Family A) := cone o (E a b) ∪ Side a b z K
def Frame (a b o : A) (K : Family A) := K ∪ cone o (Ends a b)

/- 换边使弧的端点成为一条弦。弧上至少有一个内点，因此这条弦与原弧没有重合的边。 -/
set_option maxHeartbeats 1600000 in
lemma sector [Fintype A] (h : Panel K (E a b) (Ends a b)) (sh : Short K a b)
    (hab : a ≠ b) (hoz : o ≠ z) (ha : o ≠ a) (hb : o ≠ b)
    (za : z ≠ a) (zb : z ≠ b) (ko : Avoid K o) (kz : Avoid K z) :
    Panel (cone o K) (Cap a b o z K) (Frame a b o K) := by
  have u := inflate h.rel h.sub hab hoz ha hb za zb ko kz
  have r := quad hab hoz ha hb za zb
  have d := h.rel.down
  have j : Rel (cone z K ∪ cone z (cone o (Ends a b)))
      (cone z K ∪ (cone o (E a b) ∪ cone z (E a b))) (Frame a b o K) := by
    refine (Rel.refl (d.cone z) Set.univ).union r ?_ ?_ (fun _ _ _ => trivial) ?_
    · intro s hu hv
      exact ⟨trivial,.inr (spoke_inter ko hoz s hu hv)⟩
    · rintro s hu (hv|hv)
      · have hx := cone_out hv ((ko.cone hoz) hu)
        have hy := cone_out hu (((Avoid.edge za zb).cone hoz.symm) hv)
        exact ⟨trivial,.inl (conemem (edgeEnd sh hy hx) (Ends.down _ _) _)⟩
      exact ⟨trivial,.inr (edgeEnd sh hu hv)⟩
    rintro s hs (ht|ht)
    · have ho := ko ht
      have hz := kz ht
      rcases hs with hs|(hs|hs)
      · exact .inl (cone_out hs hz)
      · exact .inr (conemem (edgeEnd sh ht (cone_out hs ho)) (Ends.down _ _) _)
      exact .inr (edgeEnd sh (conemem ht d z) hs)
    exact .inl ht
  have he : Cap a b o z K = cone z K ∪ (cone o (E a b) ∪ cone z (E a b)) := by
    unfold Cap Side; ac_rfl
  refine ⟨he.symm ▸ (u.trans j),?_,?_⟩
  · rintro s (hs|hs)
    · exact conemem hs d _
    exact h.sub hs
  rintro s (hs|hs)
  · exact .inr (.inr (conemem hs d _))
  exact .inl (Ends.sub hs)

variable {U : Set A}
def Touch (S T : Set A) (b : A) := ∀ ⦃i⦄, i ∈ S → i ∈ T → i = b
structure Arc (a b : A) (K : Family A) (S : Set A) : Prop where
  panel : Panel K (E a b) (Ends a b)
  boundV : On K S
  left : a ∈ S
  right : b ∈ S
  ne : a ≠ b

lemma Arc.edge (h : Arc a b K S) : On (E a b) S := by
  intro s hs i hi
  rcases (show i = a ∨ i = b from hs hi) with rfl|rfl
  · exact h.left
  exact h.right

lemma Arc.single (h : a ≠ b) : Arc a b (E a b) {a,b} :=
  ⟨(Panel.refl (downFlat _)).shrink Ends.sub,fun _ hs => hs,by simp,by simp,h⟩

lemma Arc.meet (h : Arc a b K S) (k : Arc b c L T) (i : Touch S T b) :
    Meet K L (Ends a b) (Ends b c) := by
  intro s hs ht
  have e : s ⊆ ({b} : Set A) := fun _ hx => i (h.boundV hs hx) (k.boundV ht hx)
  exact ⟨.inr e,.inl e⟩
lemma Arc.meetE (h : Arc a b K S) (k : Arc b c L T) (i : Touch S T b) :
    Meet (E a b) (E b c) (Ends a b) (Ends b c) := by
  intro s hs ht
  have e : s ⊆ ({b} : Set A) := fun _ hx => i (h.edge hs hx) (k.edge ht hx)
  exact ⟨.inr e,.inl e⟩
lemma Arc.concat [Fintype A] (h : Arc a b K S) (k : Arc b c L T) (i : Touch S T b) :
    Arc a c (K ∪ L) (S ∪ T) := by
  have hac : a ≠ c := fun e => h.ne (i h.left (e.symm ▸ k.right))
  have r := (h.panel.union k.panel (h.meet k i) (h.meetE k i)).shrink
    (C := Ends a c) (by rintro s (hs|hs); exact .inl (.inl hs); exact .inr (.inr hs))
  refine ⟨⟨r.rel.trans (edge_split hac h.ne.symm k.ne).symm,r.sub,Ends.sub⟩,?_,
    .inl h.left,.inr k.right,hac⟩
  rintro s (hs|hs) j hj
  · exact .inl (h.boundV hs hj)
  exact .inr (k.boundV hs hj)

lemma Arc.short (h : Arc a b K S) (k : Arc b c L T) (i : Touch S T b) :
    Short (K ∪ L) a c := by
  rintro s (hs|hs) ha hc
  · exact k.ne (i (h.boundV hs hc) k.right).symm
  exact h.ne (i h.left (k.boundV hs ha))

def seg (v : ℕ → A) (l r : ℕ) : Family A :=
  {s | ∃ i, l ≤ i ∧ i < r ∧ s ∈ E (v i) (v (i+1))}
def lineV (v : ℕ → A) (l r : ℕ) : Set A := v '' Set.Icc l r
def Loop (v : ℕ → A) (n : ℕ) := seg v 0 n ∪ E (v n) (v 0)
variable {v : ℕ → A} {l r n i j k : ℕ}
lemma seg_add (v : ℕ → A) (hl : l ≤ i) (hi : i ≤ r) :
    seg v l r = seg v l i ∪ seg v i r := by
  ext s
  simp only [seg,Set.mem_ofPred_eq,Set.mem_union]
  constructor
  · rintro ⟨t,ht,ht',hs⟩
    rcases lt_or_ge t i with e|e
    · exact .inl ⟨_,ht,e,hs⟩
    exact .inr ⟨_,e,ht',hs⟩
  rintro (⟨t,ht,ht',hs⟩|⟨t,ht,ht',hs⟩)
  · exact ⟨_,ht,ht'.trans_le hi,hs⟩
  exact ⟨_,hl.trans ht,ht',hs⟩

lemma seg_one (v : ℕ → A) (l : ℕ) : seg v l (l+1) = E (v l) (v (l+1)) := by
  ext s
  constructor
  · rintro ⟨t,h,h',hs⟩
    rwa [show t = l by omega] at hs
  exact fun hs => ⟨l,le_rfl,by omega,hs⟩

def Distinct (v : ℕ → A) (n : ℕ) := ∀ ⦃i j⦄, i ≤ n → j ≤ n → v i = v j → i = j
lemma line_touch (h : Distinct v n) (hm : i ≤ r) (hr : r ≤ n) (l : ℕ) :
    Touch (lineV v l i) (lineV v i r) (v i) := by
  rintro _ ⟨x,⟨_,hx⟩,rfl⟩ ⟨y,⟨hy,hy'⟩,e⟩
  have he := h (hy'.trans hr) ((hx.trans hm).trans hr) e
  rw [show x = i by omega]

set_option maxHeartbeats 1600000 in
lemma seg_arc [Fintype A] (h : Distinct v n) (hl : l < r) (hr : r ≤ n) :
    Arc (v l) (v r) (seg v l r) (lineV v l r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    have e := Arc.single (show v r ≠ v (r+1) from fun he => by
      have := h (by omega : r ≤ n) hr he;omega)
    have ee : lineV v r (r+1) = {v r,v (r+1)} := by
      ext a
      constructor
      · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
        rcases (show x = r ∨ x = r+1 by omega) with rfl|rfl <;> simp
      rintro (ha|ha)
      · exact ⟨r,⟨le_rfl,by omega⟩,ha.symm⟩
      exact ⟨_,⟨Nat.le_succ r,le_rfl⟩,(mem_singleton_iff.mp ha).symm⟩
    rw [← ee,← seg_one] at e
    by_cases hh : l = r
    · subst l;exact e
    rw [seg_add v (by omega : l ≤ r) (Nat.le_succ r)]
    have eq : lineV v l (r+1) = lineV v l r ∪ lineV v r (r+1) := by
      unfold lineV; rw [← Set.image_union]
      congr 1; ext; simp; omega
    rw [eq]
    exact (ih (by omega) (by omega)).concat e (line_touch h (by omega) hr _)

lemma seg_short [Fintype A] (h : Distinct v n) (hl : l+1 < r) (hr : r ≤ n) : Short (seg v l r) (v l) (v r) := by
  rw [seg_add v (Nat.le_succ l) hl.le]
  exact (seg_arc h (Nat.lt_succ_self l) (by omega)).short (seg_arc h hl hr)
    (line_touch h hl.le hr _)

structure Cycle (a b c : A) (K L M : Family A) (S T U : Set A) : Prop where
  ab : Arc a b K S
  bc : Arc b c L T
  ca : Arc c a M U
  atB : Touch S T b
  atC : Touch T U c
  atA : Touch U S a
  noAB : Short K a b
  noBC : Short L b c
  noCA : Short M c a

set_option maxHeartbeats 1600000 in
lemma divide [Fintype A] (h : Distinct v n) (hi : 0 < i) (hj : i+1 < j) (hk : j+1 < k) (hn : k < n) :
    ∃ K L M S T U, Cycle (v i) (v j) (v k) K L M S T U ∧
      Loop v n = K ∪ L ∪ M ∧ S ∪ T ∪ U ⊆ lineV v 0 n := by
  have ab := seg_arc h (by omega : i < j) (by omega)
  have bc := seg_arc h (by omega : j < k) hn.le
  have cn := seg_arc h hn le_rfl
  have oa := seg_arc h hi (by omega)
  have no := Arc.single (show v n ≠ v 0 from fun e => by have := h le_rfl (Nat.zero_le _) e;omega)
  have it : Touch (lineV v k n) {v n,v 0} (v n) := by
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ (e|e)
    · exact e
    have := h hx' (Nat.zero_le _) (mem_singleton_iff.mp e);omega
  have ot : Touch (lineV v k n ∪ {v n,v 0}) (lineV v 0 i) (v 0) := by
    rintro _ hs ⟨x,⟨_,hx⟩,rfl⟩
    rcases hs with ⟨y,⟨hy,hy'⟩,e⟩|(e|e)
    · have := h hy' (hx.trans (by omega)) e;omega
    · have := h (hx.trans (by omega)) le_rfl e;omega
    exact mem_singleton_iff.mp e
  have ca := (cn.concat no it).concat oa ot
  refine ⟨_,_,_,_,_,_,⟨ab,bc,ca,line_touch h (by omega) hn.le _,?_,?_,
    seg_short h hj (by omega),seg_short h hk hn.le,(cn.concat no it).short oa ot⟩,?_,?_⟩
  · rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ (hs|⟨y,⟨_,hy⟩,e⟩)
    · rcases hs with ⟨y,⟨hy,hy'⟩,e⟩|(e|e)
      · have := h hy' (hx'.trans hn.le) e
        rw [show x = k by omega]
      · have := h (hx'.trans hn.le) le_rfl e;omega
      have := h (hx'.trans hn.le) (Nat.zero_le _) (mem_singleton_iff.mp e);omega
    have := h (hy.trans (by omega)) (hx'.trans hn.le) e;omega
  · rintro _ hs ⟨x,⟨hx,hx'⟩,rfl⟩
    rcases hs with (⟨y,⟨hy,hy'⟩,e⟩|(e|e))|⟨y,⟨_,hy⟩,e⟩
    · have := h hy' (hx'.trans (by omega)) e;omega
    · have := h (hx'.trans (by omega)) le_rfl e;omega
    · have := h (hx'.trans (by omega)) (Nat.zero_le _) (mem_singleton_iff.mp e);omega
    have := h (hy.trans (by omega)) (hx'.trans (by omega)) e
    rw [show x = i by omega]
  · unfold Loop
    rw [seg_add v (Nat.zero_le i) (by omega : i ≤ n),seg_add v (by omega : i ≤ j) (by omega : j ≤ n),
        seg_add v (by omega : j ≤ k) hn.le]
    ac_rfl
  · intro x hx
    rcases hx with (⟨t,⟨ht,ht'⟩,e⟩|⟨t,⟨ht,ht'⟩,e⟩)|((⟨t,⟨ht,ht'⟩,e⟩|(e|e))|⟨t,⟨ht,ht'⟩,e⟩)
    · exact ⟨t,⟨Nat.zero_le _,by omega⟩,e⟩
    · exact ⟨t,⟨Nat.zero_le _,by omega⟩,e⟩
    · exact ⟨t,⟨Nat.zero_le _,ht'⟩,e⟩
    · exact ⟨n,⟨Nat.zero_le _,le_rfl⟩,e.symm⟩
    · exact ⟨0,⟨le_rfl,Nat.zero_le _⟩,(Set.mem_singleton_iff.mp e).symm⟩
    exact ⟨t,⟨Nat.zero_le _,by omega⟩,e⟩

variable {x y : A}
lemma Cycle.collapse [Fintype A] (h : Cycle a b c K L M S T U) :
    Rel (K ∪ L ∪ M) (Bd a b c) (Ends a b ∪ Ends b c ∪ Ends c a) :=
  ((h.ab.panel.union h.bc.panel (h.ab.meet h.bc h.atB) (h.ab.meetE h.bc h.atB)).union
    h.ca.panel ((h.ca.meet h.ab h.atA).symm.union (h.bc.meet h.ca h.atC))
    ((h.ca.meetE h.ab h.atA).symm.union (h.bc.meetE h.ca h.atC))).rel

lemma Arc.avoid (h : Arc a b K S) (ho : o ∉ S) : Avoid K o := fun _ hs i => ho (h.boundV hs i)
lemma Arc.sec [Fintype A] (h : Arc a b K S) (sh : Short K a b)
    (ho : o ∉ S) (hz : z ∉ S) (hne : o ≠ z) :
    Panel (cone o K) (Cap a b o z K) (Frame a b o K) :=
  sector h.panel sh h.ne hne (ne_of_mem_of_not_mem h.left ho).symm
    (ne_of_mem_of_not_mem h.right ho).symm (ne_of_mem_of_not_mem h.left hz).symm
    (ne_of_mem_of_not_mem h.right hz).symm (h.avoid ho) (h.avoid hz)

lemma Arc.cap_on (h : Arc a b K S) : On (Cap a b o z K) (insert o (insert z S)) := by
  rintro s (hs|hs|hs) i hi
  · by_cases e : i = o
    · exact .inl e
    exact .inr (.inr (h.edge hs ⟨hi,e⟩))
  · by_cases e : i = z
    · exact .inr (.inl e)
    exact .inr (.inr (h.edge hs ⟨hi,e⟩))
  by_cases e : i = z
  · exact .inr (.inl e)
  exact .inr (.inr (h.boundV hs ⟨hi,e⟩))

lemma Arc.cone_on (h : Arc a b K S) (o z : A) : On (cone o K) (insert o (insert z S)) := by
  intro s hs i hi
  by_cases e : i = o
  · exact .inl e
  exact .inr (.inr (h.boundV hs ⟨hi,e⟩))

lemma arc_meet {P Q : Family A} (hp : On P (insert o (insert x S)))
    (hq : On Q (insert o (insert y T))) (i : Touch S T b) (hx : x ∉ T) (hy : y ∉ S)
    (hxy : x ≠ y) : Meet P Q (Frame a b o K) (Frame b c o L) := by
  intro s hs ht
  have he : s \ {o} ⊆ ({b} : Set A) := by
    rintro j ⟨hj,hh⟩
    have ne : j ≠ o := hh
    have h1 : j = x ∨ j ∈ S := (hp hs hj).resolve_left ne
    have h2 : j = y ∨ j ∈ T := (hq ht hj).resolve_left ne
    rcases h1 with rfl|h1 <;> rcases h2 with rfl|h2
    · contradiction
    · contradiction
    · contradiction
    exact i h1 h2
  exact ⟨.inr (.inr he),.inr (.inl he)⟩

def Outer (a b c x y z : A) (K L M : Family A) :=
  Side a b x K ∪ Side b c y L ∪ Side c a z M
def Disk (a b c x y z : A) (K L M : Family A) :=
  Flat {a,b,c} ∪ Outer a b c x y z K L M

lemma Arc.side_no (h : Arc a b K S) (ho : o ∉ S) (hx : o ≠ x) :
    Avoid (Side a b x K) o := by
  rintro s (hs|hs) hi
  · exact ho (h.edge hs ⟨hi,hx⟩)
  exact ho (h.boundV hs ⟨hi,hx⟩)

lemma Arc.side_bd (h : Arc a b K S) (hc : c ∉ S)
    (hx : x ∉ ({a,b,c} : Set A)) {s : Set A} (hs : s ∈ Side a b x K)
    (ht : s ⊆ {a,b,c}) : s ∈ E a b := by
  have hn : x ∉ s := fun e => hx (ht e)
  rcases hs with hs|hs
  · exact cone_out hs hn
  have he : c ∉ s := fun e => hc (h.boundV (cone_out hs hn) e)
  simp [E,Flat,Set.subset_def] at ht ⊢
  grind

/- 将三条弧的扇区粘合，消去中心顶点，留下指定的三角形。 -/
set_option maxHeartbeats 1600000 in
lemma Cycle.disk [Fintype A] (h : Cycle a b c K L M S T U)
    (ho : o ∉ S ∪ T ∪ U) (hx : x ∉ S ∪ T ∪ U) (hy : y ∉ S ∪ T ∪ U)
    (hz : z ∉ S ∪ T ∪ U) (ox : o ≠ x) (oy : o ≠ y) (oz : o ≠ z)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    Panel (cone o (K ∪ L ∪ M)) (Disk a b c x y z K L M) (K ∪ L ∪ M) := by
  simp only [Set.mem_union,not_or] at ho hx hy hz
  have ab := h.ab.sec h.noAB ho.1.1 hx.1.1 ox
  have bc := h.bc.sec h.noBC ho.1.2 hy.1.2 oy
  have ca := h.ca.sec h.noCA ho.2 hz.2 oz
  have t := (ab.union bc
    (arc_meet (h.ab.cone_on o x) (h.bc.cone_on o y) h.atB hx.1.2 hy.1.1 xy)
    (arc_meet h.ab.cap_on h.bc.cap_on h.atB hx.1.2 hy.1.1 xy)).union ca
      ((arc_meet (h.ca.cone_on o z) (h.ab.cone_on o x) h.atA hz.1.1 hx.2 zx).symm.union
       (arc_meet (h.bc.cone_on o y) (h.ca.cone_on o z) h.atC hy.2 hz.1.2 yz))
      ((arc_meet h.ca.cap_on h.ab.cap_on h.atA hz.1.1 hx.2 zx).symm.union
       (arc_meet h.bc.cap_on h.ca.cap_on h.atC hy.2 hz.1.2 yz))
  have eq : Cap a b o x K ∪ Cap b c o y L ∪ Cap c a o z M =
      cone o (Bd a b c) ∪ Outer a b c x y z K L M := by
    simp only [Cap,Outer,Bd,cone_union]; ac_rfl
  rw [eq] at t
  have tri := tri_split h.ab.ne h.ca.ne.symm h.bc.ne
    (ne_of_mem_of_not_mem h.ab.left ho.1.1).symm
    (ne_of_mem_of_not_mem h.bc.left ho.1.2).symm (ne_of_mem_of_not_mem h.ca.left ho.2).symm
  have base : K ∪ L ∪ M ⊆ Outer a b c x y z K L M := by
    rintro s ((hs|hs)|hs)
    · exact .inl (.inl (.inr (conemem hs h.ab.panel.rel.down _)))
    · exact .inl (.inr (.inr (conemem hs h.bc.panel.rel.down _)))
    exact .inr (.inr (conemem hs h.ca.panel.rel.down _))
  have no : Avoid (Outer a b c x y z K L M) o := by
    rintro s ((hs|hs)|hs)
    · exact h.ab.side_no ho.1.1 ox hs
    · exact h.bc.side_no ho.1.2 oy hs
    exact h.ca.side_no ho.2 oz hs
  have inner : ∀ s ∈ Flat {a,b,c}, s ∈ Outer a b c x y z K L M → s ∈ Bd a b c := by
    have ax : a ∉ T := fun e => h.ab.ne (h.atB h.ab.left e)
    have bx : b ∉ U := fun e => h.bc.ne (h.atC h.bc.left e)
    have cx : c ∉ S := fun e => h.ca.ne (h.atA h.ca.left e)
    have av {p : A} (hp : (p ∉ S ∧ p ∉ T) ∧ p ∉ U) :
        p ≠ a ∧ p ≠ b ∧ p ≠ c :=
      ⟨(ne_of_mem_of_not_mem h.ab.left hp.1.1).symm,(ne_of_mem_of_not_mem h.bc.left hp.1.2).symm,
        (ne_of_mem_of_not_mem h.ca.left hp.2).symm⟩
    rintro s ht ((hs|hs)|hs)
    · exact .inl (.inl (h.ab.side_bd cx (by simpa using av hx) hs ht))
    · have eh : ({b,c,a} : Set A) = {a,b,c} := by ext; simp;tauto
      exact .inl (.inr (h.bc.side_bd ax (by rw [eh];simpa using av hy) hs (eh.symm ▸ ht)))
    have eh : ({c,a,b} : Set A) = {a,b,c} := by ext; simp;tauto
    exact .inr (h.ca.side_bd bx (by rw [eh];simpa using av hz) hs (eh.symm ▸ ht))
  have d : Down (Outer a b c x y z K L M) :=
    (((((downFlat _).cone _).union (h.ab.panel.rel.down.cone _))).union
      (((downFlat _).cone _).union (h.bc.panel.rel.down.cone _))).union
        (((downFlat _).cone _).union (h.ca.panel.rel.down.cone _))
  have w := t.shrink (C := K ∪ L ∪ M) (by
    rintro s ((hs|hs)|hs)
    · exact .inl (.inl (.inl hs))
    · exact .inl (.inr (.inl hs))
    exact .inr (.inl hs))
  refine ⟨w.rel.trans (tri.symm.union (Rel.refl d Set.univ) ?_ ?_ ?_ (fun _ _ _ => trivial)),w.sub,
    fun _ hs => .inr (base hs)⟩
  · exact fun s hs ht => ⟨cone_out hs (no ht),trivial⟩
  · exact fun s hs ht => ⟨inner s hs ht,trivial⟩
  rintro s (hs|hs) ht
  · exact cone_out hs (no (base ht))
  exact inner s hs (base ht)

lemma On.mono (h : On K S) (i : S ⊆ T) : On K T := fun _ hs => (h hs).trans i
lemma On.union (h : On K S) (k : On L S) : On (K ∪ L) S :=
  fun _ hs => Or.elim hs (fun i => h i) (fun i => k i)
lemma On.cone (h : On K S) (i : a ∈ S) : On (cone a K) S := by
  intro s hs j hj
  by_cases e : j = a
  · exact e.symm ▸ i
  exact h hs ⟨hj,e⟩
lemma onE (ha : a ∈ S) (hb : b ∈ S) : On (E a b) S := by
  intro s hs i hi
  rcases (show i = a ∨ i = b from hs hi) with rfl|rfl <;> assumption
lemma join_comm (S : Set A) (K L : Family A) : join S K L = join Sᶜ L K := by
  ext s; simp [join,sdiff_eq,and_comm]
lemma join_un (S : Set A) (K L M : Family A) :
    join S (K ∪ L) M = join S K M ∪ join S L M := by
  ext s; simp [join,or_and_right]

lemma join_flat (ht : T ⊆ S) (h : On K Sᶜ) {s : Set A} :
    s ∈ join S (Flat T) K ↔ s \ T ∈ K := by
  constructor
  · rintro ⟨u,v⟩
    have e : s \ T = s \ S := by
      ext i
      exact ⟨fun hi => ⟨hi.1,fun hh => hi.2 (u ⟨hi.1,hh⟩)⟩,fun hi => ⟨hi.1,fun hh => hi.2 (ht hh)⟩⟩
    rwa [e]
  intro hs
  have u : s ∩ S ⊆ T := fun i hi => by
    by_contra hh;exact h hs ⟨hi.1,hh⟩ hi.2
  have e : s \ T = s \ S := by
    ext i
    exact ⟨fun hi => ⟨hi.1,fun hh => hi.2 (u ⟨hi.1,hh⟩)⟩,fun hi => ⟨hi.1,fun hh => hi.2 (ht hh)⟩⟩
  exact ⟨u,e ▸ hs⟩

lemma join_E (ha : a ∈ S) (hb : b ∈ S) (h : On K Sᶜ) :
    join S (E a b) K = cone a (cone b K) := by
  ext s
  rw [E,join_flat (T := {a,b}) (Set.pair_subset ha hb) h]
  change s \ {a,b} ∈ K ↔ (s \ {a}) \ {b} ∈ K
  rw [show (s \ {a}) \ {b} = s \ {a,b} by ext; simp;tauto]

lemma join_Ends (ha : a ∈ S) (hb : b ∈ S) (h : On K Sᶜ) :
    join S (Ends a b) K = cone a K ∪ cone b K := by
  rw [Ends,join_un]
  ext s
  rw [Set.mem_union,join_flat (by simp [ha]) h,join_flat (by simp [hb]) h]
  rfl

def double (a b : A) (K : Family A) := cone a K ∪ cone b K
lemma Panel.doubled (h : Panel K L B)
    (hk : On K ({a,b} : Set A)ᶜ) (hl : On L ({a,b} : Set A)ᶜ) :
    Panel (double a b K) (double a b L) (double a b B) := by
  have hb : On B ({a,b} : Set A)ᶜ := fun _ hs => hk (h.sub hs)
  have r := h.rel.joinL hk hl (Ends.down a b)
  rw [join_comm,join_comm _ L,join_comm _ B,compl_compl] at r
  have eq {P : Family A} (hp : On P ({a,b} : Set A)ᶜ) :
      join {a,b} (Ends a b) P = double a b P := join_Ends (by simp) (by simp) hp
  rw [eq hk,eq hl,eq hb] at r
  exact ⟨r,Set.union_subset_union (fun _ hs => h.sub hs) (fun _ hs => h.sub hs),
    Set.union_subset_union (fun _ hs => h.sub' hs) (fun _ hs => h.sub' hs)⟩

lemma cone_swap (a b : A) (K : Family A) : cone a (cone b K) = cone b (cone a K) := by
  ext s
  change (s \ {a}) \ {b} ∈ K ↔ (s \ {b}) \ {a} ∈ K
  rw [show (s \ {a}) \ {b} = (s \ {b}) \ {a} by ext; simp;tauto]

lemma page [Fintype A] (h : Panel (cone o K) L K) (hk : On K Sᶜ)
    (ha : a ∈ S) (hb : b ∈ S) (ho : o ∈ S)
    (hab : a ≠ b) (oa : o ≠ a) (ob : o ≠ b) (hl : On L ({a,b} : Set A)ᶜ) :
    Panel (join S (E a b) K) (double a b L) (double a b K) := by
  have hk' : On K ({a,b} : Set A)ᶜ := hk.mono (T := ({a,b} : Set A)ᶜ) (Set.compl_subset_compl.mpr (Set.pair_subset ha hb))
  have d := h.doubled (hk'.cone (by simp [oa,ob])) hl
  have down : Down K := by
    intro s t hs ht
    have he : o ∉ s := fun ho' => hk hs ho' ho
    exact cone_out (h.rel.down (h.sub hs) ht) (fun e => he (ht e))
  have r := (edge_split hab oa ob).joinL (onE ha hb) ((onE ha ho).union (onE ho hb)) down
  rw [join_un,join_E ha ho hk,join_E ho hb hk,cone_swap o b,join_Ends ha hb hk] at r
  refine ⟨r.trans d.rel,?_,d.sub'⟩
  rw [join_E ha hb hk]
  rintro s (hs|hs)
  · exact conemem (K := K) (s := s \ {a}) hs down b
  exact conemem hs (down.cone b) a

set_option maxHeartbeats 1600000 in
lemma Panel.many [Fintype A] {ι : Type} (F : Finset ι) (P Q U : ι → Family A)
    (h : ∀ i ∈ F, Panel (P i) (Q i) (U i))
    (hi : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Meet (P i) (P j) (U i) (U j))
    (hj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Meet (Q i) (Q j) (U i) (U j)) :
    Panel (⋃ i ∈ F, P i) (⋃ i ∈ F, Q i) (⋃ i ∈ F, U i) := by
  induction F using Finset.induction_on with
  | empty =>
    simp
    exact Panel.refl (by intro s t hs;contradiction)
  | @insert i F hni ih =>
    have u := Finset.subset_insert i F
    have v := Finset.mem_insert_self i F
    have w := ih (fun j hj => h j (u hj)) (fun j a k b => hi j (u a) k (u b))
      (fun j a k b => hj j (u a) k (u b))
    have ins (G : ι → Family A) : (⋃ j ∈ insert i F, G j) = G i ∪ ⋃ j ∈ F, G j := by
      ext s; simp
    rw [ins,ins,ins]
    apply (h i v).union w
    all_goals
      intro s hs ht
      obtain ⟨j,hj',hs'⟩ := Set.mem_iUnion₂.mp ht
      have ne : i ≠ j := fun e => hni (e.symm ▸ hj')
      first
      | exact ⟨(hi i v j (u hj') ne hs hs').1,Set.mem_iUnion₂.mpr ⟨j,hj',(hi i v j (u hj') ne hs hs').2⟩⟩
      | exact ⟨(hj i v j (u hj') ne hs hs').1,Set.mem_iUnion₂.mpr ⟨j,hj',(hj i v j (u hj') ne hs hs').2⟩⟩

def Uni (K L : Family A) := Rel K L ∅
lemma Down.join (h : Down K) (k : Down L) (S : Set A) : Down (join S K L) := by
  intro s t hs ht
  exact ⟨h hs.1 (fun _ hi => ⟨ht hi.1,hi.2⟩),k hs.2 (fun _ hi => ⟨ht hi.1,hi.2⟩)⟩

lemma Loop.basic (v : ℕ → A) (n : ℕ) :
    Down (Loop v n) ∧ On (Loop v n) (lineV v 0 n) ∧
    ∀ s ⊆ lineV v 0 n, (∀ i ∈ s, ∀ j ∈ s, i = j) → s ∈ Loop v n := by
  have d : Down (Loop v n) := by
    rintro s t (⟨i,hi,hj,h⟩|h) hs
    · exact .inl ⟨i,hi,hj,hs.trans h⟩
    exact .inr (hs.trans h)
  refine ⟨d,?_,?_⟩
  · rintro s (⟨i,hi,hj,h⟩|h)
    · exact onE (S := lineV v 0 n) ⟨i,⟨hi,hj.le⟩,rfl⟩
        ⟨i+1,⟨Nat.zero_le _,hj⟩,rfl⟩ h
    exact onE (S := lineV v 0 n) ⟨n,⟨Nat.zero_le _,le_rfl⟩,rfl⟩
      ⟨0,⟨le_rfl,Nat.zero_le _⟩,rfl⟩ h
  intro s hs h
  by_cases he : s.Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨i,⟨_,hi⟩,rfl⟩ := hs hx
    rcases hi.eq_or_lt with e|e
    · subst i; exact .inr (fun j hj => .inl (h _ hj _ hx))
    exact .inl ⟨i,Nat.zero_le _,e,fun j hj => .inl (h _ hj _ hx)⟩
  exact .inr fun j hj => (he ⟨j,hj⟩).elim

lemma edge_max {s : Set A} (h : s ∈ Loop v n) (hne : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    s ∈ E a b := by
  have aux {p q : A} (hs : s ∈ E p q) : s ∈ E a b := by
    simp [E,Flat,Set.subset_def] at hs ⊢;grind
  rcases h with ⟨_,_,_,h⟩|h <;> exact aux h

structure Sheet (Rim D : Family A) (V P F : Set A) : Prop where
  boundV : On D (V ∪ P)
  publicFace : ∀ ⦃s⦄, s ∈ D → s ⊆ V → s ∈ Rim ∨ s ⊆ F
  has : F ∈ D

set_option maxHeartbeats 1600000 in
lemma Cycle.sheet {V P : Set A} (h : Cycle a b c K L M S T U) (hv : S ∪ T ∪ U ⊆ V)
    (dx : x ∈ P) (dy : y ∈ P) (dz : z ∈ P) (dp : Disjoint V P) :
    Sheet (K ∪ L ∪ M) (Disk a b c x y z K L M) V P {a,b,c} := by
  have a1 : a ∈ V := hv (.inl (.inl h.ab.left))
  have b1 : b ∈ V := hv (.inl (.inr h.bc.left))
  have c1 : c ∈ V := hv (.inr h.ca.left)
  have ab : On K V := h.ab.boundV.mono (fun _ i => hv (.inl (.inl i)))
  have bc : On L V := h.bc.boundV.mono (fun _ i => hv (.inl (.inr i)))
  have ca : On M V := h.ca.boundV.mono (fun _ i => hv (.inr i))
  have aux {r t w : A} {J : Family A} (hr : r ∈ V) (ht : t ∈ V) (hw : w ∈ P)
      (j : On J V) : On (Side r t w J) (V ∪ P) :=
    (((onE hr ht).mono Set.subset_union_left).cone (.inr hw)).union
      ((j.mono Set.subset_union_left).cone (.inr hw))
  refine ⟨On.union (fun _ hs => Set.Subset.trans hs (show ({a,b,c} : Set A) ⊆ V ∪ P from
      Set.insert_subset (.inl a1) (Set.pair_subset (.inl b1) (.inl c1)))) (((aux a1 b1 dx ab).union (aux b1 c1 dy bc)).union (aux c1 a1 dz ca)),
    ?_,.inl Set.Subset.rfl⟩
  intro s hs ht
  have out {i : A} (hi : i ∈ P) : i ∉ s := fun e => Set.disjoint_left.mp dp (ht e) hi
  rcases hs with hs|(((e|e)|(e|e))|(e|e))
  · exact .inr hs
  · exact .inr (Set.Subset.trans (cone_out e (out dx) : s ⊆ ({a,b} : Set A))
      (Set.pair_subset (by simp) (by simp)))
  · exact .inl (.inl (.inl (cone_out e (out dx))))
  · exact .inr (Set.Subset.trans (cone_out e (out dy) : s ⊆ ({b,c} : Set A)) (by simp))
  · exact .inl (.inl (.inr (cone_out e (out dy))))
  · exact .inr (Set.Subset.trans (cone_out e (out dz) : s ⊆ ({c,a} : Set A))
      (Set.pair_subset (by simp) (by simp)))
  exact .inl (.inr (cone_out e (out dz)))

section Assembly
variable {ι : Type} [Fintype ι] {V : Set A} {a₁ a₂ : ι → A} {D₁ : ι → Family A}
  {F P : ι → Set A}
def Rem (H : Family A) (a₁ a₂ : ι → A) : Family A :=
  {s | s ∈ H ∧ ∀ i, a₁ i ∈ s → a₂ i ∉ s}
def Book (H K : Family A) (V : Set A) (a₁ a₂ : ι → A) (D₁ : ι → Family A) :=
  (⋃ i, double (a₁ i) (a₂ i) (D₁ i)) ∪ join Vᶜ (Rem H a₁ a₂) K

/- 选取第二个圆周上互不相接的边。将每条选中边与公共圆周的连接替换为一张圆盘的两个锥。 -/
set_option maxHeartbeats 1600000 in
lemma assemble [Fintype A]
    (hd : Down K) (hv : On K V)
    (small : ∀ s ⊆ V, (∀ i ∈ s, ∀ j ∈ s, i = j) → s ∈ K)
    (dis : Disjoint (lineV v 0 n) V)
    (ed : ∀ i, a₁ i ≠ a₂ i ∧ ({a₁ i,a₂ i} : Set A) ∈ Loop v n)
    (sep : ∀ i j, i ≠ j → Disjoint (insert (a₁ i) (insert (a₂ i) (P i)))
      (insert (a₁ j) (insert (a₂ j) (P j))))
    (priv : ∀ i, Disjoint (P i) (lineV v 0 n))
    (one : ∀ i j, i ≠ j → ∀ s ⊆ F i, s ⊆ F j → ∀ x ∈ s, ∀ y ∈ s, x = y)
    (ds : ∀ i, Sheet K (D₁ i) V (P i) (F i))
    (ps : ∀ i, Panel (join Vᶜ (E (a₁ i) (a₂ i)) K) (double (a₁ i) (a₂ i) (D₁ i))
      (double (a₁ i) (a₂ i) K)) :
    Uni (join Vᶜ (Loop v n) K) (Book (Loop v n) K V a₁ a₂ D₁) := by
  let R₀ := Rem (Loop v n) a₁ a₂
  let J := join Vᶜ R₀ K
  let X := fun i => join Vᶜ (E (a₁ i) (a₂ i)) K
  let Y := fun i => double (a₁ i) (a₂ i) (D₁ i)
  let Z := fun i => double (a₁ i) (a₂ i) K
  have d := Loop.basic v n
  have ea (i : ι) : a₁ i ∈ lineV v 0 n := d.2.1 (ed i).2 (.inl rfl)
  have eb (i : ι) : a₂ i ∈ lineV v 0 n := d.2.1 (ed i).2 (.inr rfl)
  have na (i : ι) : a₁ i ∈ Vᶜ := Set.disjoint_left.mp dis (ea i)
  have nb (i : ι) : a₂ i ∈ Vᶜ := Set.disjoint_left.mp dis (eb i)
  have dd : Down J := by
    apply Down.join _ hd
    intro s t hs ht
    exact ⟨d.1 hs.1 ht,fun i hi hj => hs.2 i (ht hi) (ht hj)⟩
  have onJ : On J (V ∪ lineV v 0 n) := by
    intro s hs u hu
    by_cases h : u ∈ V
    · exact .inl h
    exact .inr (d.2.1 hs.1.1 ⟨hu,h⟩)
  have onX (i) : On (X i) (V ∪ insert (a₁ i) (insert (a₂ i) (P i))) := by
    intro s hs u hu
    by_cases h : u ∈ V
    · exact .inl h
    have he : u = a₁ i ∨ u = a₂ i := hs.1 ⟨hu,h⟩
    exact .inr (he.imp_right Or.inl)
  have onY (i) : On (Y i) (V ∪ insert (a₁ i) (insert (a₂ i) (P i))) := by
    have ho := (ds i).boundV.mono (T := V ∪ insert (a₁ i) (insert (a₂ i) (P i)))
      (by intro x hx; rcases hx with h|h; exact .inl h;exact .inr (.inr (.inr h)))
    exact (ho.cone (.inr (.inl rfl))).union (ho.cone (.inr (.inr (.inl rfl))))
  have vv (i j) (hne : i ≠ j) {s : Set A}
      (h1 : s ⊆ V ∪ insert (a₁ i) (insert (a₂ i) (P i)))
      (h2 : s ⊆ V ∪ insert (a₁ j) (insert (a₂ j) (P j))) : s ⊆ V := by
    intro x hx
    by_contra h
    exact Set.disjoint_left.mp (sep i j hne) ((h1 hx).resolve_left h) ((h2 hx).resolve_left h)
  have zi (i) {s : Set A} (h : s ∈ K) : s ∈ Z i := .inl (conemem h hd _)
  have xv (i) {s : Set A} (h : s ∈ X i) (t : s ⊆ V) : s ∈ K := by
    have he : s \ Vᶜ = s := by rw [Set.sdiff_eq,compl_compl,Set.inter_eq_left.mpr t]
    exact he ▸ (show s \ Vᶜ ∈ K from h.2)
  have yv (i) {s : Set A} (h : s ∈ Y i) (t : s ⊆ V) : s ∈ K ∨ s ⊆ F i := by
    apply (ds i).publicFace _ t
    rcases h with h|h
    · exact cone_out h (fun e => na i (t e))
    exact cone_out h (fun e => nb i (t e))
  have pairX : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ Finset.univ, i ≠ j →
      Meet (X i) (X j) (Z i) (Z j) := by
    intro i _ j _ ne s hs ht
    have h := xv i hs (vv i j ne (onX i hs) (onX j ht))
    exact ⟨zi _ h,zi _ h⟩
  have pairY : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ Finset.univ, i ≠ j →
      Meet (Y i) (Y j) (Z i) (Z j) := by
    intro i _ j _ ne s hs ht
    have t := vv i j ne (onY i hs) (onY j ht)
    have h : s ∈ K := by
      rcases yv i hs t with e|e
      · exact e
      rcases yv j ht t with f|f
      · exact f
      exact small _ t (one i j ne _ e f)
    exact ⟨zi _ h,zi _ h⟩
  have glued := Panel.many Finset.univ X Y Z (fun i _ => ps i) pairX pairY
  simp only [Finset.mem_univ,Set.iUnion_true] at glued
  have eq : join Vᶜ (Loop v n) K = (⋃ i, X i) ∪ J := by
    ext s
    constructor
    · intro hs
      by_cases hh : ∀ i, a₁ i ∈ s ∩ Vᶜ → a₂ i ∉ s ∩ Vᶜ
      · exact .inr ⟨⟨hs.1,hh⟩,hs.2⟩
      push Not at hh
      obtain ⟨i,hi,hj⟩ := hh
      exact .inl (Set.mem_iUnion.mpr ⟨i,edge_max hs.1 (ed i).1 hi hj,hs.2⟩)
    rintro (hs|hs)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
      exact ⟨d.1 (ed i).2 hi.1,hi.2⟩
    exact ⟨hs.1.1,hs.2⟩
  rw [eq]
  refine glued.rel.union (Rel.refl dd Set.univ) ?_ ?_ (by simp) (by simp)
  · intro s hs ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
    refine ⟨Set.mem_iUnion.mpr ⟨i,?_⟩,trivial⟩
    change s ∈ join Vᶜ (E (a₁ i) (a₂ i)) K at hi
    rw [join_E (na i) (nb i) (by simpa using hv)] at hi
    by_cases e : a₁ i ∈ s
    · have hn : a₂ i ∉ s := fun h => ht.1.2 i ⟨e,na i⟩ ⟨h,nb i⟩
      exact .inl (cone_out (s := s \ {a₁ i}) (a := a₂ i) (K := K) hi (fun h => hn h.1))
    exact .inr (cone_out hi e)
  intro s hs ht
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
  refine ⟨Set.mem_iUnion.mpr ⟨i,?_⟩,trivial⟩
  have key {a : A} (ha : a ∈ Vᶜ) (hi : s ∈ cone a (D₁ i)) : s ∈ cone a K := by
    have hh : s \ {a} ⊆ V := by
      intro u hu
      by_contra h
      exact Set.disjoint_left.mp (priv i) (((ds i).boundV hi hu).resolve_left h) ((onJ ht hu.1).resolve_left h)
    have e : s \ Vᶜ = s \ {a} := by
      ext u
      exact ⟨fun h => ⟨h.1,fun he => h.2 ((mem_singleton_iff.mp he).symm ▸ ha)⟩,
        fun h => ⟨h.1,fun he => he (hh h)⟩⟩
    change s \ {a} ∈ K
    rw [← e];exact ht.2
  exact Or.imp (key (na i)) (key (nb i)) hi
end Assembly

/- 每个圆周的非负权重锥参数化为平面。两个平面的直积给出三维球面的锥。 -/
def Chart (K : Family A) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  ∃ f : G → W A, Continuous f ∧ Injective f ∧ (∀ x, f x ∈ R K) ∧
    (∀ y ∈ R K, ∃ x, f x = y) ∧ ∀ (x : G) (r : ℝ), 0 < r → f (r • x) = r • f x

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma Chart.move (u : Chart K G) (h : Rel K L B) : Chart L G := by
  obtain ⟨p,c,i,r,s,t⟩ := u
  obtain ⟨f,g,h,k,_⟩ := h
  refine ⟨f ∘ p,h.cont.comp_continuous c (fun x => r x),?_,fun x => h.map (r x),?_,?_⟩
  · exact fun x y e => i (h.inv.injOn (r x) (r y) e)
  · intro y hy
    obtain ⟨x,hx⟩ := s _ (k.map hy)
    exact ⟨x,(congrArg f hx).trans (k.inv hy)⟩
  intro x l hl
  simp only [comp_apply,t x l hl,h.hom (r x) hl]

set_option maxHeartbeats 1600000 in
lemma Chart.join (u : Chart K G) (w : Chart L H) (hk : On K S) (hl : On L Sᶜ) :
    Chart (join S K L) (G × H) := by
  obtain ⟨p,c,i,r,s,t⟩ := u
  obtain ⟨q,d,j,m,n,z⟩ := w
  let f := fun x : G × H => fun a => if a ∈ S then p x.1 a else q x.2 a
  have pp (x : G × H) : cut S (f x) = p x.1 := by
    ext a; by_cases ha : a ∈ S
    · simp [cut,f,ha]
    have e : p x.1 a = 0 := not_ne_iff.mp (fun h => ha (hk (r _).2 h))
    simp [cut,ha,e]
  have qq (x : G × H) : cut Sᶜ (f x) = q x.2 := by
    ext a; by_cases ha : a ∈ S
    · have e : q x.2 a = 0 := not_ne_iff.mp (fun h => hl (m _).2 h ha)
      simp [cut,ha,e]
    simp [cut,f,ha]
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · apply continuous_pi
    intro a; by_cases ha : a ∈ S
    · simp only [f,if_pos ha]
      exact (continuous_apply a).comp (c.comp continuous_fst)
    simp only [f,if_neg ha]
    exact (continuous_apply a).comp (d.comp continuous_snd)
  · intro x y e
    exact Prod.ext (i (by rw [← pp x,← pp y,e])) (j (by rw [← qq x,← qq y,e]))
  · intro x
    have he (T : Set A) : support (f x) ∩ T = support (cut T (f x)) := by
      ext a; by_cases h : a ∈ T <;> simp [cut,h]
    refine ⟨fun a => ?_,?_,?_⟩
    · change 0 ≤ if a ∈ S then _ else _
      split <;> [exact (r _).1 a;exact (m _).1 a]
    · rw [he S,pp];exact (r _).2
    rw [Set.sdiff_eq,he Sᶜ,qq]; exact (m _).2
  · intro y hy
    obtain ⟨a,ha⟩ := s _ (cut_mem hy)
    rw [join_comm] at hy
    obtain ⟨b,hb⟩ := n _ (cut_mem hy)
    refine ⟨(a,b),?_⟩
    ext k; by_cases h : k ∈ S <;> simp [f,h,ha,hb,cut]
  intro x l hl
  ext a; by_cases h : a ∈ S <;> simp [f,h,t _ l hl,z _ l hl]

abbrev Plane := ℝ × ℝ

set_option maxHeartbeats 1600000 in
lemma chartBd (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Chart (Bd a b c) Plane := by
  let m := fun p : Plane => min (min p.1 p.2) 0
  let f := fun p : Plane => fun i : A =>
    if i = a then p.1 - m p else if i = b then p.2 - m p else if i = c then -m p else 0
  have fa (p) : f p a = p.1 - m p := by simp [f]
  have fb (p) : f p b = p.2 - m p := by simp [f,hab.symm]
  have fc (p) : f p c = -m p := by simp [f,hac.symm,hbc.symm]
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · apply continuous_pi
    intro i
    unfold f m
    by_cases hi : i = a
    · simp only [if_pos hi];fun_prop
    by_cases hj : i = b
    · simp only [if_neg hi,if_pos hj];fun_prop
    by_cases hk : i = c
    · simp only [if_neg hi,if_neg hj,if_pos hk];fun_prop
    simp only [if_neg hi,if_neg hj,if_neg hk];fun_prop
  · intro p q e
    have ea := congrFun e a
    have eb := congrFun e b
    have ec := congrFun e c
    rw [fa,fa] at ea
    rw [fb,fb] at eb
    rw [fc,fc] at ec
    exact Prod.ext (by linarith) (by linarith)
  · intro p
    have h₁ : m p ≤ p.1 := (min_le_left _ _).trans (min_le_left _ _)
    have h₂ : m p ≤ p.2 := (min_le_left _ _).trans (min_le_right _ _)
    have h₃ : m p ≤ 0 := min_le_right _ _
    have he : support (f p) ⊆ ({a,b,c} : Set A) := by
      intro i hi;by_contra hn;simp at hn;exact hi (by simp [f,hn.1,hn.2.1,hn.2.2])
    refine ⟨fun i => ?_,?_⟩
    · change 0 ≤ f p i
      unfold f;split_ifs <;> linarith
    have hz : f p a = 0 ∨ f p b = 0 ∨ f p c = 0 := by
      rw [fa,fb,fc]; unfold m;rcases le_total p.1 p.2 with h|h
      · rw [min_eq_left h];rcases le_total p.1 0 with u|u
        · simp [min_eq_left u]
        simp [min_eq_right u]
      rw [min_eq_right h];rcases le_total p.2 0 with u|u
      · simp [min_eq_left u]
      simp [min_eq_right u]
    simp only [Bd,E,Flat,Set.mem_union,Set.mem_ofPred_eq,Set.subset_def,mem_support,
      Set.mem_insert_iff,Set.mem_singleton_iff] at he ⊢
    grind
  · intro w hw
    have u : 0 ≤ w a := hw.1 _
    have v : 0 ≤ w b := hw.1 _
    have t : 0 ≤ w c := hw.1 _
    have z : w a = 0 ∨ w b = 0 ∨ w c = 0 := by
      have hh := hw.2
      simp [Bd,E,Flat,Set.subset_def] at hh
      grind
    let p : Plane := (w a - w c,w b - w c)
    have hm : m p = -w c := by
      dsimp [p,m]
      apply le_antisymm
      · rcases z with e|e|e
        · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
        · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
        exact (min_le_right _ _).trans (by linarith)
      exact le_min (le_min (by linarith) (by linarith)) (by linarith)
    refine ⟨p,?_⟩
    ext i
    by_cases hi : i = a
    · rw [hi,fa,hm];dsimp [p];ring
    by_cases hj : i = b
    · rw [hj,fb,hm];dsimp [p];ring
    by_cases hk : i = c
    · rw [hk,fc,hm,neg_neg]
    have he : w i = 0 := by
      by_contra e
      have hh := hw.2
      rcases hh with (hh|hh)|hh <;> have := hh (show i ∈ support w from e) <;> simp_all only
        [Set.mem_insert_iff,Set.mem_singleton_iff,or_self]
    simp [f,hi,hj,hk,he]
  intro p r hr
  have hm : m (r • p) = r * m p := by
    change min (min (r * p.1) (r * p.2)) 0 = r * min (min p.1 p.2) 0
    rw [mul_min_of_nonneg _ _ hr.le,mul_min_of_nonneg _ _ hr.le,mul_zero]
  ext i
  simp only [f,hm,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

lemma loop_chart [Fintype A] (h : Distinct v n) (hn : 6 ≤ n) : Chart (Loop v n) Plane := by
  obtain ⟨_,_,_,_,_,_,d,e,_⟩ := divide h (by decide : 0 < 1) (by decide : 1+1 < 3)
    (by decide : 3+1 < 5) (by omega)
  rw [e]
  exact (chartBd d.ab.ne d.bc.ne d.ca.ne.symm).move d.collapse.symm

def actual {n : ℕ} (K : Family (Fin n)) : Set (Finset (Fin n)) :=
  {s | s.Nonempty ∧ (s : Set (Fin n)) ∈ K}

lemma actual_complex {K : Family (Fin n)} (h : Down K) : IsSimplicialComplex (actual K) :=
  ⟨fun _ hs => hs.1,fun _ hs _ ht u => ⟨ht,h hs.2 u⟩⟩

set_option maxHeartbeats 1600000 in
lemma actual_real {K : Family (Fin n)} (h : Down K) {x : W (Fin n)} :
    x ∈ realization (actual K) ↔ x ∈ R K ∧ ∑ i, x i = 1 := by
  let e := fun i : Fin n => (Pi.single i (1 : ℝ) : W (Fin n))
  constructor
  · intro hx
    obtain ⟨s,hs,ht⟩ := Set.mem_iUnion₂.mp hx
    change x ∈ convexHull ℝ (e '' (s : Set (Fin n))) at ht
    have hp : x ∈ stdSimplex ℝ (Fin n) := by
      apply convexHull_min _ (convex_stdSimplex ℝ (Fin n)) ht
      rintro _ ⟨i,_,rfl⟩
      exact single_mem_stdSimplex ℝ i
    refine ⟨⟨hp.1,h hs.2 ?_⟩,hp.2⟩
    intro i hi
    by_contra hn
    have sub : convexHull ℝ (e '' (s : Set (Fin n))) ⊆ {y | y i = 0} := by
      apply convexHull_min
      · rintro _ ⟨j,hj,rfl⟩
        have ne : i ≠ j := fun he => hn (he.symm ▸ hj)
        simp [e,Pi.single_eq_of_ne ne]
      intro y hy z hz a b _ _ _
      change y i = 0 at hy
      change z i = 0 at hz
      change (a • y + b • z) i = 0
      simp [hy,hz]
    exact hi (sub ht)
  rintro ⟨hx,hs⟩
  let s := (support x).toFinset
  have he : ∀ i, i ∈ s ↔ x i ≠ 0 := by simp [s]
  have hsum : ∑ i ∈ s, x i = 1 :=
    (Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => not_ne_iff.mp (mt (he i).mpr hi))).trans hs
  have hn : s.Nonempty := by
    by_contra hh
    simp [Finset.not_nonempty_iff_eq_empty.mp hh] at hsum
  refine Set.mem_iUnion₂.mpr ⟨s,⟨hn,by simpa [s] using hx.2⟩,?_⟩
  have hh := s.centerMass_mem_convexHull (R := ℝ) (w := x) (z := e)
    (s := e '' (s : Set (Fin n))) (fun i _ => hx.1 _) (by rw [hsum];norm_num)
    (fun i hi => ⟨i,hi,rfl⟩)
  have eq : s.centerMass x e = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [e]
    · intro i _ ne
      simp [e,Pi.single_eq_of_ne ne.symm]
    intro hj
    simp [not_ne_iff.mp (mt (he j).mpr hj)]
  rwa [eq] at hh

abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Sphere := Metric.sphere (0 : Space) 1
/- 归一化非负权重得到连续双射。利用单位球面的紧性得到同胚。 -/
set_option maxHeartbeats 1600000 in
lemma sphere {K : Family (Fin n)} (h : Down K) (p : Chart K (Plane × Plane)) :
    Nonempty (realization (actual K) ≃ₜ Sphere) := by
  obtain ⟨f,hc,hi,hr,hs,ht⟩ := p
  let e : Space ≃L[ℝ] (Plane × Plane) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Space,Plane,Module.finrank_prod])
  let g := f ∘ e
  have hg : Continuous g := hc.comp e.continuous
  have ig : Injective g := hi.comp e.injective
  have gh (x : Space) (r : ℝ) (u : 0 < r) : g (r • x) = r • g x := by
    simp only [g,comp_apply,map_smul,ht _ r u]
  have gz : g 0 = 0 := by
    have he := gh 0 2 (by norm_num)
    rw [smul_zero,two_smul] at he
    exact (add_left_cancel (show g 0 + g 0 = g 0 + 0 by rw [← he,add_zero]))
  let m := fun x : Space => ∑ i, g x i
  have hm : Continuous m := continuous_finsetSum _ (fun i _ => (continuous_apply i).comp hg)
  have hn (x : Sphere) : ‖(x : Space)‖ = 1 := by
    exact (dist_zero_right _).symm.trans (Metric.mem_sphere.mp x.property)
  have pos (x : Sphere) : 0 < m x := by
    have ne : g x ≠ 0 := fun u => by
      have he := hn x
      rw [ig (u.trans gz.symm),norm_zero] at he
      exact zero_ne_one he
    have hx : ∀ i, 0 ≤ g x i := (hr (e x)).1
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun j _ => hx j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hx i) (Ne.symm hi)⟩
  let l : Sphere → realization (actual K) := fun x =>
    ⟨(m x)⁻¹ • g x,(actual_real h).mpr ⟨scaleR (hr _) (inv_pos.mpr (pos x)),by
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ (pos x).ne'⟩⟩
  have lc : Continuous l := by
    exact Continuous.subtype_mk
      (((hm.comp continuous_subtype_val).inv₀ (fun x => (pos x).ne')).smul
        (hg.comp continuous_subtype_val)) _
  have li : Injective l := by
    intro x y he
    have eq : (m x)⁻¹ • g x = (m y)⁻¹ • g y := congrArg Subtype.val he
    rw [← gh _ _ (inv_pos.mpr (pos x)),← gh _ _ (inv_pos.mpr (pos y))] at eq
    have ee := ig eq
    have u := congrArg norm ee
    rw [norm_smul,norm_smul,hn,hn,Real.norm_of_nonneg (inv_pos.mpr (pos x)).le,
      Real.norm_of_nonneg (inv_pos.mpr (pos y)).le,mul_one,mul_one] at u
    rw [← u] at ee
    exact Subtype.ext (smul_right_injective Space (inv_pos.mpr (pos x)).ne' ee)
  have ls : Surjective l := by
    intro y
    obtain ⟨hy,sy⟩ := (actual_real h).mp y.property
    obtain ⟨u,hu⟩ := hs _ hy
    let x := e.symm u
    have he : g x = y.val := by simp [g,x,hu]
    have nx : x ≠ 0 := by
      intro hx
      rw [← he,hx,gz] at sy
      simp at sy
    let z : Sphere := ⟨‖x‖⁻¹ • x,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)⟩
    have he' : g z = ‖x‖⁻¹ • y.val := (gh _ _ (by positivity : 0 < ‖x‖⁻¹)).trans
      (congrArg (fun w : W (Fin n) => ‖x‖⁻¹ • w) he)
    have hz : m z = ‖x‖⁻¹ := by
      simp only [m,he',Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,sy,mul_one]
    refine ⟨z,Subtype.ext ?_⟩
    change (m z)⁻¹ • g z = y.val
    rw [hz,he',inv_smul_smul₀ (by positivity : ‖x‖⁻¹ ≠ 0)]
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective l ⟨li,ls⟩) lc).symm⟩

lemma sorted3 {m : ℕ} {t : Finset (Fin m)} (ht : t.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ t = {a,b,c} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp ht
  have h : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨ (b < c ∧ c < a) ∨
      (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega
  rcases h with u|u|u|u|u|u
  all_goals
    refine ⟨_,_,_,u.1,u.2,?_⟩
    ext; simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto

def idx (i n : ℕ) : Fin (n+1) := ⟨i % (n+1),Nat.mod_lt _ (by omega)⟩
lemma idx_inj {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) (e : idx i n = idx j n) : i = j := by
  have := congrArg Fin.val e
  simpa [idx,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi),Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)] using this

set_option maxHeartbeats 1600000 in
lemma makePage [Fintype A] {m r : ℕ} {v : ℕ → A} (h : Distinct v r) (hr : r = 2*m+6)
    (t : Finset (Fin m)) (ht : t.card = 3)
    (p : Fin 4 → A) (inj : Injective p) (priv : Disjoint (Set.range p) (lineV v 0 r))
    (a b : A) (ha : a ∉ lineV v 0 r) (hb : b ∉ lineV v 0 r)
    (pa : a ∉ Set.range p) (pb : b ∉ Set.range p) (ne : a ≠ b) :
    ∃ D, Sheet (Loop v r) D (lineV v 0 r) (Set.range p)
      ((fun i : Fin m => v (2*i.val+1)) '' (t : Set (Fin m))) ∧
      Panel (join (lineV v 0 r)ᶜ (E a b) (Loop v r)) (double a b D) (double a b (Loop v r)) := by
  obtain ⟨i,j,k,ij,jk,rfl⟩ := sorted3 ht
  obtain ⟨K,L,M,S,T,U,hc,he,hu⟩ := divide h (show 0 < 2*i.val+1 by omega)
    (show 2*i.val+1+1 < 2*j.val+1 by omega) (show 2*j.val+1+1 < 2*k.val+1 by omega) (by omega)
  have out (u : Fin 4) : p u ∉ lineV v 0 r :=
    Set.disjoint_left.mp priv (Set.mem_range_self _)
  have out' (u : Fin 4) : p u ∉ S ∪ T ∪ U := fun hh => out u (hu hh)
  have diff {u w : Fin 4} (ne : u ≠ w) : p u ≠ p w := inj.ne ne
  have sheet := hc.sheet hu (Set.mem_range_self (1 : Fin 4)) (Set.mem_range_self (2 : Fin 4))
    (Set.mem_range_self (3 : Fin 4)) priv.symm
  have d := hc.disk (out' 0) (out' 1) (out' 2) (out' 3) (diff (by decide)) (diff (by decide))
    (diff (by decide)) (diff (by decide)) (diff (by decide)) (diff (by decide))
  rw [← he] at sheet d
  refine ⟨_,?_,page d (by simpa using (Loop.basic v r).2.1) ha hb (out 0) ne
    (fun e => pa ⟨0,e⟩) (fun e => pb ⟨0,e⟩) (sheet.boundV.mono ?_)⟩
  · simpa only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton] using sheet
  intro x hx hh
  rcases hh with e|e
  · subst x;exact Or.elim hx ha pa
  have e' := Set.mem_singleton_iff.mp e
  subst x; exact Or.elim hx hb pb

open Obstruction in
set_option maxHeartbeats 1600000 in
theorem extend : Obstruction.ExtendsInSphere := by
  intro m F hF
  let r := 2*m+6
  let n := 2*Fintype.card (↥F)+6
  let A₀ := Fin (r+1) ⊕ Fin (n+1) ⊕ (↥F × Fin 4)
  let N := Fintype.card A₀
  let e : A₀ ≃ Fin N := Fintype.equivFin _
  let v : ℕ → Fin N := fun i => e (.inl (idx i r))
  let w : ℕ → Fin N := fun i => e (.inr (.inl (idx i n)))
  let p : ↥F → Fin 4 → Fin N := fun t j => e (.inr (.inr (t,j)))
  let u := fun t : ↥F => 2*((Fintype.equivFin ↥F) t).val
  let l := fun t => w (u t)
  let b := fun t => w (u t+1)
  let P := fun t => Set.range (p t)
  let V := lineV v 0 r
  let Z := lineV w 0 n
  let emb := fun i : Fin m => v (2*i.val+1)
  let T := fun t : ↥F => emb '' (t.val : Set (Fin m))
  have hv : Distinct v r := fun _ _ hi hj he => idx_inj hi hj (Sum.inl.inj (e.injective he))
  have hw : Distinct w n := fun _ _ hi hj he => idx_inj hi hj (Sum.inl.inj (Sum.inr.inj (e.injective he)))
  have ie : Injective emb := by
    intro i j hij
    have he := hv (by unfold r;omega : 2*i.val+1 ≤ r) (by unfold r;omega : 2*j.val+1 ≤ r) hij
    omega
  have ip (t : ↥F) : Injective (p t) := fun i j he =>
    congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (e.injective he)))
  have dis : Disjoint Z V := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,he⟩
    cases e.injective he
  have priv (t : ↥F) : Disjoint (P t) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,_,he⟩
    cases Sum.inr.inj (e.injective he)
  have off (t : ↥F) : Disjoint (P t) V := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,_,he⟩
    cases e.injective he
  have bound (t : ↥F) : u t+1 < n := by
    unfold u n
    have := ((Fintype.equivFin ↥F) t).isLt;omega
  have inL (t) : l t ∈ Z := ⟨u t,⟨Nat.zero_le _,by have := bound t;omega⟩,rfl⟩
  have inB (t) : b t ∈ Z := ⟨u t+1,⟨Nat.zero_le _,(bound t).le⟩,rfl⟩
  have ed (t) : l t ≠ b t ∧ ({l t,b t} : Set (Fin N)) ∈ Loop w n := by
    have := bound t
    refine ⟨fun he => ?_,.inl ⟨u t,Nat.zero_le _,by omega,Set.Subset.rfl⟩⟩
    have := hw (by omega : u t ≤ n) (bound t).le he;omega
  have sep (s t : ↥F) (ne : s ≠ t) :
      Disjoint (insert (l s) (insert (b s) (P s))) (insert (l t) (insert (b t) (P t))) := by
    have hs := bound s
    have ht := bound t
    have de : ((Fintype.equivFin ↥F) s).val ≠ ((Fintype.equivFin ↥F) t).val :=
      fun h => ne ((Fintype.equivFin ↥F).injective (Fin.ext h))
    have lt (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : w (u s+i) ≠ w (u t+j) := by
      intro he
      have := hw (by omega : u s+i ≤ n) (by omega : u t+j ≤ n) he
      unfold u at this;omega
    rw [Set.disjoint_left]
    rintro x (rfl|rfl|hx) hy
    · rcases hy with h|h|h
      · exact lt 0 0 (by decide) (by decide) h
      · exact lt 0 1 (by decide) (by decide) h
      exact Set.disjoint_left.mp (priv t) h (inL s)
    · rcases hy with h|h|h
      · exact lt 1 0 (by decide) (by decide) h
      · exact lt 1 1 (by decide) (by decide) h
      exact Set.disjoint_left.mp (priv t) h (inB s)
    rcases hy with rfl|rfl|hy
    · exact Set.disjoint_left.mp (priv s) hx (inL t)
    · exact Set.disjoint_left.mp (priv s) hx (inB t)
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ne (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (e.injective hj.symm))))
  have one (s t : ↥F) (ne : s ≠ t) : ∀ a ⊆ T s, a ⊆ T t → ∀ x ∈ a, ∀ y ∈ a, x = y := by
    intro a ha hb x hx y hy
    obtain ⟨i,hi,rfl⟩ := ha hx
    obtain ⟨j,hj,rfl⟩ := ha hy
    obtain ⟨k,hk,ek⟩ := hb hx
    obtain ⟨z,hz,ez⟩ := hb hy
    exact congrArg emb (hF.2 _ s.property _ t.property (fun he => ne (Subtype.ext he))
      i hi j hj (ie ek ▸ hk) (ie ez ▸ hz))
  choose D ds ps using fun t : ↥F => makePage hv (show r = 2*m+6 from rfl) t.val
    (hF.1 _ t.property) (p t) (ip t) (off t) (l t) (b t)
    (Set.disjoint_left.mp dis (inL t)) (Set.disjoint_left.mp dis (inB t))
    (Set.disjoint_right.mp (priv t) (inL t)) (Set.disjoint_right.mp (priv t) (inB t)) (ed t).1
  have base := Loop.basic v r
  have h := assemble (P := P) (F := T) base.1 base.2.1 base.2.2 dis ed sep priv one ds ps
  have d : Down (Book (Loop w n) (Loop v r) V l b D) := Rel.down (Rel.symm h)
  have c := (loop_chart hw (by unfold n;omega)).join (loop_chart hv (by unfold r;omega))
    ((Loop.basic w n).2.1.mono (S := Z) (T := Vᶜ) (fun _ hx => Set.disjoint_left.mp dis hx))
    (by simpa using base.2.1)
  refine ⟨N,⟨emb,ie⟩,_,actual_complex d,sphere d (c.move h),?_⟩
  intro t ht
  have hn := Finset.card_pos.mp (show 0 < t.card by rw [hF.1 _ ht];decide)
  let i : ↥F := ⟨t,ht⟩
  refine ⟨hn.image _,.inl (Set.mem_iUnion.mpr ⟨i,.inl ?_⟩)⟩
  have hh : (t.image emb : Set (Fin N)) ∈ D i := by
    rw [Finset.coe_image];exact (ds i).has
  have hn' : l i ∉ (t.image emb : Set (Fin N)) := by
    intro he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    exact Set.disjoint_left.mp dis (inL i) ⟨2*j.val+1,⟨Nat.zero_le _,by unfold r;omega⟩,hj⟩
  change (t.image emb : Set (Fin N)) \ {l i} ∈ D i
  rwa [Set.sdiff_singleton_eq_self hn']

end Atlas

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423313.main) :=
  Obstruction.reduction Atlas.extend
