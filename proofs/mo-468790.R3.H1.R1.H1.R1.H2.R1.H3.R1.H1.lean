import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- CurvePeriods.Geometry.Minimum
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Module Filter Real
open scoped Topology Classical
variable {K:Type} [Field K] [NumberField K] {S:Marks K} {d e:Type}
open Gauge
variable [Fintype d] [Fintype e]
private lemma exists_of_center {F G:ℝ→ ℝ} {a b c:ℝ}
    (h:∀ t,0 ≤ t→ F t - (c + G t) ∈ Set.Icc a b) :
    ∃ C:ℝ,∀ t,0 ≤ t→ |F t - G t| ≤ C:= by
  refine ⟨max (-(a+c)) (b+c),fun t ht => ?_⟩
  obtain ⟨h1,h2⟩:= h t ht
  rw [abs_le]
  constructor
  · linarith [le_max_left (-(a+c)) (b+c)]
  · linarith [le_max_right (-(a+c)) (b+c)]
lemma Tests.Spans.logDet_cost [DecidableEq d]
    {v:Place K} {A:Tests K v.Completion (d→ K)} (h:A.Spans) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t →
      |logDet v (A.mag t) (Pi.basisFun K d) - A.cost * t| ≤ C:= by
  obtain ⟨r,hr⟩:= h.exists_optimal' (finrank_fintype_fun_eq_card (η:= d) K).symm
  let b:= Pi.basisFun K d
  let f:= A.row ∘ r
  have hd:(evalMatrix f b).det ≠ 0:= by
    have hli:LinearIndependent v.Completion (A.sub r).matrix.row :=
      (A.sub r).matrix_li_iff.mpr hr.isBasis.2
    rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli
  obtain ⟨c,hc⟩:= hr.pulls.mag_bound
  have main (t) (ht:0 ≤ t) :=
    (h.isGauge t).logDet_weighted b f hd (fun i => A.wt (r i) * t) c
      (fun x i => A.norm_le t (r i) x)
      (fun x u hu hx => (hc t ht x).trans (mul_le_mul_of_nonneg_left
        (Tests.mag_le hu.le (fun i => by
           rw [← le_inv_mul_iff₀ (exp_pos _),← exp_neg]
           exact hx i)) (exp_pos _).le))
  simp_rw [← Finset.sum_mul,hr.sum_eq] at main
  exact exists_of_center main
namespace TestSystem
variable (A:TestSystem S d)
lemma gauge_cost :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t→ |Gauge.cost (A.mag t) - A.cost ⊤ * t| ≤ C:= by
  choose c hc using fun v => (A.spans v).logDet_cost
  refine ⟨∑ v,v.val.weight * c v,fun t ht => ?_⟩
  let b:= Pi.basisFun K d
  have hu (v:Place K) (hv:v ∉ S):logDet v (A.mag t v) b = 0:= by
    have hn:¬ IsArch v:= fun h => hv (S.mem_of_isInf h)
    rw [A.mag_unmarked t hv]
    refine le_antisymm (logDet_sup_le_zero v) ?_
    have hl:= le_logDet_sup (ι:= d) v
    rw [arch_eq_zero hn,mul_zero,neg_zero] at hl
    exact hl
  rw [(A.good t).cost_eq b,S.mean_eq_sum hu,cost_top,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos v.val.weight_pos,mag_marked]
  exact mul_le_mul_of_nonneg_left (hc v t ht) v.val.weight_pos.le
lemma rounds (S:Marks K) (d:Type) [Fintype d] :
    ∃ E,∀ (A:TestSystem S d) t,Rounds (A.mag t) E:= by
  obtain ⟨E,_,_,h⟩:= exists_roundBudget _ S.finite_set
  refine ⟨E,fun A t => h _ (A.mag_nonneg t) ?_⟩
  intro v hv _ x
  rw [A.mag_unmarked t hv]
  exact sup_mem_value v x
variable (t:ℝ)
omit [Fintype d] in
lemma low_eq:A.low t = lowSpan K Set.univ (A.ht t):= by
  funext r
  simp [low,lowSpan]
omit [Fintype d] in
lemma minimum_eq:A.minimum t = Arith.minimum K Set.univ (A.ht t):= by
  funext i
  rw [minimum,Arith.minimum,low_eq]
omit [Fintype d] in
lemma minHeight_eq:minHeight (A.mag t) = A.minimum t:= (A.minimum_eq t).symm
variable [MinkowskiLaws.{0,0}]
lemma discrete:DiscreteCost K Set.univ (A.ht t) :=
  MinkowskiLaws.discrete (A.good t)
lemma minimum_le_iff {i:ℕ} (hi:i < Fintype.card d) {r:ℝ} :
    A.minimum t i ≤ r ↔ i < finrank K (A.low t r):= by
  rw [minimum_eq,low_eq]
  exact (A.discrete t).minimum_le_iff (by rwa [finrank_fintype_fun_eq_card])
lemma minimum_le {r i} (h:i < finrank K (A.low t r)):A.minimum t i ≤ r:= by
  rw [minimum_eq]
  rw [low_eq] at h
  exact (A.discrete t).minimum_le h
lemma lt_finrank {i:ℕ} (hi:i < Fintype.card d) :
    i < finrank K (A.low t (A.minimum t i)) :=
  (A.minimum_le_iff t hi).mp le_rfl
lemma attained (i) (hi:i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i) :=
  ⟨A.lt_finrank t hi,fun _ h => A.minimum_le t h⟩
lemma shortest {x} (hx:x ≠ 0):A.minimum t 0 ≤ A.ht t x:= by
  rw [minimum_eq]
  exact (A.discrete t).minimum_zero_le trivial hx
lemma exists_min_vector {i:ℕ} (hi:i < Fintype.card d) :
    ∃ x,x ≠ 0 ∧ A.ht t x = A.minimum t i:= by
  rw [minimum_eq]
  obtain ⟨x,_,hx⟩:= (A.discrete t).exists_eq (i:= i) (by rwa [finrank_fintype_fun_eq_card])
  exact ⟨x,hx⟩
lemma minimum_mono :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d)) :=
  fun _ _ _ hj hij => A.minimum_le t (hij.trans_lt (A.lt_finrank t hj))
lemma realizes:∃ b,A.Realizes t b:= by
  obtain ⟨b,_,hb⟩:= (A.discrete t).exists_basis (finrank_fintype_fun_eq_card K)
  refine ⟨b,fun i => ?_⟩
  rw [minimum_eq,hb]
lemma minimizing (e:d ≃ Fin (Fintype.card d)):∃ b,A.Minimizes t e b:= by
  obtain ⟨b,hb⟩:= A.realizes t
  refine ⟨b.reindex e.symm,fun i => ?_⟩
  rw [Basis.reindex_apply,Equiv.symm_symm,hb]
lemma low_dim (r) :
    finrank K (A.low t r) = numSlopesLE (Fintype.card d) (A.minimum t) r:= by
  have h:= (A.discrete t).range_filter r
  rw [finrank_fintype_fun_eq_card] at h
  rw [numSlopesLE,minimum_eq,h,Finset.card_range,low_eq]
lemma Realizes.low {A:TestSystem S d} {t b} (h:A.Realizes t b) (r) :
    A.low t r = Submodule.span K (b '' {i | A.minimum t i.val ≤ r}):= by
  rw [low_eq,minimum_eq]
  exact (A.discrete t).lowSpan_eq b (fun _ => trivial)
    (fun i => by rw [h,minimum_eq]) r
lemma uniform_representative (S:Marks K) (d:Type) [Fintype d] :
    ∃ C:ℝ,∀ (A:TestSystem S d) (t:ℝ) (x:d→ K),
      ∃ c:K,c ≠ 0 ∧ c • x ∈ ball (A.mag t) (A.ht t x + C):= by
  obtain ⟨E,hE⟩:= rounds S d
  refine ⟨fieldLoss K + mean E,fun A t x => ?_⟩
  rw [← add_assoc]
  exact MinkowskiLaws.represent (A.good t) (hE A t) x
lemma representative:∃ C:ℝ,∀ (t:ℝ) (x:d→ K),x ≠ 0 →
    ∃ c:K,c ≠ 0 ∧
      (∀ v:Place K,v.IsInf→ A.mag t v (c • x) ≤ exp (A.ht t x + C)) ∧
      (∀ v:Place K,¬ v.IsInf→ A.mag t v (c • x) ≤ 1):= by
  obtain ⟨C,hC⟩:= uniform_representative S d
  refine ⟨C,fun t x _ => ?_⟩
  obtain ⟨c,hc,h⟩:= hC A t x
  refine ⟨c,hc,fun v hv => ?_,fun v hv => ?_⟩ <;> simpa [arch,hv] using h v
lemma minsum :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C:= by
  obtain ⟨C,hC⟩:= A.gauge_cost
  obtain ⟨E,hE⟩:= rounds S d
  refine ⟨(Fintype.card d:ℝ) * loss (Fintype.card d) E + C,fun t ht =>
    (abs_sub_le _ (Gauge.cost (A.mag t)) _).trans (add_le_add ?_ (hC t ht))⟩
  have h:= MinkowskiLaws.sum_minHeight (A.good t) (hE A t)
  rw [finrank_fintype_fun_eq_card,minHeight_eq] at h
  rw [ordinate,abs_of_nonneg h.1]
  exact h.2
lemma minimum_le_add {A B:TestSystem S d} {t u C}
    (h:∀ x,x ≠ 0→ A.ht t x ≤ B.ht u x + C)
    {i} (hi:i < Fintype.card d) :
    A.minimum t i ≤ B.minimum u i + C:= by
  rw [minimum_eq,minimum_eq]
  exact (A.discrete t).minimum_le_add (B.discrete u) (fun x _ => h x)
    (by rwa [finrank_fintype_fun_eq_card])
lemma minimum_lip:∃ C:ℝ,0 ≤ C ∧
    ∀ t u i,i < Fintype.card d→ |A.minimum t i - A.minimum u i| ≤ C * |t - u|:= by
  obtain ⟨C,hC,h⟩:= A.ht_lip
  refine ⟨C,hC,fun t u i hi => ?_⟩
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  refine ⟨minimum_le_add (fun x _ => h t u x) hi,?_⟩
  rw [abs_sub_comm]
  exact minimum_le_add (fun x _ => h u t x) hi
lemma minimum_linear:∃ C:ℝ,0 ≤ C ∧
    ∀ t:ℝ,1 ≤ t→ ∀ i < Fintype.card d,|A.minimum t i| ≤ C * t:= by
  obtain ⟨C,hC,h⟩:= A.minimum_lip
  obtain ⟨D,hD⟩:= (Set.finite_range
    fun i:Fin (Fintype.card d) => |A.minimum 0 i.val|).bddAbove
  refine ⟨C + |D|,add_nonneg hC (abs_nonneg _),fun t ht i hi => ?_⟩
  have hi0:|A.minimum 0 i| ≤ D:= hD ⟨⟨i,hi⟩,rfl⟩
  rw [add_mul]
  specialize h t 0 i hi
  rw [sub_zero,abs_of_nonneg (zero_le_one.trans ht)] at h
  exact (by simpa only [sub_add_cancel] using abs_add_le (A.minimum t i - A.minimum 0 i) (A.minimum 0 i) :
    |A.minimum t i| ≤ |A.minimum t i - A.minimum 0 i| + |A.minimum 0 i|).trans (add_le_add h
    ((hi0.trans (le_abs_self D)).trans (le_mul_of_one_le_right (abs_nonneg _) ht)))
lemma Pulls.minimum_le_add {A:TestSystem S d} {B:TestSystem S e} {f}
    (h:A.Pulls B f) (hf:Function.Injective f) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t→ ∀ i < Fintype.card d,
      B.minimum t i ≤ A.minimum t i + C:= by
  obtain ⟨C,hC⟩:= h.ht_le
  refine ⟨C,fun t ht i hi => B.minimum_le t ((A.lt_finrank t hi).trans_le ?_)⟩
  rw [(Submodule.equivMapOfInjective f hf _).finrank_eq]
  refine Submodule.finrank_mono (low_map_le fun x hx hle =>
    mem_low ((hC t ht x hx).trans (add_le_add hle le_rfl)))
variable (U:Submodule K (d→ K))
public def incl:(Fin (finrank K U)→ K) →ₗ[K] (d→ K) :=
  U.subtype.comp (finBasis K U).equivFun.symm.toLinearMap
section
omit [MinkowskiLaws.{0,0}]
lemma incl_injective:Function.Injective (incl U) :=
  U.subtype_injective.comp (finBasis K U).equivFun.symm.injective
lemma range_incl:LinearMap.range (incl U) = U:= by
  rw [incl,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
public def restrict:TestSystem S (Fin (finrank K U)) :=
  A.comp (incl U) (incl_injective U)
lemma cost_restrict:(A.restrict U).cost ⊤ = A.cost U:= by
  rw [restrict,cost_comp_top,range_incl]
lemma DefinedOver.restrict {A:TestSystem S d} {E} (h:A.DefinedOver E)
    (U:Submodule K (d→ K)):(A.restrict U).DefinedOver E:= h.comp _ (incl_injective U)
lemma pulls_incl:(A.restrict U).Pulls A (incl U):= A.pulls_comp _ (incl_injective U)
lemma restrict_ht_le :
    ∃ C:ℝ,∀ t x,x ≠ 0→ (A.restrict U).ht t x ≤ A.ht t (incl U x) + C:= by
  obtain ⟨g,hg⟩:= (incl U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (incl_injective U))
  have hgi (x):g (incl U x) = x:= LinearMap.congr_fun hg x
  obtain ⟨C,hC⟩:= A.ht_map_le (A.restrict U) g
    (fun _ y => incl U (g y) = y) (fun v => ⟨0,fun t y hy => by
      rw [exp_zero,one_mul]
      change (A.test v).mag t (incl U (g y)) ≤ _
      rw [hy]⟩)
  refine ⟨C,fun t x hx => ?_⟩
  specialize hC t (incl U x)
  rw [hgi] at hC
  exact hC rfl hx
lemma low_le_map_restrict :
    ∃ C:ℝ,∀ t r,A.low t r ≤ U →
      A.low t r ≤ ((A.restrict U).low t (r + C)).map (incl U):= by
  obtain ⟨C,hC⟩:= A.restrict_ht_le U
  refine ⟨C,fun t r h => low_le fun x hx hle => ?_⟩
  have hxU:= h (mem_low hle)
  rw [← range_incl U] at hxU
  obtain ⟨y,rfl⟩:= hxU
  have hy:y ≠ 0:= by rintro rfl; exact hx (map_zero _)
  exact ⟨y,mem_low ((hC t y hy).trans (add_le_add hle le_rfl)),rfl⟩
end
lemma low_top {r} (h:∀ i < Fintype.card d,A.minimum t i ≤ r) :
    A.low t r = ⊤:= by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_fintype_fun_eq_card]
  by_contra! hc
  exact lt_irrefl _ ((A.minimum_le_iff t hc).mp (h _ hc))
lemma minimum_le_restrict :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t→ ∀ i < finrank K U,
      A.minimum t i ≤ (A.restrict U).minimum t i + C:= by
  simpa only [Fintype.card_fin] using (A.pulls_incl U).minimum_le_add (incl_injective U)
lemma restrict_minimum_le :
    ∃ C:ℝ,∀ t i,i < Fintype.card d→ A.low t (A.minimum t i) ≤ U →
      (A.restrict U).minimum t i ≤ A.minimum t i + C:= by
  obtain ⟨C,hC⟩:= A.low_le_map_restrict U
  refine ⟨C,fun t i hi h => (A.restrict U).minimum_le t ?_⟩
  exact (A.lt_finrank t hi).trans_le ((Submodule.finrank_mono (hC _ _ h)).trans
    (Submodule.finrank_map_le ..))
end TestSystem
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Slopes
section
section
noncomputable section
namespace OAT.CurvePeriods
open Finset
variable {γ β:ℕ→ ℝ} {n k:ℕ} {s:ℝ}
@[simp] lemma ordinate_zero (γ:ℕ→ ℝ):ordinate γ 0 = 0:= by simp [ordinate]
lemma ordinate_succ (γ:ℕ→ ℝ) (i:ℕ) :
    ordinate γ (i+1) = ordinate γ i + γ i :=
  sum_range_succ _ _
lemma ordinate_eq_fin (γ:ℕ→ ℝ) (k:ℕ) :
    ordinate γ k = ∑ i:Fin k,γ i :=
  (Fin.sum_univ_eq_sum_range γ k).symm
lemma ordinate_injective {n:ℕ}
    (h:∀ k ≤ n,ordinate γ k = ordinate β k) {i:ℕ} (hi:i < n):γ i = β i:= by
  have hx:= h (i+1) hi
  rwa [ordinate_succ,ordinate_succ,h i hi.le,add_right_inj] at hx
lemma exists_vertex_max (γ:ℕ→ ℝ) {f:ℕ→ ℝ}
    (hf:MonotoneOn (fun i => f (i+1) - f i) (Set.Iio n)) :
    ∃ k,IsVertex n γ k ∧ ∀ i ≤ n,f i - ordinate γ i ≤ f k - ordinate γ k:= by
  let g i:= f i - ordinate γ i
  obtain ⟨j,hj,hmax⟩:= (range (n+1)).exists_max_image g ⟨0,by simp⟩
  let S:= (range (n+1)).filter fun i => g i = g j
  have hS:S.Nonempty:= ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  let k:= S.min' hS
  have hk:k ∈ S:= min'_mem S hS
  obtain ⟨hkr,hg⟩:= mem_filter.mp hk
  have hle:= mem_range.mp hkr
  have hmg (i) (hi:i ≤ n):g i ≤ g k :=
    (hmax i (mem_range.mpr (by omega))).trans hg.ge
  refine ⟨k,⟨by omega,?_⟩,hmg⟩
  by_cases hz:k = 0
  · exact .inl hz
  right
  by_cases hn:k = n
  · exact .inl hn
  right
  have h0:g (k-1) < g k:= by
    refine lt_of_le_of_ne (hmg _ (by omega)) fun he => ?_
    have hm:k-1 ∈ S:= mem_filter.mpr ⟨mem_range.mpr (by omega),he.trans hg⟩
    have:k ≤ k-1:= S.min'_le _ hm
    omega
  have h1:= hmg (k+1) (by omega)
  have h2:f (k-1+1) - f (k-1) ≤ f (k+1) - f k :=
    hf (show k-1 < n by omega) (show k < n by omega) (by omega)
  unfold g at h0 h1
  have hh:= ordinate_succ γ (k-1)
  rw [show k-1+1 = k by omega] at hh h2
  rw [ordinate_succ] at h1
  linarith only [h0,h1,h2,hh]
lemma ordinate_le (hb:MonotoneOn β (Set.Iio n))
    (h:∀ k,IsVertex n γ k→ ordinate β k ≤ ordinate γ k) {i} (hi:i ≤ n) :
    ordinate β i ≤ ordinate γ i:= by
  obtain ⟨k,hk,hm⟩:= exists_vertex_max γ (n:= n) (f:= ordinate β) (by
    simpa [ordinate_succ] using hb)
  exact sub_nonpos.mp ((hm i hi).trans (sub_nonpos.mpr (h k hk)))
lemma IsLowerPolygon.maximal {K d:Type} [Field K] [Fintype d]
    {c:Submodule K (d→ K)→ ℝ} (h:IsLowerPolygon c γ)
    {f:ℕ→ ℝ}
    (hf:MonotoneOn (fun i => f (i+1) - f i) (Set.Iio (Fintype.card d)))
    (hle:∀ W:Submodule K (d→ K),f (Module.finrank K W) ≤ c W) {k} (hk:k ≤ Fintype.card d) :
    f k ≤ ordinate γ k:= by
  obtain ⟨j,hj,hm⟩:= exists_vertex_max γ hf
  obtain ⟨W,hW,e⟩:= h.attains hj
  exact sub_nonpos.mp ((hm k hk).trans (sub_nonpos.mpr (by rw [← e,← hW]; exact hle W)))
lemma numSlopesLE_le (n) (γ) (s):numSlopesLE n γ s ≤ n:= by
  unfold numSlopesLE
  exact (card_filter_le ..).trans (card_range _).le
lemma lt_numSlopesLE (h:MonotoneOn γ (Set.Iio n)) {i} :
    i < numSlopesLE n γ s ↔ i < n ∧ γ i ≤ s:= by
  let S:= (range n).filter (γ · ≤ s)
  constructor
  · intro hi
    have hi':= hi.trans_le (numSlopesLE_le ..)
    refine ⟨hi',le_of_not_gt (fun hgt => ?_)⟩
    have:S ⊆ range i:= by
      intro j hj
      obtain ⟨hn,hj⟩:= mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hji =>
        hgt.not_ge ((h hi' (mem_range.mp hn) hji).trans hj))
    exact hi.not_ge ((card_le_card this).trans (card_range _).le)
  · rintro ⟨hi,hγ⟩
    have:range (i+1) ⊆ S:= by
      intro j hj
      have hji:j ≤ i:= Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hn:= hji.trans_lt hi
      exact mem_filter.mpr ⟨mem_range.mpr hn,(h hn hi hji).trans hγ⟩
    exact (card_range _).ge.trans (card_le_card this)
lemma numSlopesLE_eq_iff (h:MonotoneOn γ (Set.Iio n)) (hk:k ≤ n) :
    numSlopesLE n γ s = k ↔ (∀ i < n,γ i ≤ s ↔ i < k):= by
  constructor
  · rintro rfl i hi
    rw [lt_numSlopesLE h,and_iff_right hi]
  · intro hi
    have he:(range n).filter (γ · ≤ s) = range k:= by
      ext i
      simp only [mem_filter,mem_range]
      by_cases h':i < n
      · exact (and_iff_right h').trans (hi i h')
      · exact iff_of_false (fun h'' => h' h''.1) (fun h'' => h' (h''.trans_le hk))
    rw [numSlopesLE,he,card_range]
lemma numSlopesLE_vertex (h:MonotoneOn γ (Set.Iio n)) (s) :
    IsVertex n γ (numSlopesLE n γ s):= by
  have hk:= numSlopesLE_le n γ s
  refine ⟨hk,?_⟩
  by_cases hz:numSlopesLE n γ s = 0
  · exact .inl hz
  right
  rcases hk.eq_or_lt with he | hn
  · exact .inl he
  right
  exact lt_of_le_of_lt ((lt_numSlopesLE (s:= s) h).mp (by omega)).2
    (lt_of_not_ge fun h' => lt_irrefl _ ((lt_numSlopesLE h).mpr ⟨hn,h'⟩))
lemma IsVertex.exists_cut (h:IsVertex n γ k) (hm:MonotoneOn γ (Set.Iio n)) :
    ∃ s,numSlopesLE n γ s = k:= by
  obtain ⟨hk,hv⟩:= h
  by_cases hz:k = 0
  · subst k
    obtain ⟨s,hs⟩:= exists_lt (γ 0)
    exact ⟨s,(numSlopesLE_eq_iff hm hk).mpr fun i hi =>
      iff_of_false (hs.trans_le (hm ((Nat.zero_le i).trans_lt hi) hi (Nat.zero_le _))).not_ge
        (Nat.not_lt_zero _)⟩
  have hpos:k - 1 < n:= by omega
  refine ⟨γ (k - 1),(numSlopesLE_eq_iff hm hk).mpr fun i hi => ?_⟩
  constructor
  · intro hi'
    by_contra! hk'
    have hkn:= hk'.trans_lt hi
    exact ((hv.resolve_left hz).resolve_left hkn.ne).not_ge ((hm hkn hi hk').trans hi')
  · exact fun _ => hm hi hpos (by omega)
lemma gap_after (γ:ℕ→ ℝ) (n:ℕ) (s:ℝ) :
    ∃ u,s < u ∧ ∀ i < n,s < γ i→ u ≤ γ i:= by
  let S:= (range n).filter (fun i => s < γ i)
  by_cases h:S.Nonempty
  · obtain ⟨j,hj,hmin⟩:= S.exists_min_image γ h
    exact ⟨γ j,(mem_filter.mp hj).2,fun i hi hi' =>
      hmin i (mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩)⟩
  · obtain ⟨u,hu⟩:= exists_gt s
    exact ⟨u,hu,fun i hi hi' => False.elim (h ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩)⟩
public def posSum (γ:ℕ→ ℝ) (n:ℕ) (s:ℝ):= ∑ i ∈ range n,max (s - γ i) 0
private lemma threshold_sum (γ:ℕ→ ℝ) (s:ℝ) (hk:k ≤ n) :
    s * k - ordinate γ k =
      ∑ i ∈ range n,if i < k then s - γ i else 0:= by
  have:(range n).filter (· < k) = range k:= by
    ext i; simp only [mem_filter,mem_range]; omega
  rw [← sum_filter,this,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm]
  rfl
private lemma threshold_le (γ:ℕ→ ℝ) (s:ℝ) (i k:ℕ) :
    (if i < k then s - γ i else 0) ≤ max (s - γ i) 0:= by
  split
  · exact le_max_left ..
  · exact le_max_right ..
lemma le_posSum (γ:ℕ→ ℝ) (s:ℝ) (hk:k ≤ n) :
    s * k - ordinate γ k ≤ posSum γ n s:= by
  rw [threshold_sum _ _ hk]
  exact sum_le_sum fun i _ => threshold_le ..
lemma eq_posSum_iff (hk:k ≤ n) :
    s * k - ordinate γ k = posSum γ n s ↔
      ∀ i < n,if i < k then γ i ≤ s else s ≤ γ i:= by
  rw [threshold_sum _ _ hk,posSum,sum_eq_sum_iff_of_le (fun i _ => threshold_le ..)]
  simp only [mem_range]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  split <;> rw [eq_comm] <;> simp
lemma posSum_eq (h:MonotoneOn γ (Set.Iio n)) (s:ℝ) :
    posSum γ n s = s * numSlopesLE n γ s - ordinate γ (numSlopesLE n γ s):= by
  symm
  rw [eq_posSum_iff (numSlopesLE_le ..)]
  intro i hi
  split
  · exact ((lt_numSlopesLE h).mp ‹_›).2
  · exact le_of_not_ge fun hs => (by assumption:¬ _) ((lt_numSlopesLE h).mpr ⟨hi,hs⟩)
section
open Module
variable {K d:Type} [Field K] [Fintype d] {c:Submodule K (d→ K)→ ℝ}
  {W U:Submodule K (d→ K)}
lemma dim_le (W:Submodule K (d→ K)):finrank K W ≤ Fintype.card d :=
  W.finrank_le.trans (finrank_fintype_fun_eq_card K).le
omit [Fintype d] in
lemma IsLargest.unique (h:IsLargest c s W) (h':IsLargest c s U):W = U :=
  let e:= le_antisymm (h'.le W) (h.le U)
  le_antisymm (h'.greatest e) (h.greatest e.symm)
lemma score_le_posSum (h:ordinate γ (finrank K W) ≤ c W) (s:ℝ) :
    score c s W ≤ posSum γ (Fintype.card d) s :=
  le_trans (sub_le_sub_left h _) (le_posSum _ _ (dim_le W))
lemma of_score_eq_posSum (h:ordinate γ (finrank K W) ≤ c W)
    (he:score c s W = posSum γ (Fintype.card d) s) :
    c W = ordinate γ (finrank K W) ∧
    (∀ i < finrank K W,γ i ≤ s) ∧
    (∀ i < Fintype.card d,finrank K W ≤ i→ s ≤ γ i):= by
  have heq:c W = ordinate γ (finrank K W):= by
    unfold score at he
    linarith [le_posSum γ s (dim_le W)]
  rw [score,heq,eq_posSum_iff (dim_le W)] at he
  exact ⟨heq,fun i hi => by simpa [hi] using he i (hi.trans_le (dim_le W)),
    fun i hi hle => by simpa [hle.not_gt] using he i hi⟩
lemma IsLowerPolygon.score_max (h:IsLowerPolygon c γ) (s:ℝ) :
    IsGreatest (Set.range (score c s)) (posSum γ (Fintype.card d) s):= by
  constructor
  · obtain ⟨W,hW,hc⟩:= h.attains (numSlopesLE_vertex h.mono s)
    exact ⟨W,by rw [score,hW,hc,posSum_eq h.mono]⟩
  · rintro _ ⟨U,rfl⟩
    exact score_le_posSum (h.le U) s
lemma IsLowerPolygon.slope_ne_of_unique (h:IsLowerPolygon c γ)
    (hu:∀ U,W ≠ U→ score c s U < score c s W)
    (i:ℕ) (hi:i < Fintype.card d):γ i ≠ s:= by
  intro he
  have hdim (r:ℝ) (hr:r ≤ s)
      (hg:∀ j < Fintype.card d,γ j < s→ γ j ≤ r) :
      finrank K W = numSlopesLE (Fintype.card d) γ r:= by
    obtain ⟨U,hU,hc⟩:= h.attains (numSlopesLE_vertex h.mono r)
    have hscore:score c s U = posSum γ (Fintype.card d) s:= by
      rw [score,hc,hU,eq_posSum_iff (numSlopesLE_le ..)]
      intro j hj
      split
      · exact ((lt_numSlopesLE h.mono).mp ‹_›).2.trans hr
      · rename_i hk
        exact le_of_not_gt fun hlt => hk ((lt_numSlopesLE h.mono).mpr ⟨hj,hg _ hj hlt⟩)
    have:W = U:= by
      by_contra hne
      exact (hu U hne).not_ge ((score_le_posSum (h.le W) s).trans hscore.ge)
    rwa [this]
  have hlt:i < finrank K W:= by
    rw [hdim s le_rfl (fun _ _ hl => hl.le)]
    exact (lt_numSlopesLE h.mono).mpr ⟨hi,he.le⟩
  obtain ⟨u,hs,hg⟩:= gap_after (fun i => -γ i) (Fintype.card d) (-s)
  have hr:-u < s:= by linarith
  rw [hdim (-u) hr.le (fun j hj hl => by linarith [hg j hj (neg_lt_neg hl)]),
    lt_numSlopesLE h.mono,he] at hlt
  exact hr.not_ge hlt.2
end
open Filter
namespace BoxData.Conclusions
variable {S:Finset Nat.Primes} {d:Type} [Fintype d] {B:BoxData S d}
  {W:Submodule ℚ (d→ ℚ)}
lemma span_of_max (h:B.Conclusions) (hw:∀ U,score B.cost s U ≤ score B.cost s W)
    {r:ℝ} (hr:s < r) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ H in atTop,W ≤ Submodule.span ℚ (cast '' B.box H r (-δ)):= by
  obtain ⟨_,_,hf,_⟩:= h.polygon
  obtain ⟨U,hU⟩:= hf s
  have hle:= hU.greatest (le_antisymm (hU.le W) (hw U))
  obtain ⟨δ,hδ,he⟩:= hU.lower r (fun _ _ hi => hi.trans_lt hr)
  exact ⟨δ,hδ,he.mono fun _ hx => hle.trans hx⟩
lemma span_of_unique (h:B.Conclusions) (hw:∀ U,U ≠ W→ score B.cost s U < score B.cost s W) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ H in atTop,W ≤ Submodule.span ℚ (cast '' B.box H s (-δ)):= by
  obtain ⟨γ,hp,hf,_⟩:= h.polygon
  obtain ⟨U,hU⟩:= hf s
  have:U = W:= by_contra fun hne => (hw U hne).not_ge (hU.le W)
  subst U
  exact hU.lower s (fun i hi hle =>
    hle.lt_of_ne (hp.slope_ne_of_unique (fun U hne => hw U (Ne.symm hne)) i hi))
end BoxData.Conclusions
variable {d:Type} [Fintype d]
public def initialFinset (e:d ≃ Fin n) (k:ℕ):Finset d :=
  univ.filter (fun i => (e i).val < k)
@[simp] lemma mem_initialFinset {e:d ≃ Fin n} {i:d} :
    i ∈ initialFinset e k ↔ (e i).val < k:= by simp [initialFinset]
lemma sum_initialFinset (e:d ≃ Fin n) (γ:ℕ→ ℝ) (hk:k ≤ n) :
    ∑ i ∈ initialFinset e k,γ (e i) = ordinate γ k:= by
  unfold ordinate
  refine sum_bij (fun i _ => (e i).val)
    (fun _ hi => mem_range.mpr (mem_initialFinset.mp hi))
    (fun _ _ _ _ hij => e.injective (Fin.ext hij)) ?_ (fun _ _ => rfl)
  intro j hj
  have hj:= mem_range.mp hj
  exact ⟨e.symm ⟨j,hj.trans_le hk⟩,by simpa,by simp⟩
lemma card_initialFinset (e:d ≃ Fin n) (hk:k ≤ n) :
    (initialFinset e k).card = k:= by
  simpa [ordinate] using sum_initialFinset e (fun _ => 1) hk
lemma sum_gap_of_ne_initial (h:MonotoneOn γ (Set.Iio n)) (e:d ≃ Fin n)
    {I:Finset d} (hI:I.card = k) (hne:I ≠ initialFinset e k) :
    k < n ∧ ordinate γ k + (γ k - γ (k-1)) ≤ ∑ i ∈ I,γ (e i):= by
  classical
  let J:= initialFinset e k
  have hk:k ≤ n:= by simpa [hI,Fintype.card_congr e] using I.card_le_univ
  have he:I.card = J.card:= hI.trans (card_initialFinset e hk).symm
  have hd:(I \ J).Nonempty:= sdiff_nonempty.mpr fun hsub =>
    hne (eq_of_subset_of_card_le hsub he.ge)
  have hn:k < n:= by
    obtain ⟨i,hi⟩:= hd
    exact lt_of_le_of_lt (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2)) (e i).isLt
  have hp:= Nat.sub_le k 1
  have hlo:∑ _i ∈ I \ J,γ k ≤ ∑ i ∈ I \ J,γ (e i) :=
    sum_le_sum fun i hi => h hn (e i).isLt
      (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2))
  have hhi:∑ i ∈ J \ I,γ (e i) ≤ ∑ _i ∈ J \ I,γ (k-1) :=
    sum_le_sum fun i hi => h (e i).isLt (hp.trans_lt hn)
      (by have:= mem_initialFinset.mp (mem_sdiff.mp hi).1; omega)
  refine ⟨hn,?_⟩
  rw [← le_sub_iff_add_le',← sum_initialFinset e γ hk,← sum_sdiff_sub_sum_sdiff]
  refine le_trans ?_ (sub_le_sub hlo hhi)
  rw [sum_const,sum_const,← card_sdiff_comm he,← smul_sub,nsmul_eq_mul]
  have hc:1 ≤ ((I \ J).card:ℝ):= by exact_mod_cast card_pos.mpr hd
  exact le_mul_of_one_le_left (sub_nonneg.mpr (h (hp.trans_lt hn) hn hp)) hc
lemma ordinate_le_sum (h:MonotoneOn γ (Set.Iio n)) (e:d ≃ Fin n)
    {I:Finset d} (hI:I.card = k) :
    ordinate γ k ≤ ∑ i ∈ I,γ (e i):= by
  by_cases he:I = initialFinset e k
  · have hk:k ≤ n:= by simpa [hI,Fintype.card_congr e] using I.card_le_univ
    rw [he,sum_initialFinset _ _ hk]
  · obtain ⟨hk,hl⟩:= sum_gap_of_ne_initial h e hI he
    exact le_trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (h ((Nat.sub_le k 1).trans_lt hk) hk (Nat.sub_le k 1)))) hl
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Polygon
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Module Filter Real
open scoped Topology Classical
variable {K:Type} [Field K] [NumberField K] {S:Marks K} {d e:Type}
section
variable {X:Type*} {l:Filter X} {t:X→ ℝ} {f g:X→ ℝ} {a b:ℝ}
lemma slope_lt_eventually (ht:Tendsto t l atTop)
    (hf:Tendsto (fun x => f x / t x) l (𝓝 a)) (h:a < b) :
    ∀ᶠ x in l,f x < b * t x:= by
  filter_upwards [hf.eventually (gt_mem_nhds h),ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (div_lt_iff₀ hx).mp h
lemma lt_slope_eventually (ht:Tendsto t l atTop)
    (hf:Tendsto (fun x => f x / t x) l (𝓝 a)) (h:b < a) :
    ∀ᶠ x in l,b * t x < f x:= by
  filter_upwards [hf.eventually (lt_mem_nhds h),ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (lt_div_iff₀ hx).mp h
lemma slope_le [l.NeBot] (ht:Tendsto t l atTop)
    (hf:Tendsto (fun x => f x / t x) l (𝓝 a))
    (hg:Tendsto (fun x => g x / t x) l (𝓝 b))
    (C:ℝ) (h:∀ᶠ x in l,f x ≤ g x + C):a ≤ b:= by
  have hu:= hg.add (ht.const_div_atTop C)
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto hf hu ?_
  filter_upwards [h,ht.eventually (eventually_ge_atTop 0)] with x h hx
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hx
lemma slope_congr (ht:Tendsto t l atTop)
    (hg:Tendsto (fun x => g x / t x) l (𝓝 b))
    (C:ℝ) (h:∀ᶠ x in l,|f x - g x| ≤ C) :
    Tendsto (fun x => f x / t x) l (𝓝 b):= by
  have hs:Tendsto (fun x => f x / t x - g x / t x) l (𝓝 0):= by
    refine squeeze_zero_norm' ?_ (ht.const_div_atTop C)
    filter_upwards [h,ht.eventually (eventually_ge_atTop 0)] with x h hx
    rw [norm_eq_abs,← sub_div,abs_div,abs_of_nonneg hx]
    exact div_le_div_of_nonneg_right h hx
  simpa only [sub_add_cancel,zero_add] using hs.add hg
lemma slope_linear (ht:Tendsto t l atTop) (b:ℝ) :
    Tendsto (fun x => b * t x / t x) l (𝓝 b) :=
  tendsto_const_nhds.congr'
    ((ht.eventually (eventually_gt_atTop 0)).mono
      fun _ hx => (mul_div_cancel_right₀ b hx.ne').symm)
lemma slope_ordinate {f:X→ ℕ→ ℝ} {α:ℕ→ ℝ} {k:ℕ}
    (h:∀ i < k,Tendsto (fun x => f x i / t x) l (𝓝 (α i))) :
    Tendsto (fun x => ordinate (f x) k / t x) l (𝓝 (ordinate α k)):= by
  simp_rw [ordinate,Finset.sum_div]
  exact tendsto_finsetSum _ (fun i hi => h i (Finset.mem_range.mp hi))
end
namespace TestSystem
variable [Fintype d] {A:TestSystem S d} {t u:ℕ→ ℝ} {α β γ:ℕ→ ℝ}
lemma Profile.ordinate_limit (h:A.Profile t α) {k:ℕ} (hk:k ≤ Fintype.card d) :
    Tendsto (fun n => ordinate (A.minimum (t n)) k / t n) atTop (𝓝 (ordinate α k)) :=
  slope_ordinate fun i hi => h.tendsto i (hi.trans_le hk)
lemma Profile.comp (h:A.Profile t α) {φ:ℕ→ ℕ} (hφ:Tendsto φ atTop atTop) :
    A.Profile (t ∘ φ) α :=
  ⟨h.times.comp hφ,fun i hi => (h.tendsto i hi).comp hφ,h.mono,h.sum⟩
variable [Gauge.MinkowskiLaws.{0,0}]
lemma profile_of_limits (ht:Tendsto t atTop atTop)
    (h:∀ i < Fintype.card d,Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))) :
    A.Profile t α where
  times:= ht
  tendsto:= h
  mono:= by
    intro i hi j hj hij
    refine le_of_tendsto_of_tendsto (h i hi) (h j hj) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (A.minimum_mono (t n) hi hj hij) hn
  sum:= by
    obtain ⟨C,hC⟩:= A.minsum
    refine tendsto_nhds_unique (slope_ordinate h) (slope_congr ht (slope_linear ht _) C ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact hC _ hn
lemma profile (A:TestSystem S d) (ht:Tendsto t atTop atTop) :
    ∃ φ:ℕ→ ℕ,StrictMono φ ∧ ∃ α,A.Profile (t ∘ φ) α:= by
  obtain ⟨C,_,hC⟩:= A.minimum_linear
  let f (n:ℕ) (i:Fin (Fintype.card d)):= A.minimum (t n) i.val / t n
  have hbd:∀ᶠ n in atTop,f n ∈ Set.Icc (fun _ => -C) (fun _ => C):= by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    have hp:0 < t n:= zero_lt_one.trans_le hn
    have hi (i):|f n i| ≤ C:= by
      unfold f
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      exact hC _ hn _ i.isLt
    exact ⟨fun i => (abs_le.mp (hi i)).1,fun i => (abs_le.mp (hi i)).2⟩
  obtain ⟨α,_,φ,hφ,h⟩:= isCompact_Icc.tendsto_subseq' hbd.frequently
  refine ⟨φ,hφ,fun i => if hi:i < Fintype.card d then α ⟨i,hi⟩ else 0,
    profile_of_limits (ht.comp hφ.tendsto_atTop) (fun i hi => ?_)⟩
  rw [dif_pos hi]
  exact tendsto_pi_nhds.mp h ⟨i,hi⟩
lemma exists_profile (A:TestSystem S d):∃ t α,A.Profile t α:= by
  obtain ⟨_,_,α,h⟩:= A.profile tendsto_natCast_atTop_atTop
  exact ⟨_,α,h⟩
lemma HasLimits.profile (h:A.HasLimits γ) (ht:Tendsto t atTop atTop) :
    A.Profile t γ :=
  profile_of_limits ht fun i hi => (h i hi).comp ht
lemma HasLimits.mono (h:A.HasLimits γ) :
    MonotoneOn γ (Set.Iio (Fintype.card d)) :=
  (h.profile tendsto_natCast_atTop_atTop).mono
lemma limit_of_profiles {a:ℝ} {i} (hi:i < Fintype.card d)
    (h:∀ t α,A.Profile t α→ α i = a) :
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 a):= by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨φ,_,α,hα⟩:= A.profile ht
  rw [← h _ _ hα]
  exact ⟨φ,hα.tendsto i hi⟩
lemma converges_of_profile_le
    (h:∀ t u α β,A.Profile t α→ A.Profile u β →
      ∀ i < Fintype.card d,α i ≤ β i) :
    A.Converges:= by
  obtain ⟨t,α,hα⟩:= A.exists_profile
  exact ⟨α,fun i hi => limit_of_profiles hi fun _ _ hβ =>
    le_antisymm (h _ _ _ _ hβ hα i hi) (h _ _ _ _ hα hβ i hi)⟩
lemma divergence (A:TestSystem S d) (h:¬ A.Converges) :
    ∃ (t u:ℕ→ ℝ) (α β:ℕ→ ℝ) (k:ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k:= by
  by_contra hc
  apply h
  have hle {t u α β} (hp:A.Profile t α) (hq:A.Profile u β)
      {i} (hi:i ≤ Fintype.card d):ordinate β i ≤ ordinate α i:= by
    refine ordinate_le hq.mono (fun k hv => ?_) hi
    by_cases hz:k = 0
    · simp [hz]
    by_cases hn:k = Fintype.card d
    · rw [hn,hp.sum,hq.sum]
    exact le_of_not_gt fun hlt => hc ⟨t,u,α,β,k,hp,hq,Nat.pos_of_ne_zero hz,
      lt_of_le_of_ne hv.1 hn,(hv.2.resolve_left hz).resolve_left hn,hlt⟩
  exact converges_of_profile_le fun _ _ _ _ hp hq _ hi =>
    (ordinate_injective (fun k hk => le_antisymm (hle hq hp hk) (hle hp hq hk)) hi).le
variable {U:Submodule K (d→ K)}
lemma Profile.le_restrict (h:A.Profile t α)
    (hr:(A.restrict U).Profile t β) {i} (hi:i < finrank K U) :
    α i ≤ β i:= by
  obtain ⟨C,hC⟩:= A.minimum_le_restrict U
  refine slope_le h.times (h.tendsto i (hi.trans_le (dim_le U)))
    (hr.tendsto i (by rwa [Fintype.card_fin])) C ?_
  filter_upwards [h.times.eventually (eventually_ge_atTop 0)] with n hn
  exact hC _ hn i hi
lemma Profile.le_cost (h:A.Profile t α) (U:Submodule K (d→ K)) :
    ordinate α (finrank K U) ≤ A.cost U:= by
  obtain ⟨φ,hφ,β,hr⟩:= (A.restrict U).profile h.times
  rw [← cost_restrict,← hr.sum,Fintype.card_fin]
  exact Finset.sum_le_sum fun _ hi =>
    (h.comp hφ.tendsto_atTop).le_restrict hr (Finset.mem_range.mp hi)
lemma Profile.first_bound (h:A.Profile t α) (U:Submodule K (d→ K))
    (hu:0 < finrank K U) :
    α 0 ≤ A.cost U / finrank K U:= by
  rw [le_div_iff₀' (by exact_mod_cast hu:(0:ℝ) < finrank K U)]
  have he:(∑ _i ∈ Finset.range (finrank K U),α 0) =
      (finrank K U:ℝ) * α 0:= by simp
  rw [← he]
  refine le_trans ?_ (h.le_cost U)
  refine Finset.sum_le_sum fun i hi => h.mono (show 0 < _ from hu.trans_le (dim_le U))
    (show i < _ from (Finset.mem_range.mp hi).trans_le (dim_le U)) (Nat.zero_le i)
lemma HasLimits.le_cost (h:A.HasLimits γ) (U:Submodule K (d→ K)) :
    ordinate γ (finrank K U) ≤ A.cost U :=
  (h.profile tendsto_natCast_atTop_atTop).le_cost U
lemma HasLimits.restrict (h:A.HasLimits γ)
    (hu:A.cost U = ordinate γ (finrank K U)) :
    (A.restrict U).HasLimits γ:= by
  intro i hi
  refine limit_of_profiles hi fun t β hr => ?_
  have he:ordinate γ (finrank K U) = ordinate β (finrank K U):= by
    rw [← hu,← cost_restrict,← hr.sum,Fintype.card_fin]
  apply Eq.symm
  rw [Fintype.card_fin] at hi
  exact (Finset.sum_eq_sum_iff_of_le
    (fun j hj => (h.profile hr.times).le_restrict hr (Finset.mem_range.mp hj))).mp
    he i (Finset.mem_range.mpr hi)
end TestSystem
lemma room_before {n:ℕ} {γ:ℕ→ ℝ} {s:ℝ} (h:∀ i < n,γ i < s) :
    ∃ a < s,∀ i < n,γ i < a:= by
  obtain ⟨u,hu,hu'⟩:= gap_after (fun i => -γ i) n (-s)
  obtain ⟨b,hb,hbu⟩:= exists_between hu
  exact ⟨-b,neg_lt.mp hb,fun i hi =>
    lt_neg.mpr (hbu.trans_le (hu' i hi (neg_lt_neg (h i hi))))⟩
lemma eventually_below_nat {X:Type*} {l:Filter X} {p:X→ ℕ→ Prop} {n:ℕ}
    (h:∀ i < n,∀ᶠ x in l,p x i) :
    ∀ᶠ x in l,∀ i < n,p x i :=
  (eventually_all_finite (p:= fun i x => p x i) (Set.finite_Iio n)).mpr h
namespace TestSystem
variable [Fintype d] {A:TestSystem S d} {t:ℕ→ ℝ} {α γ:ℕ→ ℝ}
  {U:Submodule K (d→ K)} {s:ℝ}
  [Gauge.MinkowskiLaws.{0,0}]
lemma HasLimits.full (h:A.HasLimits γ) (hs:∀ i < Fintype.card d,γ i < s) :
    ∀ᶠ t in atTop,A.low t (s * t) = ⊤:= by
  have:∀ᶠ t in atTop,∀ i < Fintype.card d,A.minimum t i < s * t :=
    eventually_below_nat fun i hi => slope_lt_eventually tendsto_id (h i hi) (hs i hi)
  exact this.mono fun t ht => A.low_top t (fun i hi => (ht i hi).le)
lemma HasLimits.le_low (h:A.HasLimits γ)
    (hu:A.cost U = ordinate γ (finrank K U)) (hs:∀ i < finrank K U,γ i < s) :
    ∀ᶠ t in atTop,U ≤ A.low t (s * t):= by
  obtain ⟨a,ha,hlt⟩:= room_before hs
  have hf:= (h.restrict hu).full (s:= a) (by rwa [Fintype.card_fin])
  filter_upwards [hf,(A.pulls_incl U).eventually_map_low ha] with t he hm
  rwa [he,Submodule.map_top,range_incl] at hm
lemma StableHull.profile_cut (hu:A.StableHull s U)
    (h:A.Profile t α) {i} (hi:i < Fintype.card d) :
    α i ≤ s ↔ i < finrank K U:= by
  constructor
  · intro hs
    obtain ⟨δ,hδ,he⟩:= hu.upper
    have hlt:= hs.trans_lt (lt_add_of_pos_right _ hδ)
    obtain ⟨n,hn,hn'⟩ :=
      ((slope_lt_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually he)).exists
    exact ((A.minimum_le_iff _ hi).mp hn.le).trans_le (Submodule.finrank_mono hn')
  · intro hiu
    by_contra! hc
    obtain ⟨a,hsa,hlt⟩:= exists_between hc
    obtain ⟨n,hn,hn'⟩ :=
      ((lt_slope_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually (hu.lower a hsa))).exists
    exact hn.not_ge (A.minimum_le _ (hiu.trans_le (Submodule.finrank_mono hn')))
lemma converges_of_stable (h:∀ s,∃ U,A.StableHull s U):A.Converges:= by
  refine converges_of_profile_le fun _ _ _ β hp hq i hi => ?_
  obtain ⟨U,hu⟩:= h (β i)
  exact (hu.profile_cut hp hi).mpr ((hu.profile_cut hq hi).mp le_rfl)
lemma StableHull.cut (hu:A.StableHull s U)
    (h:A.HasLimits γ) {i} (hi:i < Fintype.card d) :
    γ i ≤ s ↔ i < finrank K U :=
  hu.profile_cut (h.profile tendsto_natCast_atTop_atTop) hi
lemma StableHull.dim (hu:A.StableHull s U) (h:A.HasLimits γ) :
    finrank K U = numSlopesLE (Fintype.card d) γ s :=
  ((numSlopesLE_eq_iff h.mono (dim_le U)).mpr (fun _ hi => hu.cut h hi)).symm
lemma StableHull.cost (hu:A.StableHull s U) (h:A.HasLimits γ) :
    A.cost U = ordinate γ (finrank K U):= by
  refine le_antisymm ?_ (h.le_cost U)
  obtain ⟨t,β,hr⟩:= (A.restrict U).exists_profile
  obtain ⟨δ,hδ,he⟩:= hu.upper
  obtain ⟨C,hC⟩:= A.restrict_minimum_le U
  rw [← cost_restrict,← hr.sum,Fintype.card_fin]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hid:= hi.trans_le (dim_le U)
  refine slope_le hr.times (hr.tendsto i (by rwa [Fintype.card_fin]))
    ((h.profile hr.times).tendsto i hid) C ?_
  have hlt:= ((hu.cut h hid).mpr hi).trans_lt (lt_add_of_pos_right s hδ)
  apply hr.times.eventually (p:= fun t => (A.restrict U).minimum t i ≤ A.minimum t i + C)
  filter_upwards [he,slope_lt_eventually tendsto_id (h i hid) hlt] with r he hlt
  exact hC r i hid ((A.low_mono r hlt.le).trans he)
lemma StableHull.score_eq (hu:A.StableHull s U) (h:A.HasLimits γ) :
    score A.cost s U = posSum γ (Fintype.card d) s:= by
  rw [score,hu.cost h,hu.dim h,posSum_eq h.mono]
lemma StableHull.face (hu:A.StableHull s U) (h:A.HasLimits γ) :
    HasFace A.cost γ s U where
  dim_eq:= hu.dim h
  score_eq:= hu.score_eq h
  le W:= (score_le_posSum (h.le_cost W) s).trans_eq (hu.score_eq h).symm
  greatest {W} he:= by
    obtain ⟨hc,hγ,_⟩:= of_score_eq_posSum (h.le_cost W) (he.trans (hu.score_eq h))
    obtain ⟨δ,hδ,hup⟩:= hu.upper
    have hlo:= h.le_low hc (fun i hi => (hγ i hi).trans_lt (lt_add_of_pos_right _ hδ))
    obtain ⟨_,hl,hr⟩:= (hlo.and hup).exists
    exact hl.trans hr
omit [Gauge.MinkowskiLaws.{0,0}] in
private lemma constant_chain {X:Type*} (F:ℝ→ X) {T:ℝ}
    (step:∀ u v,T ≤ u→ u ≤ v→ v ≤ u + 1→ F v = F u) :
    ∀ᶠ t in atTop,F t = F T:= by
  have he (n:ℕ):F (T + n) = F T:= by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (step _ _ (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (le_add_of_nonneg_right zero_le_one) le_rfl).trans ih
  filter_upwards [eventually_ge_atTop T] with t ht
  let n:= ⌊t - T⌋₊
  refine (step (T + n) t (le_add_of_nonneg_right (Nat.cast_nonneg n)) ?_ ?_).trans (he n)
  · rw [← le_sub_iff_add_le']
    exact Nat.floor_le (sub_nonneg.mpr ht)
  · rw [add_assoc,← sub_le_iff_le_add']
    exact (Nat.lt_floor_add_one _).le
omit [Gauge.MinkowskiLaws.{0,0}] in
lemma low_constant (A:TestSystem S d) {a b:ℝ} {g:ℕ} (hab:a < b)
    (ha:∀ᶠ t in atTop,finrank K (A.low t (a*t)) = g)
    (hb:∀ᶠ t in atTop,finrank K (A.low t (b*t)) = g) :
    ∃ U,∀ᶠ t in atTop,A.low t (a*t) = U:= by
  obtain ⟨C,hC,h⟩:= A.ht_lip
  obtain ⟨T,hT⟩:= eventually_atTop.mp
    (ha.and (hb.and (eventually_add_lt_slope hab (|a| + C))))
  have eq (u v) (hu:T ≤ u) (huv:u ≤ v) (hv:v ≤ u + 1) :
      A.low v (a*v) = A.low u (b*u):= by
    refine Submodule.eq_of_le_of_finrank_eq (low_le fun x _ hx => mem_low ?_)
      ((hT v (hu.trans huv)).1.trans (hT u hu).2.1.symm)
    have huv':|u - v| ≤ 1:= by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
    have hv':a*v ≤ a*u + |a|:= by
      rw [← sub_le_iff_le_add',← mul_sub]
      exact (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr huv)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
    apply (h u v x).trans
    refine (add_le_add (hx.trans hv') (mul_le_of_le_one_right hC huv')).trans ?_
    rw [add_assoc]
    exact (hT u hu).2.2.le
  refine ⟨_,constant_chain (fun t => A.low t (a*t)) (T:= T) (fun u v hu huv hv => ?_)⟩
  exact (eq u v hu huv hv).trans
    (eq u u hu le_rfl (le_add_of_nonneg_right zero_le_one)).symm
lemma HasLimits.cut_dim (h:A.HasLimits γ) {a} (ha:s < a)
    (hgap:∀ i < Fintype.card d,s < γ i→ a < γ i) :
    ∀ᶠ t in atTop,finrank K (A.low t (a*t)) = numSlopesLE (Fintype.card d) γ s:= by
  have he:∀ᶠ t in atTop,∀ i < Fintype.card d,A.minimum t i ≤ a*t ↔ γ i ≤ s:= by
    refine eventually_below_nat fun i hi => ?_
    rcases le_or_gt (γ i) s with hle|hgt
    · filter_upwards [slope_lt_eventually tendsto_id (h i hi) (hle.trans_lt ha)] with t ht
      exact iff_of_true ht.le hle
    · filter_upwards [lt_slope_eventually tendsto_id (h i hi) (hgap i hi hgt)] with t ht
      exact iff_of_false ht.not_ge hgt.not_ge
  filter_upwards [he] with t ht
  exact ((numSlopesLE_eq_iff h.mono (dim_le _)).mpr fun i hi =>
    (ht i hi).symm.trans (A.minimum_le_iff t hi)).symm
lemma HasLimits.stable (h:A.HasLimits γ) (s:ℝ):∃ U,A.StableHull s U:= by
  obtain ⟨u,hsu,hgap⟩:= gap_after γ (Fintype.card d) s
  obtain ⟨b,hsb,hbu⟩:= exists_between hsu
  obtain ⟨a,hsa,hab⟩:= exists_between hsb
  have hd (c:ℝ) (hc:s < c) (hcu:c < u) :=
    h.cut_dim hc (fun i hi hlt => hcu.trans_le (hgap i hi hlt))
  have ha:= hd a hsa (hab.trans hbu)
  obtain ⟨U,hu⟩:= A.low_constant hab ha (hd b hsb hbu)
  refine ⟨U,stableHull_of_agrees hsa fun c hc => ?_⟩
  filter_upwards [hu,ha,hd c hc.1 (hc.2.trans_lt (hab.trans hbu)),
    eventually_ge_atTop (0:ℝ)] with t hu ha hc' ht
  exact (Submodule.eq_of_le_of_finrank_eq
    (A.low_mono t (mul_le_mul_of_nonneg_right hc.2 ht)) (hc'.trans ha.symm)).trans hu
lemma converges_iff_stable (A:TestSystem S d) :
    A.Converges ↔ ∀ s,∃ U,A.StableHull s U :=
  ⟨fun ⟨_,h⟩ => h.stable,converges_of_stable⟩
lemma Converges.stableHull (h:A.Converges) (s:ℝ) :
    ∃ U,IsLargest A.cost s U ∧ A.StableHull s U:= by
  obtain ⟨γ,h⟩:= h
  obtain ⟨U,hu⟩:= h.stable s
  exact ⟨U,(hu.face h).toIsLargest,hu⟩
lemma Converges.retract [Fintype e] {B:TestSystem S e}
    (h:B.Converges)
    (f:(d→ K) →ₗ[K] (e→ K)) (g:(e→ K) →ₗ[K] (d→ K))
    (hr:g.comp f = LinearMap.id) (hf:A.Pulls B f) (hg:B.Pulls A g) :
    A.Converges:= by
  refine converges_of_stable fun s => ?_
  obtain ⟨U,hu⟩:= B.converges_iff_stable.mp h s
  exact ⟨_,hu.retract f g hr hf hg⟩
lemma StableHull.span (hu:A.StableHull s U) :
    ∀ᶠ t in atTop,∀ b,A.Realizes t b →
      Submodule.span K (b '' {i | i.val < finrank K U}) = U:= by
  obtain ⟨a,ha,h⟩:= hu.agrees
  filter_upwards [h a ⟨ha,le_rfl⟩] with t ht b hb
  rw [← ht]
  refine Eq.trans ?_ (hb.low (a*t)).symm
  have he:{i:Fin (Fintype.card d) | i.val < finrank K (A.low t (a*t))} =
      {i | A.minimum t i.val ≤ a*t} :=
    Set.ext fun i => (A.minimum_le_iff t i.isLt).symm
  rw [he]
lemma StableHull.unique_cost (hu:A.StableHull s U) (h:A.HasLimits γ)
    (W:Submodule K (d→ K)) (hd:finrank K W = finrank K U)
    (hc:A.cost W = ordinate γ (finrank K U)) :
    W = U:= by
  refine Submodule.eq_of_le_of_finrank_eq ((hu.face h).greatest ?_) hd
  rw [score,score,hd,hc,hu.cost h]
lemma HasLimits.polygon (h:A.HasLimits γ):A.PolygonConclusions γ where
  mono:= h.mono
  le:= h.le_cost
  attains hv:= by
    obtain ⟨s,hs⟩:= hv.exists_cut h.mono
    obtain ⟨U,hu⟩:= h.stable s
    rw [← hs,← hu.dim h]
    exact ⟨U,rfl,hu.cost h⟩
  vertex hv:= by
    obtain ⟨s,hs⟩:= hv.exists_cut h.mono
    obtain ⟨U,hu⟩:= h.stable s
    rw [← hs,← hu.dim h]
    exact ⟨U,rfl,hu.cost h,hu.unique_cost h,hu.span⟩
lemma Converges.generic (h:A.Converges):A.Generic:= by
  intro t ht x hx hesc s hs
  have hdim:0 < Fintype.card d:= by
    obtain ⟨n,hn⟩:= hx.exists
    contrapose! hn
    exact funext fun i => False.elim (hn.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
  obtain ⟨U,hu,hull⟩:= h.stableHull s
  have hproper:U ≠ ⊤:= by
    intro he
    have hle:= hu.le ⊥
    rw [he,score,finrank_bot,cost_bot,score,finrank_top,
      finrank_fintype_fun_eq_card,Nat.cast_zero,mul_zero,sub_zero,sub_nonneg] at hle
    rw [lt_div_iff₀ (by exact_mod_cast hdim:(0:ℝ) < Fintype.card d)] at hs
    exact hs.not_ge hle
  obtain ⟨δ,hδ,hup⟩:= hull.upper
  filter_upwards [ht.eventually hup,ht.eventually (eventually_gt_atTop 0),
    hesc U hproper] with n hup ht' hn
  rw [le_div_iff₀ ht']
  exact le_of_not_gt fun hlt => hn (hup (mem_low (hlt.le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) ht'.le))))
end TestSystem
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Escape
section
section
noncomputable section
namespace OAT.CurvePeriods
open Module Function Filter
variable {K V W:Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {d:Type}
namespace Escapes
variable {X Y:Type} {x:X→ V} {l:Filter X}
lemma comp (h:Escapes K x l) {g:Y→ X} {l':Filter Y} (hg:Tendsto g l' l) :
    Escapes K (x ∘ g) l' :=
  fun U hU => hg.eventually (h U hU)
lemma congr (h:Escapes K x l) {y:X→ V} (he:x =ᶠ[l] y) :
    Escapes K y l:= by
  intro U hU
  filter_upwards [he,h U hU] with i hi hx
  rwa [← hi]
lemma eventually_ne [Nontrivial V] (h:Escapes K x l):∀ᶠ i in l,x i ≠ 0 :=
  (h ⊥ bot_ne_top).mono fun _ hx he => hx (Submodule.mem_bot _ |>.mpr he)
lemma eval_ne (h:Escapes K x l) {f:V →ₗ[K] W} (hf:f ≠ 0) :
    ∀ᶠ i in l,f (x i) ≠ 0 :=
  h (LinearMap.ker f) (mt LinearMap.ker_eq_top.mp hf)
lemma smul (h:Escapes K x l) {c:X→ K} (hc:∀ᶠ i in l,c i ≠ 0) :
    Escapes K (fun i => c i • x i) l:= by
  intro U hU
  filter_upwards [hc,h U hU] with i hi hx hcx
  exact hx (by simpa [hi] using U.smul_mem (c i)⁻¹ hcx)
lemma map_span {L:Type} [Field L] [Module L W] [Algebra K L] [IsScalarTower K L W]
    (h:Escapes K x l) {f:V →ₗ[K] W}
    (hf:Submodule.span L (Set.range f) = ⊤) :
    Escapes L (fun i => f (x i)) l:= by
  intro U hU
  change ∀ᶠ i in l,x i ∉ (U.restrictScalars K).comap f
  apply h
  intro he
  refine hU (top_unique (hf.ge.trans (Submodule.span_le.mpr ?_)))
  rintro _ ⟨v,rfl⟩
  change v ∈ (U.restrictScalars K).comap f
  rw [he]; trivial
lemma map (h:Escapes K x l) {f:V →ₗ[K] W} (hf:Surjective f) :
    Escapes K (fun i => f (x i)) l :=
  h.map_span (by rw [hf.range_eq,Submodule.span_univ])
lemma avoids (h:Escapes K x l) (S:Finset (Submodule K V)) (hS:∀ U ∈ S,U ≠ ⊤) :
    ∀ᶠ i in l,∀ U ∈ S,x i ∉ U :=
  (eventually_all_finset S).mpr fun U hu => h U (hS U hu)
variable {x:X→ d→ K}
lemma coord (h:Escapes K x l) (j:d):∀ᶠ i in l,x i j ≠ 0:= by
  apply h.eval_ne (f:= LinearMap.proj j)
  intro he
  exact one_ne_zero (DFunLike.congr_fun he (fun _ => 1))
lemma baseChange [Finite d] (h:Escapes K x l) (L:Type) [Field L] [Algebra K L] :
    Escapes L (fun i j => algebraMap K L (x i j)) l:= by
  classical
  let f:(d→ K) →ₗ[K] (d→ L) :=
    LinearMap.pi fun j => (Algebra.linearMap K L).comp (LinearMap.proj j)
  apply h.map_span (f:= f)
  refine top_unique ((Pi.basisFun L d).span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨j,rfl⟩
  refine ⟨Pi.basisFun K d j,?_⟩
  ext k
  change algebraMap K L ((Pi.basisFun K d j) k) = _
  simp [Pi.single_apply]
end Escapes
variable (K)
lemma escapes_in_subspace [FiniteDimensional K V] (x:ℕ→ V) :
    ∃ φ:ℕ→ ℕ,StrictMono φ ∧ ∃ (U:Submodule K V) (y:ℕ→ U),
      Escapes K y atTop ∧ ∀ i,(y i:V) = x (φ i):= by
  let S:= {U:Submodule K V | ∃ᶠ n in atTop,x n ∈ U}
  have:S.Nonempty:= ⟨⊤,(Eventually.of_forall (fun _ => trivial)).frequently⟩
  obtain ⟨U,hU,hmin⟩:= wellFounded_lt.has_min S this
  obtain ⟨φ,hφ,hx⟩:= extraction_of_frequently_atTop hU
  refine ⟨φ,hφ,U,fun i => ⟨_,hx i⟩,?_,fun i => rfl⟩
  intro T hT
  have hlt:T.map U.subtype < U:= by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨y,_,rfl⟩; exact y.prop
    · intro he
      apply hT
      rw [← Submodule.comap_map_eq_of_injective U.subtype_injective T,he]
      exact top_unique fun y _ => y.prop
  have he:∀ᶠ n in atTop,x n ∉ T.map U.subtype :=
    not_frequently.mp fun h => hmin _ h hlt
  exact (hφ.tendsto_atTop.eventually he).mono fun i hi hm =>
    hi ⟨⟨_,hx i⟩,hm,rfl⟩
lemma countable_subspaces (V:Type) [AddCommGroup V] [Module K V]
    [Countable K] [FiniteDimensional K V] :
    Countable (Submodule K V):= by
  have:Countable V:= (finBasis K V).equivFun.injective.countable
  have hs:Surjective (fun S:Finset V => Submodule.span K (S:Set V)) :=
    fun U => IsNoetherian.noetherian U
  exact hs.countable
lemma exists_escaping_seq [Countable K] [FiniteDimensional K V] (P:ℕ→ V→ Prop)
    (h:∀ (n:ℕ) (S:Finset (Submodule K V)),(∀ U ∈ S,U ≠ ⊤) →
      ∃ v,P n v ∧ ∀ U ∈ S,v ∉ U) :
    ∃ x:ℕ→ V,Escapes K x atTop ∧ ∀ n,P n (x n):= by
  classical
  have:= countable_subspaces K V
  obtain ⟨S,hS⟩:= exists_seq_tendsto (atTop:Filter (Finset (Submodule K V)))
  choose x hx hx' using fun n => h n ((S n).filter (· ≠ ⊤)) (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨x,fun U hU => ?_,hx⟩
  filter_upwards [hS.eventually (eventually_ge_atTop {U})] with n hn
  exact hx' n U (Finset.mem_filter.mpr ⟨hn (Finset.mem_singleton_self _),hU⟩)
variable {K} {X:Type} {l:Filter X} {x:X→ d→ K}
lemma Escapes.ratio (h:Escapes K x l) {a b:d} (hne:a ≠ b) :
    Tendsto (fun i => x i a / x i b) l cofinite:= by
  classical
  have hp (c:K):∀ᶠ i in l,x i a / x i b ≠ c:= by
    let f:(d→ K) →ₗ[K] K:= LinearMap.proj a - c • LinearMap.proj b
    have hf:f ≠ 0:= by
      intro e
      have:= DFunLike.congr_fun e (Pi.single a 1)
      simp [f,Pi.single_eq_of_ne hne.symm] at this
    filter_upwards [h.eval_ne hf,h.coord b] with i hi hb he
    exact hi (sub_eq_zero.mpr ((div_eq_iff hb).mp he))
  intro S hS
  have:∀ᶠ i in l,∀ c ∈ Sᶜ,x i a / x i b ≠ c :=
    (eventually_all_finite (show Sᶜ.Finite from hS)).mpr fun c _ => hp c
  exact this.mono fun i hi => by_contra (fun hn => hi _ hn rfl)
lemma Escapes.tendsto_projHt [NumberField K] [Fintype d] (h:Escapes K x l)
    (hd:2 ≤ Fintype.card d):Tendsto (fun i => projHt (x i)) l atTop:= by
  obtain ⟨a,b,hne⟩:= Fintype.one_lt_card_iff.mp hd
  have ht:= ((northcott_iff_tendsto (Height.logHeight₁ (K:= K))).mp inferInstance).comp
    (h.ratio hne)
  simp_rw [projHt_eq_height]
  apply Tendsto.atTop_div_const (by exact_mod_cast Module.finrank_pos)
  refine tendsto_atTop_mono (fun i => ?_) ht
  rw [comp_apply,Height.logHeight₁_div_eq_logHeight]
  rw [show ![x i a,x i b] = x i ∘ ![a,b] by ext j; fin_cases j <;> rfl]
  exact Height.logHeight_comp_le ..
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Wedge
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Module Filter Real
open scoped Topology Classical
variable {K:Type} [Field K] [NumberField K] {S:Marks K} {d e:Type}
open Gauge
open Set (powersetCard)
lemma compound_abv_le {L:Type} [Field L] [Algebra K L] {v:Place K}
    {α:AbsoluteValue L ℝ} (hα:IsSeminorm v α) (M:Matrix d e L)
    (r:d→ ℝ) (c:e→ ℝ) (h:∀ i j,α (M i j) ≤ exp (r i + c j))
    (k:ℕ) (I:powersetCard d k) (J:powersetCard e k) :
    α (M.compound k I J) ≤ exp ((∑ i ∈ I.val,r i) +
      (∑ j ∈ J.val,c j) + k * arch v (log k)):= by
  rw [Matrix.compound_apply]
  have h':= abv_det_le hα (M.submatrix (enumSub I) (enumSub J))
    (fun i => r (enumSub I i)) (fun j => c (enumSub J j)) (fun i j => h ..)
  rwa [sum_enumSub,sum_enumSub,Fintype.card_fin] at h'
variable [Fintype d]
namespace BasisSystem
variable (B:BasisSystem S d)
public def evalMat (v:S) (b:Basis d K (d→ K)):Matrix d d v.val.Completion :=
  B.matrix v * (basisMat b).map (algebraMap K _)
lemma evalMat_apply (v:S) (b:Basis d K (d→ K)) (i j:d) :
    B.evalMat v b i j = (B.toTest.test v).row i (b j) :=
  (Tests.ofMatrix_apply (B.matrix v) (B.wt v) i (b j)).symm
lemma mag_eval (v:S) (b:Basis d K (d→ K)) (t:ℝ) (j:d) (c:ℝ) :
    B.toTest.mag t v.val (b j) ≤ exp c ↔
      ∀ i,‖B.evalMat v b i j‖ ≤ exp (-(B.wt v i * t) + c):= by
  rw [TestSystem.mag_marked,Tests.mag_le_exp]
  refine forall_congr' fun (i:d) => ?_
  rw [evalMat_apply,neg_add_eq_sub]

lemma evalMat_compound (k:ℕ) (v:S) (b:Basis d K (d→ K)) :
    (B.compound k).evalMat v (compoundBasis k b) = (B.evalMat v b).compound k:= by
  rw [evalMat,evalMat,matrix_compound,basisMat_compoundBasis,
    Matrix.compound_mul,Matrix.compound_map]
lemma mag_compound (k:ℕ) (t:ℝ) (v:Place K) (b:Basis d K (d→ K))
    (c:d→ ℝ) (hc:∀ j,B.toTest.mag t v (b j) ≤ exp (c j)) (J:powersetCard d k) :
    (B.compound k).toTest.mag t v (compoundBasis k b J) ≤
      exp ((∑ j ∈ J.val,c j) + k * arch v (log k)):= by
  by_cases hv:v ∈ S
  · lift v to S using hv
    rw [mag_eval,evalMat_compound]
    intro I
    rw [wt_compound,Finset.sum_mul,← Finset.sum_neg_distrib,← add_assoc]
    exact compound_abv_le (α:= NormedField.toAbsoluteValue _)
      (isSeminorm_completion v.val) (B.evalMat v b) (fun i => -(B.wt v i * t)) c
      (fun i j => (B.mag_eval ..).mp (hc j) i) k I J
  · simp_rw [TestSystem.mag_unmarked _ _ hv] at hc ⊢
    rw [compoundBasis_apply]
    refine Gauge.sup_le (v:= v) (exp_pos _).le fun I => ?_
    have h:= compound_abv_le (isSeminorm_abv v) (basisMat b) (fun _ => 0) c
      (fun i j => by rw [zero_add]; exact (le_supNormAt v (b j) i).trans (hc j)) k I J
    rw [Finset.sum_const_zero,zero_add] at h
    exact h
lemma ht_compound (k:ℕ) (t:ℝ) (b:Basis d K (d→ K)) (J:powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b J) ≤
      (∑ j ∈ J.val,B.toTest.ht t (b j)) + k * log k:= by
  refine ((B.compound k).toTest.hasMean_ht t _).le
    ((hasMean_sum (s:= J.val) (fun j _ => B.toTest.hasMean_ht t (b j))).add
      ((hasMean_arch _).const_mul _)) fun v => ?_
  refine (log_le_iff_le_exp ((B.compound k).toTest.mag_pos t v
    ((compoundBasis k b).ne_zero J))).mpr ?_
  exact B.mag_compound k t v b _
    (fun j => (exp_log (B.toTest.mag_pos t v (b.ne_zero j))).ge) J
end BasisSystem
open Finset (univ)
lemma TestSystem.lower_basis (A:TestSystem S d) (t:ℝ) (b:Basis d K (d→ K))
    (g:d→ ℝ) (h:∀ i,A.ht t (b i) ≤ g i) (C:ℝ)
    (hs:∑ i,g i ≤ Gauge.cost (A.mag t) + C)
    (i:d) (x:d→ K) (hx:b.repr x i ≠ 0) :
    g i - C ≤ A.ht t x:= by
  rw [← det_update] at hx
  obtain ⟨b',hb⟩:= exists_basis_det b hx
  have hcost:Gauge.cost (A.mag t) ≤ ∑ j,A.ht t (b' j) :=
    (A.good t).cost_le_sum_height b'
  have h':∑ j ∈ univ.erase i,A.ht t (b' j) ≤ ∑ j ∈ univ.erase i,g j:= by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hb,Function.update_of_ne (Finset.mem_erase.mp hj).1]
    exact h j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs hcost
  have hi:b' i = x:= by rw [hb,Function.update_self]
  rw [hi] at hcost
  linarith only [hs,hcost,h']
namespace BasisSystem
variable [MinkowskiLaws.{0,0}] (B:BasisSystem S d) (k:ℕ)
lemma sum_mu_le_cost :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t→ ∀ e:d ≃ Fin (Fintype.card d),
      ∑ I:powersetCard d k,∑ i ∈ I.val,B.toTest.minimum t (e i) ≤
        Gauge.cost ((B.compound k).toTest.mag t) + C:= by
  obtain ⟨C,hC⟩:= B.toTest.minsum
  obtain ⟨D,hD⟩:= (B.compound k).toTest.gauge_cost
  refine ⟨D + incidenceCard (Fintype.card d) k * C,fun t ht e => ?_⟩
  rw [sum_sum_powersetCard k (fun i => B.toTest.minimum t (e i)),
    e.sum_comp (fun i => B.toTest.minimum t i.val),← ordinate_eq_fin]
  have h1:= (abs_sub_le_iff.mp (hC t ht)).1
  have h2:= (abs_sub_le_iff.mp (hD t ht)).2
  rw [sub_le_iff_le_add'] at h1 h2
  apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (incidenceCard _ k))).trans
  rw [mul_add,← mul_assoc,← cost_compound,← add_assoc]
  exact add_le_add h2 le_rfl
lemma wedge :
    ∃ C,∀ t:ℝ,0 ≤ t→ ∀ e b,B.toTest.Minimizes t e b→ B.WedgeBounds k C t e b:= by
  obtain ⟨D,hD⟩:= B.sum_mu_le_cost k
  let c:ℝ:= k * log k
  let E:= D + Fintype.card (powersetCard d k) * c
  refine ⟨max c (E-c),fun t ht e b hb => ?_⟩
  let g (I:powersetCard d k):= (∑ i ∈ I.val,B.toTest.minimum t (e i)) + c
  have h (I):(B.compound k).toTest.ht t (compoundBasis k b I) ≤ g I:= by
    unfold g c
    unfold TestSystem.Minimizes at hb
    simp_rw [← hb]
    exact B.ht_compound k t b I
  have hs:∑ I,g I ≤ Gauge.cost ((B.compound k).toTest.mag t) + E:= by
    unfold g E
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← add_assoc]
    exact add_le_add (hD t ht e) le_rfl
  refine ⟨fun I => (h I).trans (add_le_add le_rfl (le_max_left ..)),fun I x hx => ?_⟩
  refine le_trans ?_ ((B.compound k).toTest.lower_basis t _ g h E hs I x hx)
  unfold g
  rw [← sub_sub_eq_add_sub _ E c]
  exact sub_le_sub le_rfl (le_max_right ..)
lemma wedge_min (hk:k ≤ Fintype.card d) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t →
      |(B.compound k).toTest.minimum t 0 - ordinate (B.toTest.minimum t) k| ≤ C:= by
  obtain ⟨C,hC⟩:= B.wedge k
  let e:= Fintype.equivFin d
  let I:powersetCard d k:= ⟨initialFinset e k,card_initialFinset e hk⟩
  refine ⟨C,fun t ht => ?_⟩
  obtain ⟨b,hb⟩:= B.toTest.minimizing t e
  have hw:= hC t ht e b hb
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add',← sum_initialFinset e _ hk]
    exact ((B.compound k).toTest.shortest t ((compoundBasis k b).ne_zero I)).trans
      (hw.upper I)
  · obtain ⟨x,hx,he⟩:= (B.compound k).toTest.exists_min_vector t
      (Fintype.card_pos_iff.mpr ⟨I⟩)
    obtain ⟨J,hJ⟩:∃ J,(compoundBasis k b).repr x J ≠ 0:= by
      by_contra! hc
      exact hx ((compoundBasis k b).repr.injective (by rw [map_zero]; ext; apply hc))
    rw [← he,sub_le_comm]
    exact le_trans (sub_le_sub
      (ordinate_le_sum (B.toTest.minimum_mono t) e J.property) le_rfl)
      (hw.lower J x hJ)
end BasisSystem
namespace AllGeneric
open TestSystem
variable [MinkowskiLaws.{0,0}] {E:LocalCoeff S} {A:TestSystem S d}
lemma average_le_first (h:AllGeneric E) (hA:A.DefinedOver E) (hd:0 < Fintype.card d)
    {t α} (hp:A.Profile t α) :
    ∃ U:Submodule K (d→ K),0 < finrank K U ∧ A.cost U / finrank K U ≤ α 0:= by
  choose x hx he using fun n => A.exists_min_vector (t n) hd
  obtain ⟨φ,hφ,U,y,hesc,hy⟩:= escapes_in_subspace K x
  let f:= (finBasis K U).equivFun
  let z n:= f (y n)
  have hze:Escapes K z atTop:= hesc.map (f:= f.toLinearMap) f.surjective
  have hi (n):incl U (z n) = x (φ n):= by
    change U.subtype (f.symm (f (y n))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hy n
  have hz (n):z n ≠ 0:= by
    intro hc
    exact hx (φ n) (by rw [← hi,hc,map_zero])
  refine ⟨U,?_,?_⟩
  · by_contra! hc
    exact hz 0 (funext fun i => False.elim (Nat.not_lt_zero _ (i.isLt.trans_le hc)))
  · have hp':= hp.comp hφ.tendsto_atTop
    obtain ⟨C,hC⟩:= A.restrict_ht_le U
    refine le_of_forall_lt_imp_le_of_dense fun s hs =>
      slope_le hp'.times (slope_linear hp'.times s) (hp'.tendsto _ hd) C ?_
    have hg:= h _ _ (hA.restrict U) _ hp'.times z (Eventually.of_forall hz) hze s
      (by rwa [cost_restrict,Fintype.card_fin])
    filter_upwards [hg,hp'.times.eventually (eventually_gt_atTop 0)] with n hn ht
    rw [le_div_iff₀ ht] at hn
    have hle:= hn.trans (hC _ _ (hz n))
    rwa [hi,Function.comp_apply,he] at hle
lemma first_converges (h:AllGeneric E) (hA:A.DefinedOver E) (hd:0 < Fintype.card d) :
    ∃ a,Tendsto (fun t => A.minimum t 0 / t) atTop (𝓝 a):= by
  have hle {t u α β} (hp:A.Profile t α) (hq:A.Profile u β):α 0 ≤ β 0:= by
    obtain ⟨U,hu,hb⟩:= h.average_le_first hA hd hq
    exact (hp.first_bound U hu).trans hb
  obtain ⟨_,α,hp⟩:= A.exists_profile
  exact ⟨α 0,limit_of_profiles hd fun _ _ hq => le_antisymm (hle hq hp) (hle hp hq)⟩
lemma basis_converges (h:AllGeneric E) (B:BasisSystem S d)
    (hB:B.toTest.DefinedOver E):B.toTest.Converges:= by
  by_contra hc
  obtain ⟨t,u,α,β,k,hp,hq,_,hk,_,hlt⟩:= B.toTest.divergence hc
  have hcard:0 < Fintype.card (powersetCard d k) :=
    Fintype.card_pos_iff.mpr ⟨⟨_,card_initialFinset (Fintype.equivFin d) hk.le⟩⟩
  obtain ⟨a,ha⟩:= h.first_converges (B.compound_definedOver hB k) hcard
  obtain ⟨C,hC⟩:= B.wedge_min k hk.le
  have he {r γ} (hr:B.toTest.Profile r γ):a = ordinate γ k :=
    tendsto_nhds_unique (ha.comp hr.times)
      (slope_congr hr.times (hr.ordinate_limit hk.le) C
        ((hr.times.eventually (eventually_ge_atTop 0)).mono fun n hn => hC _ hn))
  exact hlt.ne ((he hp).symm.trans (he hq))
lemma allConverge (h:AllGeneric E):AllConverge E:= by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩:= A.exists_basis
  exact (h.basis_converges B (hB E hA)).retract _ _ (by simp) hf hg
end AllGeneric
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Joint
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Module Filter Real
open scoped Topology Classical
variable {K:Type} [Field K] [NumberField K] {S:Marks K} {d e:Type}
variable [Fintype d] [Fintype e] {E:LocalCoeff S}
omit [NumberField K] in
lemma card_pos_of_vector {x:d→ K} (hx:x ≠ 0):0 < Fintype.card d:= by
  by_contra! hc
  exact hx (funext fun i => False.elim (hc.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩)))
namespace BasisSystem
variable (B:BasisSystem S d)
public def penalty (x:d→ K) (j:S × d):ℝ :=
  j.1.val.weight * (log (supNormAt j.1.val x) -
    log ‖(B.toTest.test j.1).row j.2 x‖)
public def total (x:d→ K):ℝ:= ∑ j,B.penalty x j
public def Regular (x:d→ K):Prop :=
  x ≠ 0 ∧ ∀ v (i:d),(B.toTest.test v).row i x ≠ 0
lemma eventually_regular {X:Type} {l:Filter X} {x:X→ d→ K}
    (hx:∀ᶠ n in l,x n ≠ 0) (h:Escapes K x l) :
    ∀ᶠ n in l,B.Regular (x n):= by
  refine hx.and (eventually_all.mpr fun v => eventually_all.mpr fun i => h.eval_ne ?_)
  have hli:LinearIndependent v.val.Completion (B.toTest.test v).row:= by
    rw [← Tests.matrix_li_iff]
    change LinearIndependent _ (Tests.ofMatrix K _ _).matrix.row
    rw [Tests.matrix_ofMatrix]
    exact B.li v
  exact hli.ne_zero i
variable {B} {x:d→ K}
lemma testProduct_eq (hx:B.Regular x) :
    testProduct B.matrix x = exp (-B.total x):= by
  rw [testProduct,total,Fintype.sum_prod_type,← Finset.sum_neg_distrib,exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Finset.sum_neg_distrib,exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr:(B.toTest.test v).row i x =
      (B.matrix v).mulVec (fun j => algebraMap K _ (x j)) i :=
    Tests.ofMatrix_apply _ _ _ _
  have hp:= norm_pos_iff.mpr (hx.2 v i)
  have hs:= supNormAt_pos v.val hx.1
  rw [← hr,rpow_def_of_pos (div_pos hp hs),log_div hp.ne' hs.ne',
    penalty,← mul_neg,neg_sub,mul_comm]
lemma penalty_smul (hx:B.Regular x) {a:K} (ha:a ≠ 0) :
    B.penalty (a • x) = B.penalty x:= by
  funext j
  have hne:j.1.val.abv a ≠ 0:= by simpa using ha
  rw [penalty,penalty,supNormAt_smul,log_mul hne (supNormAt_pos _ hx.1).ne',
    map_smul,Algebra.smul_def,norm_mul,Place.norm_algebraMap,
    log_mul hne (norm_ne_zero_iff.mpr (hx.2 _ _)),add_sub_add_left_eq_sub]
lemma total_dim_one (hd:¬ 2 ≤ Fintype.card d) (hx:B.Regular x)
    {y} (hy:y ≠ 0):B.total y = B.total x:= by
  have hpos:= card_pos_of_vector hx.1
  have hdim:finrank K (d→ K) = 1:= by rw [finrank_fintype_fun_eq_card]; omega
  obtain ⟨a,rfl⟩:= exists_smul_eq_of_finrank_eq_one hdim hx.1 y
  have ha:a ≠ 0:= by rintro rfl; exact hy (zero_smul ..)
  rw [total,total,penalty_smul hx ha]
lemma total_le (h:JointSubspace S E) (hB:B.toTest.DefinedOver E)
    {X:Type} {l:Filter X} [l.NeBot] {x:X→ d→ K}
    (hx:∀ᶠ n in l,x n ≠ 0) (hesc:Escapes K x l) (ε:ℝ) (hε:0 < ε) :
    ∃ C:ℝ,∀ᶠ n in l,B.total (x n) ≤
      (Fintype.card d + ε) * projHt (x n) + C:= by
  have hr:= B.eventually_regular hx hesc
  by_cases hd:2 ≤ Fintype.card d
  · obtain ⟨u,hu,hh⟩:= h d hd B.matrix B.li (B.definedOver_iff.mp hB) ε hε
    refine ⟨0,?_⟩
    filter_upwards [hr,hesc.avoids u hu] with n hr hn
    rw [add_zero]
    by_contra! hc
    obtain ⟨W,hW,hw⟩:= hh (x n) hr.1
      (by rw [testProduct_eq hr,neg_mul,exp_lt_exp,neg_lt_neg_iff]; exact hc)
    exact hn W hW hw
  · obtain ⟨i,hi⟩:= hr.exists
    refine ⟨B.total (x i),?_⟩
    filter_upwards [hx] with n hn
    rw [total_dim_one hd hi hn]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (projHt_nonneg _))
variable (B)
lemma penalty_bdd:∃ C:ℝ,∀ x,B.Regular x→ ∀ j,-C ≤ B.penalty x j:= by
  choose c hc using fun j:S × d =>
    (Tests.coords_spans K j.1.val.Completion d).bound 0 ((B.toTest.test j.1).row j.2)
  obtain ⟨C,hC⟩:= (Set.finite_range fun j => j.1.val.weight * c j).bddAbove
  refine ⟨C,fun x hx j => le_trans (neg_le_neg (hC ⟨j,rfl⟩)) ?_⟩
  have hs:= supNormAt_pos j.1.val hx.1
  have h:= hc j x
  simp_rw [Tests.mag_coords,Place.norm_algebraMap] at h
  have hl:= log_le_log (norm_pos_iff.mpr (hx.2 _ _))
    (show _ ≤ exp (c j) * supNormAt j.1.val x from h)
  rw [log_mul (exp_ne_zero _) hs.ne',log_exp] at hl
  rw [penalty,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) j.1.val.weight_pos.le
variable {B}
lemma penalty_loc (hx:B.Regular x) (t:ℝ) (v:S) (L:ℝ) :
    (∀ i,v.val.weight * B.wt v i * t ≤ B.penalty x (v,i) + v.val.weight * L) ↔
      log ((B.toTest.test v).mag t x) - log (supNormAt v.val x) ≤ L:= by
  rw [sub_le_iff_le_add,
    log_le_iff_le_exp ((B.toTest.spans v).mag_pos t hx.1),Tests.mag_le_exp]
  refine forall_congr' fun (i:d) => ?_
  change
    (v.val.weight * (B.toTest.test v).wt i * t ≤
      v.val.weight * (log (supNormAt v.val x) - log ‖(B.toTest.test v).row i x‖) +
        v.val.weight * L) ↔ _
  rw [mul_assoc,← mul_add,mul_le_mul_iff_right₀ v.val.weight_pos,
    ← log_le_iff_le_exp (norm_pos_iff.mpr (hx.2 v i))]
  constructor <;> intro h <;> linarith
lemma cost_j:B.toTest.cost ⊤ = ∑ j:S × d,j.1.val.weight * B.wt j.1 j.2:= by
  rw [B.cost,Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
lemma cost_le_total (hx:B.Regular x) (t:ℝ) :
    B.toTest.cost ⊤ * t ≤ B.total x + Fintype.card d * (B.toTest.ht t x - projHt x):= by
  rw [B.cost,Finset.sum_mul,total,Fintype.sum_prod_type,
    TestSystem.ht_sub_projHt,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← nsmul_eq_mul,← Finset.card_univ,
    ← Finset.sum_const,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (penalty_loc hx t v _).mpr le_rfl i
lemma ht_le_proj (hx:B.Regular x) (t:ℝ)
    (h:∀ j:S × d,j.1.val.weight * B.wt j.1 j.2 * t ≤ B.penalty x j) :
    B.toTest.ht t x ≤ projHt x:= by
  rw [← sub_nonpos,TestSystem.ht_sub_projHt]
  refine Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos v.val.weight_pos.le ?_
  exact (penalty_loc hx t v 0).mp (fun i => by rw [mul_zero,add_zero]; exact h (v,i))
lemma generic (h:JointSubspace S E) (hB:B.toTest.DefinedOver E) :
    B.toTest.Generic:= by
  intro t ht x hx hesc s hs
  obtain ⟨i,hi⟩:= hx.exists
  have hd:(0:ℝ) < Fintype.card d:= by exact_mod_cast card_pos_of_vector hi
  rw [lt_div_iff₀' hd] at hs
  obtain ⟨D,_,hD⟩:= B.toTest.ht_compare_linear
  obtain ⟨ε,hε,hgap⟩:∃ ε:ℝ,0 < ε ∧
      Fintype.card d * s + ε * (s + D) < B.toTest.cost ⊤:= by
    have ht':Tendsto (fun z => Fintype.card d * s + z * (s + D)) (𝓝[>] 0)
        (𝓝 (Fintype.card d * s)):= by
      have hc:Continuous (fun z => Fintype.card d * s + z * (s + D)):= by fun_prop
      simpa using (hc.continuousAt (x:= 0)).continuousWithinAt (s:= Set.Ioi 0) |>.tendsto
    exact (eventually_mem_nhdsWithin.and (ht'.eventually (gt_mem_nhds hs))).exists
  obtain ⟨C,hC⟩:= total_le h hB hx hesc ε hε
  filter_upwards [ht.eventually (eventually_ge_atTop 1),B.eventually_regular hx hesc,
    hC,ht.eventually (eventually_add_lt_slope hgap C)] with n ht' hr hC hlt
  rw [le_div_iff₀ (zero_lt_one.trans_le ht')]
  by_contra! hc
  have hproj:= (abs_sub_le_iff.mp (hD _ ht' (x n))).2
  have hps:projHt (x n) ≤ (s + D) * t n:= by rw [add_mul]; linarith
  linarith only [hlt,hC,cost_le_total hr (t n),
    mul_le_mul_of_nonneg_left hps hε.le,mul_le_mul_of_nonneg_left hc.le hd.le]
private lemma shares {J:Type} [Fintype J] (p:ℕ→ J→ ℝ)
    (t:ℕ→ ℝ) (hsum:∀ n,∑ j,p n j = t n) (ht:Tendsto t atTop atTop)
    (C:ℝ) (h:∀ᶠ n in atTop,∀ j,-C ≤ p n j)
    {r:ℝ} (hr:r < 1) :
    ∃ a:J→ ℝ,r < ∑ j,a j ∧ ∃ᶠ n in atTop,∀ j,a j * t n ≤ p n j:= by
  let f (n:ℕ) (j:J):= p n j / t n
  have hf (n) (hn:0 < t n):∑ j,f n j = 1:= by
    simp_rw [f,← Finset.sum_div,hsum,div_self hn.ne']
  have hbox:∀ᶠ n in atTop,f n ∈
      Set.Icc (fun _ => -1) (fun _ => (Fintype.card J:ℝ)):= by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_ge_atTop C),h] with n hp hc h
    have hl (j):-1 ≤ f n j:= by
      unfold f
      rw [le_div_iff₀ hp,neg_one_mul]
      exact (neg_le_neg hc).trans (h j)
    refine ⟨hl,fun j => ?_⟩
    have hj:= Finset.single_le_sum (f:= fun i => 1 + f n i)
      (fun i _ => by linarith [hl i]) (Finset.mem_univ j)
    rw [Finset.sum_add_distrib,hf n hp,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one] at hj
    linarith
  obtain ⟨a,_,φ,hφ,ha⟩:= isCompact_Icc.tendsto_subseq' hbox.frequently
  have e:∑ j,a j = 1:= by
    refine tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => tendsto_pi_nhds.mp ha j))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn
    exact (hf (φ n) hn).symm
  have hl:Tendsto (fun δ => ∑ j,(a j - δ)) (𝓝[>] 0) (𝓝 1):= by
    have hc:Continuous (fun δ => ∑ j,(a j - δ)):= by fun_prop
    simpa only [sub_zero,e] using
      ((hc.continuousAt (x:= 0)).continuousWithinAt (s:= Set.Ioi 0)).tendsto
  obtain ⟨δ,hδ,hδ'⟩:∃ δ:ℝ,0 < δ ∧ r < ∑ j,(a j - δ) :=
    (eventually_mem_nhdsWithin.and (hl.eventually (lt_mem_nhds hr))).exists
  refine ⟨fun j => a j - δ,hδ',hφ.tendsto_atTop.frequently
    (Eventually.frequently (eventually_all.mpr (fun j => ?_)))⟩
  filter_upwards [(tendsto_pi_nhds.mp ha j).eventually (lt_mem_nhds (sub_lt_self _ hδ)),
    (ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn ht'
  exact (le_div_iff₀ ht').mp hn.le
lemma no_escaping_violations (gen:AllGeneric E) (hB:B.toTest.DefinedOver E)
    (hd:2 ≤ Fintype.card d) (ε:ℝ) (hε:0 < ε) {x:ℕ→ d→ K}
    (hx:∀ᶠ n in atTop,x n ≠ 0) (hesc:Escapes K x atTop)
    (hv:∀ n,testProduct B.matrix (x n) <
      exp ((-(Fintype.card d + ε)) * projHt (x n))):False:= by
  let t n:= B.total (x n)
  have hr:= B.eventually_regular hx hesc
  have hl:∀ᶠ n in atTop,(Fintype.card d + ε) * projHt (x n) < t n:= by
    filter_upwards [hr] with n hn
    specialize hv n
    rwa [testProduct_eq hn,neg_mul,exp_lt_exp,neg_lt_neg_iff] at hv
  have hd':(0:ℝ) < Fintype.card d:= by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hd
  have hp:= add_pos hd' hε
  have ht:Tendsto t atTop atTop :=
    tendsto_atTop_mono' _ (hl.mono (fun _ hh => hh.le))
      ((hesc.tendsto_projHt hd).const_mul_atTop hp)
  obtain ⟨C,hC⟩:= B.penalty_bdd
  obtain ⟨a,ha,hf⟩:= shares (fun n => B.penalty (x n)) t (fun _ => rfl) ht C
    (hr.mono fun _ hn => hC _ hn) ((div_lt_one hp).mpr (lt_add_of_pos_right _ hε))
  let B':= {B with wt:= fun v i => a (v,i) / v.val.weight}
  have hw (j:S × d):j.1.val.weight * B'.wt j.1 j.2 = a j :=
    mul_div_cancel₀ _ j.1.val.weight_pos.ne'
  have hs:1 / (Fintype.card d + ε) < B'.toTest.cost ⊤ / Fintype.card d:= by
    rw [lt_div_iff₀' hd',← mul_div_assoc,mul_one,cost_j]
    simpa only [hw] using ha
  have hg:= gen d B'.toTest (show B'.toTest.DefinedOver E from hB) t ht x hx hesc _ hs
  obtain ⟨n,hf,hg,hr,hl,hn⟩ :=
    (hf.and_eventually (hg.and (hr.and (hl.and (ht.eventually (eventually_gt_atTop 0)))))).exists
  rw [le_div_iff₀' hn,← mul_div_assoc,mul_one] at hg
  have hu:B'.toTest.ht (t n) (x n) ≤ projHt (x n):= by
    refine ht_le_proj (B:= B') hr (t n) (fun j => ?_)
    rw [hw]
    exact hf j
  exact hl.not_ge ((div_le_iff₀' hp).mp (hg.trans hu))
end BasisSystem
lemma AllGeneric.joint (gen:AllGeneric E):JointSubspace S E:= by
  intro d _ hd M hM hE ε hε
  by_contra! hc
  have:Countable K:= (finBasis ℚ K).equivFun.injective.countable
  obtain ⟨x,hesc,hx⟩:= exists_escaping_seq K (fun _ x => x ≠ 0 ∧
    testProduct M x < exp ((-(Fintype.card d + ε)) * projHt x))
    (fun _ u hu => by
      obtain ⟨x,hx0,hv,ha⟩:= hc u hu
      exact ⟨x,⟨hx0,hv⟩,ha⟩)
  let B:BasisSystem S d:= ⟨M,fun _ _ => 0,hM⟩
  exact BasisSystem.no_escaping_violations gen (B.definedOver_iff.mpr hE) hd ε hε
    (Eventually.of_forall (fun n => (hx n).1)) hesc (fun n => (hx n).2)
lemma JointSubspace.escaping (h:JointSubspace S E)
    (M:∀ v:S,Matrix d d v.val.Completion)
    (hM:∀ v:S,LinearIndependent v.val.Completion (M v).row)
    (hE:∀ v i j,M v i j ∈ E v)
    {X:Type} {l:Filter X} [l.NeBot] {x:X→ d→ K}
    (hx:∀ᶠ n in l,x n ≠ 0) (hesc:Escapes K x l) (ε:ℝ) (hε:0 < ε) :
    ∃ c:ℝ,0 < c ∧ ∀ᶠ n in l,
      c * exp ((-(Fintype.card d + ε)) * projHt (x n)) ≤ testProduct M (x n):= by
  let B:BasisSystem S d:= ⟨M,fun _ _ => 0,hM⟩
  obtain ⟨C,hC⟩:= BasisSystem.total_le h (B.definedOver_iff.mpr hE) hx hesc ε hε
  refine ⟨exp (-C),exp_pos _,?_⟩
  filter_upwards [hC,B.eventually_regular hx hesc] with n hn hr
  change _ ≤ testProduct B.matrix _
  rw [BasisSystem.testProduct_eq hr,← exp_add,exp_le_exp,neg_mul]
  linarith
namespace TestSystem
variable {A:TestSystem S d} {B:TestSystem S e}
public def average (A:TestSystem S d):ℝ :=
  A.cost ⊤ / Fintype.card d
lemma Generic.of_map {f:(d→ K) →ₗ[K] (e→ K)} (h:B.Generic)
    (hf:A.Pulls B f) (hsurj:Function.Surjective f)
    (hne:f ≠ 0 ∨ Function.Injective f) (hav:A.average ≤ B.average) :
    A.Generic:= by
  intro t ht x hx hesc s hs
  have hfne:∀ᶠ n in atTop,f (x n) ≠ 0:= by
    rcases hne with hne|hinj
    · exact hesc.eval_ne hne
    · exact hx.mono fun _ hn he => hn (hinj (he.trans (map_zero f).symm))
  obtain ⟨a,hsa,ha⟩:= exists_between ((show s < A.average from hs).trans_le hav)
  obtain ⟨C,hC⟩:= hf.ht_le
  have hg:= h t ht _ hfne (hesc.map hsurj) a ha
  filter_upwards [hfne,hg,ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_add_lt_slope hsa C)] with n hfne hn hp hlt
  rw [le_div_iff₀ hp] at hn ⊢
  exact le_of_add_le_add_right ((hlt.le.trans hn).trans (hC _ hp.le _ hfne))
lemma Generic.of_equiv {A':TestSystem S d} (h:A'.Generic)
    (hf:A.Pulls A' LinearMap.id) (hg:A'.Pulls A LinearMap.id) :
    A.Generic :=
  h.of_map hf Function.surjective_id (.inr Function.injective_id)
    (by unfold average; rw [hf.cost_eq hg])
public def Semistable (A:TestSystem S d):Prop :=
  ∀ U:Submodule K (d→ K),A.average * finrank K U ≤ A.cost U
lemma failure_sequence (h:¬ A.Generic) :
    ∃ (t:ℕ→ ℝ) (x:ℕ→ d→ K) (s:ℝ),s < A.average ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n,x n ≠ 0) ∧ (∀ n,A.ht (t n) (x n) ≤ s * t n):= by
  unfold Generic at h
  simp only [not_forall,not_eventually] at h
  obtain ⟨t,ht,x,hx,hesc,s,hs,hf⟩:= h
  obtain ⟨φ,hφ,hh⟩:= extraction_of_frequently_atTop (hf.and_eventually
    (hx.and (ht.eventually (eventually_gt_atTop 0))))
  exact ⟨_,_,s,hs,ht.comp hφ.tendsto_atTop,hesc.comp hφ.tendsto_atTop,
    fun n => (hh n).2.1,fun n => ((div_lt_iff₀ (hh n).2.2).mp (not_le.mp (hh n).1)).le⟩
lemma descent (hA:A.DefinedOver E) (h:¬ A.Generic) (hns:¬ A.Semistable) :
    ∃ (e:Type) (_:Fintype e) (B:TestSystem S e),
      Fintype.card e < Fintype.card d ∧ B.DefinedOver E ∧ ¬ B.Generic:= by
  obtain ⟨_,_,_,_,_,_,hx,_⟩:= failure_sequence h
  have hd:= card_pos_of_vector (hx 0)
  have hd':(Fintype.card d:ℝ) ≠ 0:= by positivity
  have he:A.average * Fintype.card d = A.cost ⊤:= div_mul_cancel₀ _ hd'
  obtain ⟨U,hU⟩:= not_forall.mp hns
  have hbot:U ≠ ⊥:= by rintro rfl; simp [cost_bot] at hU
  have htop:U ≠ ⊤:= by
    rintro rfl
    rw [finrank_top,finrank_fintype_fun_eq_card,he] at hU
    exact hU le_rfl
  let b:= (finBasis K ((d→ K) ⧸ U)).equivFun
  let f:= b.toLinearMap.comp U.mkQ
  have hk:LinearMap.ker f = U:= by
    unfold f
    rw [LinearMap.ker_comp_of_ker_eq_bot _ b.ker,Submodule.ker_mkQ]
  have hf:Function.Surjective f:= b.surjective.comp U.mkQ_surjective
  have hne:f ≠ 0:= by
    intro he
    apply htop
    rw [← hk,he,LinearMap.ker_zero]
  obtain ⟨B,hB,hp,hcost⟩:= exists_quotient hA hf
  rw [hk] at hcost
  have heq:= U.finrank_quotient_add_finrank
  have hlt:= Submodule.finrank_lt htop
  rw [finrank_fintype_fun_eq_card] at heq hlt
  have hupos:0 < finrank K U:= by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
  refine ⟨_,_,B,by rw [Fintype.card_fin]; omega,hB,fun hg =>
    h (hg.of_map hp hf (.inl hne) ?_)⟩
  have hqpos:(0:ℝ) < finrank K ((d→ K) ⧸ U):= by exact_mod_cast (show 0 < _ by omega)
  rw [show B.average = B.cost ⊤ / _ from rfl,Fintype.card_fin,le_div_iff₀ hqpos]
  rw [← heq,Nat.cast_add,mul_add] at he
  linarith only [he,hcost,hU]
end TestSystem
lemma JointSubspace.allGeneric (h:JointSubspace S E):AllGeneric E:= by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩:= A.exists_basis
  exact (BasisSystem.generic h (hB E hA)).of_equiv hf hg
lemma semistable_witness (E:LocalCoeff S) (h:¬ JointSubspace S E) :
    ∃ (d:Type) (_:Fintype d) (B:BasisSystem S d)
      (t:ℕ→ ℝ) (x:ℕ→ d→ K) (s₀ s:ℝ),
      B.toTest.DefinedOver E ∧ s₀ < s ∧
      (∀ U:Submodule K (d→ K),s * (finrank K U:ℝ) ≤ B.toTest.cost U) ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n,x n ≠ 0) ∧ (∀ n,B.toTest.ht (t n) (x n) ≤ s₀ * t n):= by
  let Bad (n:ℕ):= ∃ (d:Type) (_:Fintype d) (A:TestSystem S d),
    Fintype.card d = n ∧ A.DefinedOver E ∧ ¬ A.Generic
  have hex:∃ n,Bad n:= by
    by_contra! hc
    apply h
    refine AllGeneric.joint (fun d inst A hA => ?_)
    exact of_not_not (fun hn => hc _ ⟨d,inst,A,rfl,hA,hn⟩)
  obtain ⟨d,inst,A,hnd,hA,hAn⟩:= Nat.find_spec hex
  obtain ⟨B,hf,hg,hB⟩:= A.exists_basis
  specialize hB E hA
  have hBn:¬ B.toTest.Generic:= fun hgen => hAn (hgen.of_equiv hf hg)
  have hss:B.toTest.Semistable:= by
    by_contra hc
    obtain ⟨e,inst',C,hlt,hC⟩:= TestSystem.descent hB hBn hc
    rw [hnd] at hlt
    exact Nat.find_min hex hlt ⟨e,inst',C,rfl,hC⟩
  obtain ⟨t,x,s,hs,hseq⟩:= TestSystem.failure_sequence hBn
  exact ⟨d,inst,B,t,x,s,B.toTest.average,hB,hs,hss,hseq⟩
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Proof
section
section
noncomputable section
namespace OAT.CurvePeriods
variable [Arith.Gauge.MinkowskiLaws.{0,0}]
theorem PolygonTheorem.assemblyStep:PolygonTheorem where
  equivs _ :=
    ⟨⟨JointSubspace.allGeneric,AllGeneric.joint⟩,
      ⟨AllGeneric.allConverge,fun h d _ A hA => (h d A hA).generic⟩⟩
  individual _ _:= TestSystem.HasLimits.polygon
  realizes A t:= A.realizes t
  attained A t:= A.attained t
theorem GeometryResults.assemblyStep:GeometryResults where
  polygon:= PolygonTheorem.assemblyStep
  stableHull _:= TestSystem.Converges.stableHull
  retract:= TestSystem.Converges.retract
  semistable:= semistable_witness
  minimum_mono A t:= A.minimum_mono t
  shortest A t:= A.shortest t
  minimizing A t:= A.minimizing t
  minsum A:= A.minsum
  representative A:= A.representative
  profile A:= A.profile
  divergence A:= A.divergence
  wedge B k:= B.wedge k
  wedge_min B k:= B.wedge_min k
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Reduction.Obstruction
section
section
noncomputable section
namespace OAT.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Marks K}
  {n:Type} [Fintype n] [DecidableEq n] {c:Comparison K n}
  (i:RootI K)
section
open Gauge
private lemma inverse_estimate (X:Matrix n n K) (hx:IsUnit X)
    {E:Place K→ ℝ} {m:ℝ} (h:HasMean E m)
    (E₀:∀ v,0 ≤ E v)
    (bound:∀ v j k,v.abv (X j k) ≤ exp (E v))
    (v:Place K) (j k:n) :
    v.abv (X⁻¹ j k) ≤ exp ((Fintype.card n * (m + log (Fintype.card n))) / v.weight):= by
  let D:ℝ:= Fintype.card n
  let F:= fun v ↦ D * (E v + arch v (log D))
  have hF:HasMean F (D * (m + log D)):= (h.add (hasMean_arch _)).const_mul D
  have hdet (v) (Y:Matrix n n K) (hy:∀ r s,v.abv (Y r s) ≤ exp (E v)) :
      v.abv Y.det ≤ exp (F v):= by
    simpa only [F,D,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_zero,add_zero,
      mul_add,abv_place] using abv_det_le (isSeminorm_abv v) Y (fun _ ↦ E v) (fun _ ↦ 0)
        (fun r s ↦ by rw [add_zero]; exact hy r s)
  have hadj:v.abv (X.adjugate j k) ≤ exp (F v):= by
    rw [adjugate_apply]
    refine hdet _ _ (fun r s ↦ ?_)
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · rw [_root_.map_one]
        exact Real.one_le_exp (E₀ _)
      · rw [_root_.map_zero]
        exact (Real.exp_pos _).le
    · exact bound _ _ _
  have hdet0:= ((isUnit_iff_isUnit_det _).mp hx).ne_zero
  have hlb:= hF.lower_bound (fun w ↦ hdet w X (bound w)) hdet0 v
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)] at hlb
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,_root_.map_mul,
    map_inv₀,inv_mul_le_iff₀ (v.abv.pos hdet0)]
  exact hadj.trans hlb
variable (S n) in
private lemma inv_bound {C:ℝ} (hC:0 ≤ C) :
    ∃ A:ℝ,∀ w:ℝ,1 ≤ w→ ∀ X:Matrix n n K,IsUnit X →
      (∀ v:Place K,v ∉ S→ ∀ j k,v.abv (X j k) ≤ 1) →
      (∀ v:S,∀ j k,v.val.abv (X j k) ≤ exp (C * w)) →
      ∀ v:S,∀ j k,v.val.abv (X⁻¹ j k) ≤ exp (A * w):= by
  obtain ⟨A,hA⟩:= Finite.exists_le (fun v:S ↦
    (Fintype.card n * (S.mass * C + log (Fintype.card n))) / v.val.weight)
  refine ⟨A,?_⟩
  intro w hw X hx hout hin v j k
  have hw':= zero_le_one.trans hw
  have hm:HasMean (S.fill (fun _ ↦ C * w)) (S.mass * (C * w)) :=
    ⟨S.light_fill _,S.mean_fill_const _⟩
  refine (inverse_estimate X hx hm ?_ ?_ v.val j k).trans ?_
  · intro v'
    unfold Marks.fill
    split
    · exact mul_nonneg hC hw'
    · exact le_rfl
  · intro v' r s
    unfold Marks.fill
    split
    · next h => exact hin ⟨v',h⟩ r s
    · next h =>
      rw [Real.exp_zero]
      exact hout v' h _ _
  · rw [Real.exp_le_exp]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hA v) hw')
    rw [div_mul_eq_mul_div,mul_assoc,add_mul,← mul_assoc]
    have hv:= v.val.weight_pos
    gcongr
    exact le_mul_of_one_le_right (Real.log_natCast_nonneg _) hw
end
variable (B:Betti S c)
public abbrev sys:= (B.system i).toTest
public abbrev loc (v:S):= (sys i B).test v
public abbrev obs (v:S) (j:n):= (loc i B v).row j
lemma obs_col (v:S) (X:Matrix n n K) (j k:n) :
    obs i B v j (X.col k) = B.eval i v X j k :=
  Tests.ofMatrix_apply (B.test i v) (B.wt v) j (X.col k)
lemma eval_eq (v:S) (X:Matrix n n K) :
    B.eval i v X = Gauge.evalMatrix (obs i B v) X.col:= by
  ext j k
  exact (obs_col i B v X j k).symm
lemma obs_le (v:S) (j:n) (x:n→ K) (t:ℝ) :
    exp (B.wt v j * t) * ‖obs i B v j x‖ ≤ (loc i B v).mag t x :=
  Tests.le_mag (loc i B v) t j x
lemma obs_le_zeroTime (v:S) (j:n) (x:n→ K) :
    ‖obs i B v j x‖ ≤ (loc i B v).mag 0 x:= by
  simpa only [mul_zero,Real.exp_zero,one_mul] using obs_le i B v j x 0
variable {i B}
lemma loc_le {v:S} {x:n→ K} {t C:ℝ} (hC:0 ≤ C)
    (h:∀ j,exp (B.wt v j * t) * ‖obs i B v j x‖ ≤ C) :
    (loc i B v).mag t x ≤ C :=
  Tests.mag_le hC h
lemma loc_le_zeroTime {v:S} {x:n→ K} {C:ℝ} (hC:0 ≤ C)
    (h:∀ j,‖obs i B v j x‖ ≤ C) :
    (loc i B v).mag 0 x ≤ C :=
  loc_le hC fun j ↦ by rw [mul_zero,Real.exp_zero,one_mul]; exact h j
variable (i B)
lemma loc_pos (v:S) (t:ℝ) {x:n→ K} (hx:x ≠ 0) :
    0 < (loc i B v).mag t x :=
  ((sys i B).spans v).mag_pos t hx
private lemma coarse (R:ℝ) :
    ∃ C,0 ≤ C ∧ ∀ w:ℝ,1 ≤ w→ ∀ v x,(loc i B v).mag w x ≤ exp (R * w) →
      ∀ j,max (v.val.abv (x j)) ‖obs i B v j x‖ ≤ exp (C * w):= by
  choose c hc using fun v j ↦
    ((sys i B).spans v).bound 0
      ((Algebra.linearMap K v.val.Completion).comp (LinearMap.proj j))
  choose d _ hd using fun v ↦ (loc i B v).mag_lip
  obtain ⟨C,hC⟩:= Finite.exists_le
    (fun p:S × n ↦ max 0 (c p.1 p.2) + (d p.1 + R))
  refine ⟨max C 0,le_max_right _ _,fun w hw v x hx j ↦ ?_⟩
  have hw₀:= zero_le_one.trans hw
  have hm:(loc i B v).mag 0 x ≤ exp ((d v + R) * w):= by
    have hh:= hd v 0 w x
    rw [zero_sub,abs_neg,abs_of_nonneg hw₀] at hh
    rw [add_mul,Real.exp_add]
    exact hh.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
  let e:= max 0 (c v j)
  have ee:e + (d v + R) ≤ max C 0:= le_max_of_le_left (hC (v,j))
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ee hw₀))
  rw [add_mul,Real.exp_add]
  have el:= le_mul_of_one_le_right (show 0 ≤ e from le_max_left _ _) hw
  apply max_le
  · rw [← Place.norm_algebraMap]
    refine (hc v j x).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_max_right _ _).trans el)) hm
      (Tests.mag_nonneg ..) (Real.exp_pos _).le
  · exact (obs_le_zeroTime i B v j x).trans <| hm.trans <|
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp ((le_max_left _ _).trans el))
public def NoBand {J:Type} (a A:ℝ) (f:J→ ℝ):Prop :=
  ∀ y z,(∀ j,f j ≤ f z)→ 0 < f z →
    exp (-A) * f z ≤ f y→ exp (-a) * f z ≤ f y
namespace NoBand
variable {J L:Type} {a A:ℝ} {f:J→ ℝ}
lemma pullback (h:NoBand a A f) {r:L→ J} (hr:Function.Surjective r) :
    NoBand a A (f ∘ r) :=
  fun y z hz ↦ h (r y) (r z) (hr.forall.mpr hz)
lemma scale (h:NoBand a A f) {d:ℝ} (hd:0 ≤ d) {g:J→ ℝ}
    (he:∀ j,g j = d * f j) :
    NoBand a A g:= by
  intro y z hmax hz
  rw [he] at hz
  have hd':0 < d:= hd.lt_of_ne (Ne.symm (left_ne_zero_of_mul hz.ne'))
  have hz':= pos_of_mul_pos_right hz hd
  have hm (j):f j ≤ f z:= by
    simpa only [he,mul_le_mul_iff_right₀ hd'] using hmax j
  rw [he,he y,mul_left_comm,mul_le_mul_iff_right₀ hd',mul_left_comm (exp (-a)),
    mul_le_mul_iff_right₀ hd']
  exact h y z hm hz'
end NoBand
public def normal (v:S) (b:Basis n K (n→ K)) (j:n):n→ ℝ :=
  fun z ↦ ‖(B.eval i v (basisMat b))⁻¹ j z‖
variable {i B}
lemma NoBand.normal_transfer {v:S} {b b':Basis n K (n→ K)} {j k:n}
    {a A:ℝ} (h:NoBand a A (normal i B v b' k))
    (hh:∀ l,l ≠ k→ b.repr (b' l) j = 0) :
    NoBand a A (normal i B v b j):= by
  let P:= (b.toMatrix b').map (algebraMap K v.val.Completion)
  have him:= fun b ↦ (isUnit_iff_isUnit_det _).mp (B.unit_eval i v (basisMat_unit b))
  have he:B.eval i v (basisMat b) * P = B.eval i v (basisMat b'):= by
    rw [eval_eq,eval_eq]
    exact Gauge.evalMatrix_mul b (obs i B v) b'
  have he':(B.eval i v (basisMat b))⁻¹ = P * (B.eval i v (basisMat b'))⁻¹:= by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc,he,mul_nonsing_inv _ (him b')]
  apply h.scale (norm_nonneg (P j k))
  intro z
  rw [normal,he',Matrix.mul_apply,Fintype.sum_eq_single k,norm_mul]
  · rfl
  · intro l hl
    rw [show P j l = 0 from by simp [P,Basis.toMatrix_apply,hh l hl],zero_mul]
public def Allowed (c:Comparison K n) (v:S):Prop:= v.val.IsInf ∨ c = 1
omit [DecidableEq n] in
lemma Allowed.choose_star {v:S} (h:Allowed c v) :
    ∃ star,v = S.inf star ∨ (c = 1 ∧ ∃ p,v = S.fin p):= by
  induction v using S.elim with
  | arch _ => exact ⟨_,.inl rfl⟩
  | nonarch p =>
    obtain ⟨star⟩:Nonempty (NumberField.InfinitePlace K):= inferInstance
    exact ⟨star,.inr ⟨Or.resolve_left h (Place.not_isInf_fin _),p,rfl⟩⟩
private lemma obstruction_of_mag
    (key:Key i c) {v:S} (hv:Allowed c v)
    {κ:ℝ} (hκ:0 < κ) (hm:∀ u,κ * Fintype.card n ≤ ∑ j,B.wt u j)
    (R:ℝ) {a:ℝ} (ha:0 < a) (A:ℝ) :
    ∀ᶠ t:ℝ in atTop,∀ k b,
      (∀ p:Place K,p ∉ S→ ∀ j l,p.abv (basisMat b j l) ≤ 1) →
      (∀ u l,(loc i B u).mag ⌈t⌉₊ (b l) ≤ exp (R * ⌈t⌉₊)) →
      (∀ u l,l ≠ k→ (loc i B u).mag ⌈t⌉₊ (b l) ≤ 1) →
      NoBand (a * t) (A * t) (normal i B v b k):= by
  obtain ⟨star,hstar⟩:= hv.choose_star
  obtain ⟨C,hC₀,hC⟩:= coarse i B R
  obtain ⟨C',hC'⟩:= inv_bound S n hC₀
  obtain ⟨A',hA',hA'C,hA'C',hA'A⟩ :
      ∃ A',0 < A' ∧ C ≤ A' ∧ C' ≤ A' ∧ A ≤ A' :=
    ⟨max 1 (max C (max C' A)),by positivity,
      le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩
  let D (k y z:n) (h:y ≠ z):KeyData i c S:= {
    toBetti:= B
    κ:= κ
    κ_pos:= hκ
    mean:= hm
    tilt:= v
    star:= star
    tilt_case:= hstar
    k:= k
    y:= y
    z:= z
    yz:= h
    a:= a / 2
    A:= A'
    a_pos:= by positivity
    A_pos:= hA' }
  have bad:∀ᶠ w in atTop,∀ k y z h X,¬ (D k y z h).Sample w X:= by
    simp only [eventually_all]
    intro k y z h
    have H:= key S (D k y z h)
    simpa only [KeyData.Unbounded,not_forall,not_exists,not_and,eventually_atTop] using H
  filter_upwards [tendsto_nat_ceil_atTop.eventually bad,eventually_ge_atTop (1:ℝ)] with
    t badt ht k b hout hx hsmall y z hmax hz hlow
  have ht₀:= zero_le_one.trans ht
  by_cases he:y = z
  · rw [he]
    exact mul_le_of_le_one_left hz.le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))
  have hw:= Nat.le_ceil t
  have hb:= ht.trans hw
  have hc u l j:= max_le_iff.mp (hC _ hb u _ (hx u l) j)
  have hci:= hC' _ hb _ (basisMat_unit b) hout (fun u j l ↦ (hc u l j).1)
  have hexp:= Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'C (ht₀.trans hw))
  by_contra! hhi
  apply badt k y z he (basisMat b)
  refine {
    pos:= Nat.ceil_pos.mpr (zero_lt_one.trans_le ht)
    unit:= basisMat_unit b
    integral:= fun h ↦ hout _ h
    small:= ?_
    eval_le:= ?_
    bound:= fun u j l ↦ (hc u l j).1.trans hexp
    bound_inv:= fun u j l ↦ (hci u j l).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'C' (ht₀.trans hw)))
    tilt_max:= hmax
    tilt_pos:= hz
    tilt_lo:= ?_
    tilt_hi:= ?_ }
  · intro u j l hl
    change ‖B.eval i u _ j l‖ ≤ exp (-B.wt u j * _)
    rw [← obs_col,neg_mul,Real.exp_neg,
      ← one_div,le_div_iff₀' (Real.exp_pos _)]
    exact (obs_le i B u j _ _).trans (hsmall u l hl)
  · intro u j l
    change ‖B.eval i u _ j l‖ ≤ _
    rw [← obs_col]
    exact (hc u l j).2.trans hexp
  · refine (le_div_iff₀ hz).mpr ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      hz.le).trans hlow)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul hA'A hw ht₀ hA'.le)
  · refine (div_le_iff₀ hz).mpr (hhi.le.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hz.le))
    change _ ≤ -(a / 2) * _
    rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht,Nat.ceil_lt_add_one ht₀]) ha.le
variable [GeometryResults]
lemma obstruction_of_basis
    (key:Key i c) {v:S} (hv:Allowed c v)
    {κ:ℝ} (hκ:0 < κ) (hm:∀ u,κ * Fintype.card n ≤ ∑ j,B.wt u j)
    {δ g:ℝ} (hδ:0 < δ) (hg:0 ≤ g)
    {a:ℝ} (ha:0 < a) (A:ℝ) :
    ∀ᶠ t in atTop,∀ k (b:Basis n K (n→ K)),
      (∀ l,(sys i B).ht t (b l) ≤ (if l = k then g else 0) * t - δ * t) →
      NoBand (a * t) (A * t) (normal i B v b k):= by
  obtain ⟨C,hC⟩:= GeometryResults.representative (sys i B)
  obtain ⟨L,hL₀,hL⟩:= (sys i B).ht_lip
  filter_upwards [obstruction_of_mag key hv hκ hm g ha A,eventually_add_lt_slope hδ (L+C),
    eventually_ge_atTop 0] with t ho ht ht₀ k b hb
  choose z hz harch hnon using fun l ↦ hC ⌈t⌉₊ (b l) (b.ne_zero l)
  let b':= b.unitsSMul (fun l ↦ Units.mk0 (z l) (hz l))
  have hb' l:b' l = z l • b l:= by
    simp only [b',Basis.unitsSMul_apply,Units.smul_def,Units.val_mk0]
  rw [zero_mul,zero_add] at ht
  have he:L * |(⌈t⌉₊:ℝ) - t| ≤ L:= by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil t))]
    exact mul_le_of_le_one_right hL₀ (sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one ht₀).le)
  have hbnd (u:S) (l) :
      (loc i B u).mag ⌈t⌉₊ (b' l) ≤ exp ((if l = k then g else 0) * t):= by
    rw [loc,← TestSystem.mag_marked,hb']
    by_cases hu:u.val.IsInf
    · refine (harch l u.val hu).trans (Real.exp_le_exp.mpr ?_)
      linear_combination hL (⌈t⌉₊:ℝ) t (b l) + he + hb l + ht.le
    · refine (hnon l u.val hu).trans (Real.one_le_exp ?_)
      exact mul_nonneg (by split <;> positivity) ht₀
  refine NoBand.normal_transfer (ho k b' ?_ ?_ ?_) ?_
  · intro p hp j l
    refine (le_supNormAt p (b' l) j).trans ?_
    rw [hb',← (sys i B).mag_unmarked ⌈t⌉₊ hp]
    exact hnon l p (fun h ↦ hp (S.mem_of_isInf h))
  · intro u l
    have hl:(if l = k then g else 0) ≤ g:= by split <;> simp [hg]
    exact (hbnd u l).trans (Real.exp_le_exp.mpr (mul_le_mul hl (Nat.le_ceil t) ht₀ hg))
  · intro u l hl
    simpa only [if_neg hl,zero_mul,Real.exp_zero] using hbnd u l
  · intro l hl
    simp [hb',hl]
omit [GeometryResults] [DecidableEq n] in
lemma ordinate_card (f:ℕ→ ℝ) (e:n ≃ Fin (Fintype.card n)) :
    ordinate f (Fintype.card n) = ∑ j,f (e j).val :=
  (Fin.sum_univ_eq_sum_range _ _).symm.trans (e.sum_comp _).symm
lemma obstruction_centered
    (key:Key i c) {v:S} (hv:Allowed c v)
    {κ:ℝ} (hκ:0 < κ) (hm:∀ u,κ * Fintype.card n ≤ ∑ j,B.wt u j)
    {d g:ℝ}
    (hc:(sys i B).cost ⊤ = g - Fintype.card n * d)
    {ε:ℝ} (hε:0 ≤ ε)
    (hεd:Fintype.card n * ε < d)
    (hεg:Fintype.card n * ε < g)
    {a:ℝ} (ha:0 < a) (A:ℝ) :
    ∀ᶠ t in atTop,∀ j (b:Basis n K (n→ K)),
      (∀ x,x ≠ 0→ (0 - d - ε) * t ≤ (sys i B).ht t x) →
      (∀ x,b.repr x j ≠ 0→ (g - d - ε) * t ≤ (sys i B).ht t x) →
      NoBand (a * t) (A * t) (normal i B v b j):= by
  have hg:= (mul_nonneg (Nat.cast_nonneg _) hε).trans hεg.le
  obtain ⟨C,hC⟩:= GeometryResults.minsum (sys i B)
  obtain ⟨p,hpe,hpd,hpg⟩:∃ p,Fintype.card n * ε < p ∧ p < d ∧ p < g:= by
    simpa only [lt_min_iff] using exists_between (lt_min hεd hεg)
  filter_upwards [
    obstruction_of_basis key hv hκ hm (sub_pos.mpr hpd) hg ha A,
    eventually_add_lt_slope hpe C,
    eventually_ge_atTop 0] with t ho he ht j b lo high
  let e:= Fintype.equivFin n
  obtain ⟨b',hb'⟩:= GeometryResults.minimizing (sys i B) t e
  obtain ⟨k,hk⟩:∃ k,b.repr (b' k) j ≠ 0:= by
    by_contra! hall
    have hz:b.coord j = 0:= b'.ext hall
    have h:= DFunLike.congr_fun hz (b j)
    simp at h
  let residual l:= (sys i B).ht t (b' l) - ((if l = k then g else 0) - d - ε) * t
  have sum_re:∑ l,residual l < p * t:= by
    have h:= (abs_le.mp (hC t ht)).2
    rw [hc,ordinate_card _ e] at h
    simp_rw [residual,show ∀ l,_ = _ from hb']
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
    rw [Finset.sum_ite_eq' Finset.univ k (fun _ => g),if_pos (Finset.mem_univ k)]
    linear_combination h + he
  have re l:0 ≤ residual l:= by
    unfold residual
    rw [sub_nonneg]
    split
    · next h => subst l; exact high _ hk
    · exact lo _ (b'.ne_zero l)
  have rem l:residual l < p * t :=
    lt_of_le_of_lt (Finset.single_le_sum (fun s _ ↦ re s) (Finset.mem_univ l)) sum_re
  refine NoBand.normal_transfer (ho k b' ?_) ?_
  · intro l
    have h:= (rem l).le
    unfold residual at h
    linear_combination h + mul_nonneg hε ht
  · intro l hl
    by_contra hne
    have h:= (rem l).trans_le (mul_le_mul_of_nonneg_right hpg.le ht)
    unfold residual at h
    rw [if_neg hl] at h
    linarith only [high _ hne,h]
end OAT.CurvePeriods.Reduction
namespace OAT.CurvePeriods.Reduction
open Finset Module
variable {F L J V:Type} [Field F] [NormedField L] [Algebra F L]
  [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V]
  (b:Basis J F V) (T:J→ V →ₗ[F] L)
private lemma drop_row {w:J→ ℝ} (hw:∀ j,0 < w j)
    (r s:Finset J) (h:s.card < r.card) :
    ∃ i ∈ r,∀ x:V,
      (∀ j,b.repr x j ≠ 0→ j ∈ s) →
      ∀ M:ℝ,0 ≤ M→ (∀ j ∈ r.erase i,w j * ‖T j x‖ ≤ M) →
      w i * ‖T i x‖ ≤ (Fintype.card J:ℝ) * M:= by
  have hdep:¬ LinearIndependent L (fun i:r ↦ fun j:s ↦ T i (b j)):= by
    intro hi
    have:= hi.fintype_card_le_finrank
    rw [finrank_fintype_fun_eq_card,Fintype.card_coe,Fintype.card_coe] at this
    exact h.not_ge this
  obtain ⟨g,hg,j,hj⟩:= Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨i,hi⟩:∃ i:r,∀ k:r,‖g k‖ / w k ≤ ‖g i‖ / w i:= by
    have:Nonempty (r:Type):= ⟨j⟩
    exact Finite.exists_max _
  have hp:= lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hw j.val)) (hi j)
  refine ⟨i,i.property,?_⟩
  intro x hx M hM hm
  let f:V →ₗ[F] L:= ∑ k:r,g k • T k
  have hf y:f y = ∑ k:r,g k * T k y:= by simp [f,smul_eq_mul]
  have hf0:f x = 0:= by
    rw [← b.sum_repr x,map_sum]
    refine sum_eq_zero fun l _ ↦ ?_
    rw [map_smul]
    by_cases hl:b.repr x l = 0
    · rw [hl,zero_smul]
    · have e:f (b l) = 0:= by
        rw [hf]
        simpa [smul_eq_mul] using congrFun hg ⟨l,hx l hl⟩
      rw [e,smul_zero]
  rw [hf,← add_sum_erase _ _ (mem_univ i),add_eq_zero_iff_eq_neg] at hf0
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,div_mul_cancel₀ _ (hw i.val).ne',← norm_mul,hf0,norm_neg,
    mul_left_comm]
  have hcard:(univ.erase i).card ≤ Fintype.card J :=
    (card_erase_le ..).trans (by rw [card_univ,Fintype.card_coe]; exact card_le_univ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hp.le hM))
  rw [← nsmul_eq_mul,← sum_const]
  refine norm_sum_le_of_le _ ?_
  intro k hk
  have hk':k.val ∈ r.erase i:= mem_erase.mpr
    ⟨fun h' ↦ (mem_erase.mp hk).1 (Subtype.ext h'),k.property⟩
  rw [norm_mul]
  specialize hi k
  rw [div_le_iff₀ (hw _)] at hi
  exact le_trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm _ hk') hp.le)
private lemma row_match_aux {w:J→ ℝ} (hw:∀ j,0 < w j) (σ:J→ ℝ)
    (r s:Finset J) (h:r.card = s.card) :
    ∃ e:Equiv.Perm J,(∀ j ∈ r,e j ∈ s) ∧
      ∀ (x:V) (a:ℝ),(∀ j,b.repr x j ≠ 0→ j ∈ s ∧ σ j ≤ a) →
      ∀ M:ℝ,0 ≤ M→ (∀ j ∈ r,σ (e j) ≤ a→ w j * ‖T j x‖ ≤ M) →
      ∀ j ∈ r,w j * ‖T j x‖ ≤ (Fintype.card J:ℝ) ^ s.card * M:= by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have:= card_eq_zero.mp h
      subst r
      exact ⟨Equiv.refl _,by simp⟩
    obtain ⟨k,hk,hkmax⟩:= s.exists_max_image σ hs
    obtain ⟨i,hi,hdrop⟩:= drop_row b T hw r (s.erase k)
      (h.symm ▸ card_erase_lt_of_mem hk)
    obtain ⟨e,he,he'⟩:= ih (s.erase k) (erase_ssubset hk) (r.erase i)
      (by rw [card_erase_of_mem hi,card_erase_of_mem hk,h])
    let g:= e.trans (Equiv.swap (e i) k)
    have gi:g i = k:= Equiv.swap_apply_left _ _
    have ge j (hj:j ∈ r.erase i):g j = e j :=
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne (mem_erase.mp hj).1)
        (mem_erase.mp (he j hj)).1
    have hg j (hj:j ∈ r):g j ∈ s:= by
      by_cases hji:j = i
      · rwa [hji,gi]
      · have hj':= mem_erase.mpr ⟨hji,hj⟩
        rw [ge j hj']
        exact (mem_erase.mp (he j hj')).2
    refine ⟨g,hg,?_⟩
    intro x a hx M hM hm j hj
    have hc:(1:ℝ) ≤ Fintype.card J:= by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨k⟩)
    by_cases ha:σ k ≤ a
    · exact (hm j hj ((hkmax _ (hg j hj)).trans ha)).trans
        (le_mul_of_one_le_left hM (one_le_pow₀ hc))
    have hx' l (hl:b.repr x l ≠ 0):l ∈ s.erase k ∧ σ l ≤ a :=
      let ⟨hl₁,hl₂⟩:= hx l hl
      ⟨mem_erase.mpr ⟨fun h' ↦ ha (h' ▸ hl₂),hl₁⟩,hl₂⟩
    have hb:= he' x a hx' M hM fun l hl hla ↦
      hm l (mem_erase.mp hl).2 ((ge l hl) ▸ hla)
    rw [← card_erase_add_one hk,pow_succ',mul_assoc]
    by_cases hji:j = i
    · rw [hji]
      exact hdrop x (fun l hl ↦ (hx' l hl).1) _ (by positivity) hb
    · exact (hb j (mem_erase.mpr ⟨hji,hj⟩)).trans
        (le_mul_of_one_le_left (by positivity) hc)
omit [DecidableEq J] in
lemma row_match {w:J→ ℝ} (hw:∀ j,0 < w j) (σ:J→ ℝ) :
    ∃ e:Equiv.Perm J,
      ∀ (x:V) (a:ℝ),(∀ j,b.repr x j ≠ 0→ σ j ≤ a) →
      ∀ M:ℝ,0 ≤ M→ (∀ j,σ (e j) ≤ a→ w j * ‖T j x‖ ≤ M) →
      ∀ j,w j * ‖T j x‖ ≤ Real.exp ((Fintype.card J:ℝ) ^ Fintype.card J) * M:= by
  classical
  obtain ⟨e,-,h⟩:= row_match_aux b T hw σ univ univ rfl
  simp only [mem_univ,true_and,true_implies,card_univ] at h
  refine ⟨e,fun x a hx M hM hm j ↦ (h x a hx M hM hm j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) hM
end OAT.CurvePeriods.Reduction
end
end
end

-- CurvePeriods.ComparisonPower
section
section
noncomputable section
namespace OAT.CurvePeriods
open scoped Classical Kronecker
open NumberField
variable {K n m:Type} [Field K] [Fintype n] [Fintype m]
public def Comparison.reindex (e:n ≃ m) (c:Comparison K n):Comparison K m :=
  .ofUnit (fun v => (c.mat v).submatrix e.symm e.symm)
    (fun v => (Matrix.isUnit_submatrix_equiv _ _).mpr (c.unit v))
@[simp] lemma Comparison.mat_reindex (e:n ≃ m) (c:Comparison K n) (v) :
    (c.reindex e).mat v = (c.mat v).submatrix e.symm e.symm:= rfl
public def Projection.reindex (e:n ≃ m) (c:Comparison K n):Projection c (c.reindex e) where
  mat:= (1:Matrix n n ℚ).submatrix e.symm (Equiv.refl n)
  surjective:= by
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨(1:Matrix n n ℚ).submatrix (Equiv.refl n) e.symm,?_⟩
    rw [Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.submatrix_one _ e.symm.injective]
  intertwine v:= by
    rw [← Matrix.submatrix_map,Matrix.map_one _ (map_zero _) (map_one _),
      Comparison.mat_reindex,Matrix.submatrix_mul_equiv]
    nth_rw 1 [show c.mat v = (c.mat v).submatrix (Equiv.refl n) (Equiv.refl n) from rfl]
    rw [Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.mul_one]
lemma CmpFamily.reindex (A:CmpFamily K) (e:n ≃ m) {c:Comparison K n}
    (h:A.mem c):A.mem (c.reindex e) :=
  A.quot (.reindex e c) h
public def Comparison.tensorPow (c:Comparison K n):(k:ℕ)→ Comparison K (Fin k→ n)
  | 0 => 1
  | k+1 => (c.prod (c.tensorPow k)).reindex (Fin.consEquiv _)
lemma CmpFamily.tensorPow (A:CmpFamily K) (k:ℕ) {c:Comparison K n}
    (h:A.mem c):A.mem (c.tensorPow k):= by
  induction k with
  | zero => rw [Comparison.tensorPow]; exact A.one
  | succ k ih =>
    rw [Comparison.tensorPow]
    exact A.reindex _ (A.prod h ih)
lemma Comparison.mat_tensorPow_apply (c:Comparison K n) (k:ℕ)
    (v) (x y:Fin k→ n) :
    (c.tensorPow k).mat v x y = ∏ i,c.mat v (x i) (y i):= by
  induction k with
  | zero =>
    rw [Comparison.tensorPow,Comparison.mat_one,Matrix.one_apply,
      if_pos (Subsingleton.elim x y),Fin.prod_univ_zero]
  | succ k ih =>
    rw [Comparison.tensorPow,Comparison.mat_reindex,Comparison.mat_prod,
      Matrix.submatrix_apply,Matrix.kroneckerMap_apply,ih,Fin.prod_univ_succ]
    rfl
lemma Comparison.mat_tensorPow (c:Comparison K n) (k:ℕ) (v) :
    (c.tensorPow k).mat v = Matrix.of fun x y => ∏ i,c.mat v (x i) (y i):= by
  ext
  exact c.mat_tensorPow_apply ..
public def Comparison.compound (k:ℕ) (c:Comparison K n) :
    Comparison K (Set.powersetCard n k) :=
  .ofUnit (fun v => (c.mat v).compound k) (fun v => Matrix.compound_isUnit _ (c.unit v))
@[simp] lemma Comparison.mat_compound (k:ℕ) (c:Comparison K n) (v) :
    (c.compound k).mat v = (c.mat v).compound k:= rfl
@[simp] lemma Comparison.compound_one (k:ℕ) :
    (1:Comparison K n).compound k = 1 :=
  Comparison.ext _ _ fun v => by simp
public def Projection.exterior [DecidableEq n] (k:ℕ) (c:Comparison K n) :
    Projection (c.tensorPow k) (c.compound k) where
  mat:= Matrix.exteriorQuot n k ℚ
  surjective:= Matrix.exteriorQuot_surjective
  intertwine v:= by
    rw [Matrix.exteriorQuot_map,Comparison.mat_tensorPow,Comparison.mat_compound,
      Matrix.compound_times_exteriorQuot]
    rfl
lemma CmpFamily.compound (A:CmpFamily K) (k:ℕ) {c:Comparison K n}
    (h:A.mem c):A.mem (c.compound k) :=
  A.quot (.exterior k c) (A.tensorPow k h)
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Reduction.Gap
section
section
noncomputable section
namespace OAT.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Marks K}
  {n:Type} [Fintype n] [DecidableEq n] {c:Comparison K n}
  (i:RootI K)
variable (B:Betti S c)
lemma total_cost :
    (sys i B).cost ⊤ = ∑ v,v.val.weight * ∑ j,B.wt v j :=
  (B.system i).cost
lemma mass_pos (S:Marks K):0 < S.mass:= by
  obtain ⟨w⟩:Nonempty (NumberField.InfinitePlace K):= inferInstance
  exact Finset.sum_pos (fun v _ ↦ v.val.weight_pos)
    ⟨S.inf w,Finset.mem_univ _⟩
section
open Finset
public def iu:S→ ℝ :=
  S.elim (fun _ ↦ 1) (fun _ ↦ 0)
private lemma iu_nonneg (v:S):0 ≤ iu v :=
  S.elim (motive:= fun v ↦ 0 ≤ iu v) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) v
private lemma iu_sum:∑ v:S,v.val.weight * iu v = 1:= by
  rw [S.sum]
  simp [iu,Place.sum_weight_inf]
variable (τ:n→ ℝ) (f:S→ ℝ) (e:S→ Equiv.Perm n)
public def modified:Betti S c where
  r:= B.r
  unit:= B.unit
  wt v j:= B.wt v j - (f v + iu v * τ (e v j))
  compat p v:= by
    intro j l hjl
    refine B.compat p v ?_
    simpa [iu] using hjl
private lemma mod_local (v:S) :
    ∑ j,(modified B τ f e).wt v j =
      (∑ j,B.wt v j) - (f v * Fintype.card n + iu v * ∑ j,τ j):= by
  simp only [modified]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,Equiv.sum_comp (e v),
    sum_const,card_univ,nsmul_eq_mul,mul_comm (f v)]
private lemma mod_cost {g:ℝ} (hc:(sys i B).cost ⊤ = g + ∑ j,τ j) :
    (sys i (modified B τ f e)).cost ⊤ = g - Fintype.card n * ∑ v,v.val.weight * f v:= by
  rw [total_cost]
  simp_rw [mod_local,mul_sub,mul_add,← mul_assoc]
  rw [sum_sub_distrib,← total_cost i,hc,sum_add_distrib,← sum_mul,← sum_mul,iu_sum]
  ring
private lemma choose_center [Nonempty n] {g:ℝ} (hg:0 < g)
    (hc:(sys i B).cost ⊤ = g + ∑ j,τ j) :
    ∃ (f:S→ ℝ) (κ:ℝ),0 < κ ∧
      (0 < ∑ v,v.val.weight * f v) ∧
      ∀ e v,κ * Fintype.card n ≤ ∑ j,(modified B τ f e).wt v j:= by
  have hn:(0:ℝ) < Fintype.card n:= Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨κ,hκ,hκg⟩:= exists_between (div_pos hg (mul_pos hn (mass_pos S)))
  rw [lt_div_iff₀ (mul_pos hn (mass_pos S)),← mul_assoc] at hκg
  let f (v:S) :=
    ((∑ j,B.wt v j) - iu v * ∑ j,τ j) / Fintype.card n - κ
  have hf e v:∑ j,(modified B τ f e).wt v j = κ * Fintype.card n:= by
    rw [mod_local]
    dsimp only [f]
    rw [sub_mul,div_mul_cancel₀ _ hn.ne']
    ring
  refine ⟨f,κ,hκ,?_,fun e v ↦ (hf e v).ge⟩
  have he:= mod_cost i B τ f (fun _ ↦ Equiv.refl _) hc
  rw [total_cost] at he
  simp_rw [hf] at he
  rw [← sum_mul,← Marks.mass,mul_comm] at he
  have h:= sub_pos.mpr (he ▸ hκg)
  rwa [sub_sub_cancel,mul_pos_iff_of_pos_left hn] at h
private lemma permute (t:ℝ) (ht:0 ≤ t) (b:Basis n K (n→ K)) :
    ∃ e,∀ x:n→ K,x ≠ 0→ ∀ a,(∀ j,b.repr x j ≠ 0→ τ j ≤ a) →
      (sys i B).ht t x ≤ (sys i (modified B τ f e)).ht t x +
        (S.mass * (Fintype.card n:ℝ) ^ Fintype.card n +
          ((∑ v,v.val.weight * f v) + a) * t):= by
  choose e he using fun v ↦ row_match b (obs i B v) (fun j ↦ Real.exp_pos (B.wt v j * t)) τ
  refine ⟨e,fun x hx a ha ↦ ?_⟩
  let C:= (Fintype.card n:ℝ) ^ Fintype.card n
  let B':= modified B τ f e
  have heq:∑ v:S,v.val.weight * (C + (f v + iu v * a) * t) =
      S.mass * C + ((∑ v,v.val.weight * f v) + a) * t:= by
    simp_rw [mul_add,← mul_assoc]
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    simp_rw [mul_add,← mul_assoc]
    rw [sum_add_distrib,← sum_mul,iu_sum,one_mul]
    rfl
  rw [← heq]
  apply TestSystem.ht_le_of_marked hx
  intro v
  let m:= (loc i B' v).mag t x
  have hm:0 < m:= loc_pos i B' v t hx
  rw [Real.exp_add,mul_assoc]
  refine loc_le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hm.le)) ?_
  refine he v x a ha _ (mul_nonneg (Real.exp_pos _).le hm.le) ?_
  intro j hj
  have hw:B.wt v j ≤ (f v + iu v * a) + B'.wt v j:= by
    change _ ≤ _ + (B.wt v j - (f v + iu v * τ (e v j)))
    linear_combination mul_le_mul_of_nonneg_left hj (iu_nonneg v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (obs_le i B' v j x t) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw ht))
    (norm_nonneg _)
end
variable {i B}
lemma obstruction_graded [GeometryResults]
    (key:Key i c) {v:S} (hv:Allowed c v)
    {t:ℕ→ ℝ} (ht:Tendsto t atTop atTop)
    {b:ℕ→ Basis n K (n→ K)}
    {σ:n→ ℝ}
    (lo:∀ δ:ℝ,0 < δ→ ∀ᶠ s in atTop,∀ x j,(b s).repr x j ≠ 0 →
      (σ j - δ) * t s ≤ (sys i B).ht (t s) x)
    (sum:(sys i B).cost ⊤ = ∑ j,σ j)
    {k:n} (top:∀ j ≠ k,σ j < σ k)
    {a:ℝ} (ha:0 < a) (A:ℝ) :
    ∀ᶠ s in atTop,NoBand (a * t s) (A * t s) (normal i B v (b s) k):= by
  have:Nonempty n:= ⟨k⟩
  obtain ⟨g,hg,gap⟩:∃ g,0 < g ∧ ∀ j ≠ k,σ j ≤ σ k - g:= by
    have h:∀ᶠ r in 𝓝[>] (0:ℝ),∀ j ≠ k,σ j ≤ σ k - r:= by
      rw [eventually_all]
      intro j
      rw [eventually_all]
      intro hj
      simp_rw [le_sub_comm]
      exact (eventually_le_nhds (sub_pos.mpr (top j hj))).filter_mono nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin.and h).exists)
  let τ j:= σ j - if j = k then g else 0
  have hc:(sys i B).cost ⊤ = g + ∑ j,τ j:= by
    simp [sum,τ,Finset.sum_sub_distrib]
  have tk:τ k = σ k - g:= by simp [τ]
  have tmax j:τ j ≤ τ k:= by
    by_cases hj:j = k
    · rw [hj]
    · simpa [τ,hj] using gap j hj
  obtain ⟨f,κ,hκ,hd,hm⟩:= choose_center i B τ hg hc
  let d:= ∑ v,v.val.weight * f v
  have hn:(0:ℝ) < Fintype.card n:= Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ε,hε,hεd,hεg⟩ :
      ∃ ε,0 < ε ∧ Fintype.card n * ε < d ∧ Fintype.card n * ε < g:= by
    simpa only [lt_div_iff₀' hn,lt_min_iff] using
      exists_between (div_pos (lt_min hd hg) hn)
  have obstruction:= eventually_all.mpr fun e ↦ ht.eventually
    (obstruction_centered key hv hκ (hm e) (mod_cost i B τ f e hc)
      hε.le hεd hεg ha A)
  let C:= S.mass * (Fintype.card n:ℝ) ^ Fintype.card n
  filter_upwards [ht.eventually (eventually_ge_atTop 0),lo _ (half_pos hε),
    ht.eventually (eventually_add_lt_slope (half_lt_self hε) C),obstruction] with
    s ht₀ hlow herr hobs
  obtain ⟨e,he⟩:= permute i B τ f (t s) ht₀ (b s)
  refine hobs e k (b s) ?_ ?_
  · intro x hx
    have hne:((b s).repr x).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff _ (b s).repr.injective).mpr hx)
    obtain ⟨j,hj,hmax⟩:= Finset.exists_max_image _ τ hne
    have high:= he x hx (τ j) (fun l hl ↦ hmax l (Finsupp.mem_support_iff.mpr hl))
    have hjσ:τ j ≤ σ j:= sub_le_self _ (by split <;> positivity)
    dsimp only [C] at herr
    linear_combination high + hlow x j (Finsupp.mem_support_iff.mp hj) + herr.le
      + mul_le_mul_of_nonneg_right hjσ ht₀
  · intro x hxk
    have hx:x ≠ 0:= by rintro rfl; simp at hxk
    have high:= he x hx (τ k) (fun j _ ↦ tmax j)
    rw [tk] at high
    dsimp only [C] at herr
    linear_combination high + hlow x k hxk + herr.le
variable (i B)
public def wedge (k:ℕ):Betti S (c.compound k) where
  r v:= (B.r v).compound k
  unit v:= Matrix.compound_isUnit _ (B.unit v)
  wt v I:= ∑ j ∈ I.val,B.wt v j
  compat p v:= by
    rw [Comparison.mat_compound,← Matrix.compound_map,
      ← Matrix.compound_inv k ((isUnit_iff_isUnit_det _).mp (B.unit_r_map _ ℂ)),
      ← Matrix.compound_transpose,← Matrix.compound_mul,← Matrix.compound_mul]
    intro I J hne
    by_contra hb
    refine hne (Matrix.compound_weight_eq ?_ I J hb)
    intro x y h
    exact of_not_not (fun h' ↦ h (B.compat p v h'))
variable (k:ℕ)
lemma wt_wedge (v:S) (I) :
    (wedge B k).wt v I = ∑ j ∈ I.val,B.wt v j:= rfl
lemma test_wedge (v:S) :
    (wedge B k).test i v = (B.test i v).compound k:= by
  induction v using S.elim with
  | arch v =>
    simp only [Betti.test_inf,Betti.chart,Matrix.compound_map,Comparison.mat_compound,
      wedge,Matrix.compound_mul,Matrix.compound_transpose]
  | nonarch p =>
    simp only [Betti.test_fin,Matrix.compound_map,wedge]
lemma sys_wedge :
    sys i (wedge B k) = ((B.system i).compound k).toTest:= by
  apply congrArg BasisSystem.toTest
  simp only [Betti.system,BasisSystem.compound]
  congr 1
  exact funext (test_wedge i B k)
lemma eval_wedge (v:S) (b:Basis n K (n→ K)) :
    (wedge B k).eval i v (basisMat (compoundBasis k b)) =
      (B.eval i v (basisMat b)).compound k:= by
  rw [Betti.eval,basisMat_compoundBasis,test_wedge,← Matrix.compound_map,
    ← Matrix.compound_mul]
  rfl
lemma obs_wedge (v:S) (b:Basis n K (n→ K)) (I J:powersetCard n k) :
    obs i (wedge B k) v I (compoundBasis k b J) =
      (B.eval i v (basisMat b)).compound k I J:= by
  rw [← eval_wedge]
  exact obs_col i _ v (basisMat (compoundBasis k b)) I J
variable {i B k}
omit [DecidableEq n] in
lemma Allowed.compound {v:S} (hv:Allowed c v) (k:ℕ) :
    Allowed (c.compound k) v :=
  Or.imp id (fun h ↦ by rw [h,Comparison.compound_one]) hv
lemma norm_sign {F:Type} [NormedField F] (u:ℤˣ) :
    ‖((u:ℤ):F)‖ = 1:= by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
lemma NoBand.jacobi {v:S} {b:Basis n K (n→ K)}
    {l:ℕ} (h:l + k = Fintype.card n) {K₀:powersetCard n k}
    {a A:ℝ} (hb:NoBand a A (normal i (wedge B k) v (compoundBasis k b) K₀)) :
    NoBand a A (fun I ↦ ‖obs i (wedge B l) v I (compoundBasis l b (powersetCard.compl h K₀))‖):= by
  have hu:= (isUnit_iff_isUnit_det _).mp (B.unit_eval i v (basisMat_unit b))
  refine (hb.pullback (powersetCard.compl h).symm.surjective).scale
    (norm_nonneg (B.eval i v (basisMat b)).det) ?_
  intro I
  obtain ⟨J,rfl⟩:= (powersetCard.compl h).surjective I
  rw [Function.comp_apply,Equiv.symm_apply_apply,normal,eval_wedge,
    ← Matrix.compound_inv k hu,obs_wedge,← Matrix.compound_inv_apply h hu,norm_mul,norm_mul]
  rw [norm_sign,one_mul]
open Finset in
private lemma separation_sum {s:n→ ℝ} {d:ℝ} {I:powersetCard n k}
    (lo:∀ j ∉ I.val,s j ≤ d) (hi:∀ j ∈ I.val,d < s j) :
    ∀ J:powersetCard n k,J ≠ I→ ∑ j ∈ J.val,s j < ∑ j ∈ I.val,s j:= by
  intro J h
  obtain ⟨i,hiI,hiJ⟩:∃ i ∈ I.val,i ∉ J.val :=
    (powersetCard.exists_mem_notMem_iff_ne ..).mp h.symm
  have hh :
      (∑ j,if j ∈ J.val then s j - d else 0) <
        ∑ j,if j ∈ I.val then s j - d else 0:= by
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨i,mem_univ _,?_⟩
    · split_ifs with hm hm' hm'
      · exact le_rfl
      · exact sub_nonpos.mpr (lo _ hm')
      · exact sub_nonneg.mpr (hi _ hm').le
      · exact le_rfl
    · rw [if_neg hiJ,if_pos hiI]
      exact sub_pos.mpr (hi _ hiI)
  simpa [sum_ite_mem,sum_sub_distrib] using hh
public structure Rate (t f:ℕ→ ℝ) (a:ℝ):Prop where
  times:Tendsto t atTop atTop
  tendsto:Tendsto (fun s ↦ f s / t s) atTop (𝓝 a)
variable {t:ℕ→ ℝ}
namespace Rate
variable {f g:ℕ→ ℝ} {a b:ℝ}
lemma pos (h:Rate t f a):∀ᶠ s in atTop,0 < t s :=
  h.times.eventually (eventually_gt_atTop _)
lemma lower (h:Rate t f a) (hb:b < a):∀ᶠ s in atTop,b * t s < f s:= by
  filter_upwards [h.pos,(tendsto_order.mp h.tendsto).1 _ hb] with s hs
  exact (lt_div_iff₀ hs).mp
lemma upper (h:Rate t f a) (hb:a < b):∀ᶠ s in atTop,f s < b * t s:= by
  filter_upwards [h.pos,(tendsto_order.mp h.tendsto).2 _ hb] with s hs
  exact (div_lt_iff₀ hs).mp
lemma mono (h:Rate t f a) (h':Rate t g b) (hle:∀ᶠ s in atTop,f s ≤ g s) :
    a ≤ b:= by
  apply le_of_tendsto_of_tendsto h.tendsto h'.tendsto
  filter_upwards [h.pos,hle] with s hs hfg
  exact div_le_div_of_nonneg_right hfg hs.le
lemma const (ht:Tendsto t atTop atTop) (C:ℝ):Rate t (fun _ ↦ C) 0 :=
  ⟨ht,tendsto_const_nhds.div_atTop ht⟩
lemma slope (ht:Tendsto t atTop atTop) (a:ℝ):Rate t (fun s ↦ a * t s) a:= by
  refine ⟨ht,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with s hs
  exact (mul_div_cancel_right₀ a hs.ne').symm
lemma add (h:Rate t f a) (h':Rate t g b):Rate t (fun s ↦ f s + g s) (a + b) :=
  ⟨h.times,by simp_rw [add_div]; exact h.tendsto.add h'.tendsto⟩
lemma add_const (h:Rate t f a) (C:ℝ):Rate t (fun s ↦ f s + C) a:= by
  simpa only [add_zero] using h.add (const h.times C)
lemma sub_const (h:Rate t f a) (C:ℝ):Rate t (fun s ↦ f s - C) a:= by
  simp_rw [sub_eq_add_neg]
  exact h.add_const _
lemma sum {J:Type} (ht:Tendsto t atTop atTop)
    {s:Finset J} {f:J→ ℕ→ ℝ} {a:J→ ℝ} (h:∀ j ∈ s,Rate t (f j) (a j)) :
    Rate t (fun r ↦ ∑ j ∈ s,f j r) (∑ j ∈ s,a j):= by
  refine ⟨ht,?_⟩
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum s (fun j hj ↦ (h j hj).tendsto)
lemma bounded_error (h:Rate t f a) (C:ℝ)
    (hg:∀ᶠ s in atTop,f s - C ≤ g s ∧ g s ≤ f s + C) :
    Rate t g a:= by
  refine ⟨h.times,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.sub_const C).tendsto (h.add_const C).tendsto ?_ ?_⟩
  · filter_upwards [h.pos,hg] with s hs h
    exact div_le_div_of_nonneg_right h.1 hs.le
  · filter_upwards [h.pos,hg] with s hs h
    exact div_le_div_of_nonneg_right h.2 hs.le
lemma subseq (h:Rate t f a) {φ:ℕ→ ℕ} (hφ:StrictMono φ) :
    Rate (t ∘ φ) (f ∘ φ) a :=
  ⟨h.times.comp hφ.tendsto_atTop,h.tendsto.comp hφ.tendsto_atTop⟩
end Rate
variable (i B t)
public structure Run (α:ℕ→ ℝ) where
  profile:(sys i B).Profile t α
  e:n ≃ Fin (Fintype.card n)
  b:ℕ→ Basis n K (n→ K)
  minimizes (s):(sys i B).Minimizes (t s) e (b s)
public def Keys (F:CmpFamily K):Prop :=
  ∀ (n:Type) [Fintype n] [DecidableEq n] (c:Comparison K n),F.mem c→ Key i c
variable {i B t} {α:ℕ→ ℝ} {F:CmpFamily K}
namespace Run
lemma nonempty [GeometryResults] (h:(sys i B).Profile t α) :
    Nonempty (Run i B t α):= by
  choose b hb using fun s ↦ GeometryResults.minimizing (sys i B) (t s) (Fintype.equivFin n)
  exact ⟨⟨h,_,b,hb⟩⟩
variable (r:Run i B t α)
public def slope (j:n):= α (r.e j).val
lemma rate (j:n) :
    Rate t (fun s ↦ (sys i B).minimum (t s) (r.e j).val) (r.slope j) :=
  ⟨r.profile.times,r.profile.tendsto _ (r.e j).isLt⟩
lemma rate_basis (j:n) :
    Rate t (fun s ↦ (sys i B).ht (t s) (r.b s j)) (r.slope j):= by
  simp_rw [show ∀ s j,_ = _ from r.minimizes]
  exact rate r j
public def pw (I:powersetCard n k):= ∑ j ∈ I.val,r.slope j
public def pl (I:powersetCard n k) (s:ℕ):= compoundBasis k (r.b s) I
lemma pl_ne (I:powersetCard n k) (s:ℕ):r.pl I s ≠ 0 :=
  (compoundBasis k _).ne_zero I
lemma sum_pw :
    (sys i (wedge B k)).cost ⊤ = ∑ I:powersetCard n k,r.pw I:= by
  simp only [pw]
  rw [sys_wedge,BasisSystem.cost_compound,sum_sum_powersetCard]
  have he:= r.profile.sum
  rw [ordinate_card _ r.e] at he
  unfold slope
  rw [he]
private lemma rate_pw (I:powersetCard n k) :
    Rate t (fun s ↦ ∑ j ∈ I.val,(sys i B).minimum (t s) (r.e j).val) (r.pw I) :=
  Rate.sum r.profile.times (fun j _ ↦ r.rate j)
variable [GeometryResults]
lemma rate_pl (I:powersetCard n k) :
    Rate t (fun s ↦ (sys i (wedge B k)).ht (t s) (r.pl I s)) (r.pw I):= by
  obtain ⟨C,hC⟩:= GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  refine (r.rate_pw I).bounded_error C ?_
  filter_upwards [(r.rate_pw I).pos] with s hs
  have h:= hC (t s) hs.le _ _ (r.minimizes s)
  exact ⟨h.lower I _ (by simp [pl]),h.upper I⟩
private lemma lo (δ:ℝ) (hδ:0 < δ) :
    ∀ᶠ s in atTop,∀ x I,(compoundBasis k (r.b s)).repr x I ≠ 0 →
      (r.pw I - δ) * t s ≤ (sys i (wedge B k)).ht (t s) x:= by
  obtain ⟨C,hC⟩:= GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  filter_upwards [r.profile.times.eventually (eventually_ge_atTop 0),
    eventually_all.mpr (fun I:powersetCard n k ↦
      ((r.rate_pw I).sub_const C).lower (sub_lt_self _ hδ))] with s hs hall x I hx
  exact (hall I).le.trans ((hC (t s) hs _ _ (r.minimizes s)).lower I x hx)
public def Cut (I:powersetCard n k):Prop :=
  ∃ d,(∀ j ∈ I.val,r.slope j ≤ d) ∧ (∀ j ∉ I.val,d < r.slope j)
lemma noBand (key:Keys i F) (hc:F.mem c)
    {I:powersetCard n k} (cut:r.Cut I)
    {v:S} (hv:Allowed c v)
    {a:ℝ} (ha:0 < a) (A:ℝ) :
    ∀ᶠ s in atTop,NoBand (a * t s) (A * t s)
      (fun J ↦ ‖obs i (wedge B k) v J (r.pl I s)‖):= by
  let l:= Fintype.card n - k
  have h:k + l = Fintype.card n :=
    Nat.add_sub_of_le (I.property ▸ Finset.card_le_univ I.val)
  obtain ⟨K₀,rfl⟩:= (powersetCard.compl h).surjective I
  obtain ⟨d,hlo,hhi⟩:= cut
  have top:∀ J ≠ K₀,r.pw J < r.pw K₀:= by
    refine separation_sum (d:= d) (fun j hj ↦ hlo j (powersetCard.mem_compl.mpr hj)) ?_
    exact fun j hj ↦ hhi j (fun h' ↦ powersetCard.mem_compl.mp h' hj)
  filter_upwards [obstruction_graded (key _ _ (F.compound l hc)) (hv.compound l)
    r.profile.times r.lo r.sum_pw top ha A] with s hs
  exact hs.jacobi h
end Run
lemma rate_minimum [GeometryResults] (h:(sys i B).Profile t α) (hk:k ≤ Fintype.card n) :
    Rate t (fun s ↦ (sys i (wedge B k)).minimum (t s) 0) (ordinate α k):= by
  have hh:Rate t (fun s ↦ ordinate ((sys i B).minimum (t s)) k) (ordinate α k) :=
    Rate.sum h.times (fun j hj ↦
      ⟨h.times,h.tendsto j ((Finset.mem_range.mp hj).trans_le hk)⟩)
  obtain ⟨C,hC⟩:= GeometryResults.wedge_min (B.system i) k hk
  rw [sys_wedge]
  apply hh.bounded_error C
  filter_upwards [hh.pos] with s hs
  have hbound:= abs_le.mp (hC (t s) hs.le)
  rw [sub_le_iff_le_add',neg_le_sub_iff_le_add,← sub_le_iff_le_add] at hbound
  exact hbound
lemma convergence_of_cut [GeometryResults]
    (h:∀ t α (r:Run i B t α) k (I:powersetCard n k),
      r.Cut I→ ∀ u β,Rate u (fun s ↦ (sys i (wedge B k)).minimum (u s) 0) β →
        β ≤ r.pw I) :
    (sys i B).Converges:= by
  by_contra hn
  obtain ⟨t,u,α,β,k,ht,hu,-,hk,hgap,hlt⟩:= GeometryResults.divergence _ hn
  obtain ⟨r⟩:= Run.nonempty ht
  let I:powersetCard n k:= ⟨initialFinset r.e k,card_initialFinset r.e hk.le⟩
  have cut:r.Cut I:= by
    refine ⟨α (k - 1),?_,?_⟩
    · intro j hj
      have hltj:= mem_initialFinset.mp hj
      exact ht.mono (r.e j).isLt ((Nat.sub_le k 1).trans_lt hk) (by omega)
    · intro j hj
      have hj':= not_lt.mp (mt mem_initialFinset.mpr hj)
      exact hgap.trans_le (ht.mono hk (r.e j).isLt hj')
  exact hlt.not_ge ((h t α r k I cut u _ (rate_minimum hu hk.le)).trans_eq
    (sum_initialFinset r.e α hk.le))
end OAT.CurvePeriods.Reduction
end
end
end

-- CurvePeriods.Reduction.Intensity
section
section
noncomputable section
namespace OAT.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Marks K}
  {n:Type} [Fintype n] [DecidableEq n] {c:Comparison K n}
  (i:RootI K)
section
variable {L:Type} [NormedField L] {k:ℕ}
omit [Fintype n] [DecidableEq n]
private lemma minor_le (X:Matrix n n L) (I:powersetCard n k) (y:n) {C:ℝ}
    (hC:0 ≤ C)
    (hm:∀ J:powersetCard n k,y ∈ J→ ‖X.compound k J I‖ ≤ C)
    (r:Fin k→ n) (hy:y ∈ Set.range r) :
    ‖(X.submatrix r (enumSub I)).det‖ ≤ C:= by
  by_cases hr:Function.Injective r
  · let J:= powersetCard.ofFinEmb _ _ ⟨r,hr⟩
    have hJ:(J:Set n) = Set.range r:= powersetCard.coe_ofFinEmb _ _ _
    have hrange (a):∃ b,enumSub J b = r a:= by
      change r a ∈ Set.range (enumSub J)
      rw [range_enumSub,hJ]
      exact Set.mem_range_self _
    choose f hf using hrange
    let e:= Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ hr ((hf a).symm.trans ((congrArg _ h).trans (hf b))),rfl⟩)
    have hx:X.submatrix r (enumSub I) =
        (X.submatrix (enumSub J) (enumSub I)).submatrix e id:= by
      ext a b
      rw [Matrix.submatrix_apply,← hf]
      rfl
    rw [hx,Matrix.det_permute,norm_mul,norm_sign,one_mul]
    exact hm J (by rw [← hJ] at hy; exact hy)
  · obtain ⟨a,b,he,hne⟩:= Function.not_injective_iff.mp hr
    rw [det_zero_of_row_eq hne,norm_zero]
    · exact hC
    · funext j
      simp only [Matrix.submatrix_apply,he]
private lemma exchange (X:Matrix n n L) (I:powersetCard n k)
    (u:Fin k→ L) (z:n→ L)
    (hz:∀ y,z y = (fun a ↦ X y (enumSub I a)) ⬝ᵥ u)
    {M:ℝ} (hzM:∀ j,‖z j‖ ≤ M)
    (y:n) {C:ℝ} (hC:0 ≤ C)
    (hm:∀ J:powersetCard n k,y ∈ J→ ‖X.compound k J I‖ ≤ C)
    (J:powersetCard n k) :
    ‖X.compound k J I‖ * ‖z y‖ ≤ k * (C * M):= by
  let A:= X.submatrix (enumSub J) (enumSub I)
  let f a:= X y (enumSub I a)
  have h:A.det * z y = (Aᵀ.cramer f) ⬝ᵥ (A *ᵥ u):= by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_cramer,det_transpose,
        smul_dotProduct,hz]
    rfl
  change ‖A.det‖ * _ ≤ _
  rw [← norm_mul,h,dotProduct,← nsmul_eq_mul,← Fin.sum_const]
  refine norm_sum_le_of_le _ (fun a _ ↦ ?_)
  rw [norm_mul,cramer_transpose_apply]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hC
  · let r:= Function.update (enumSub J:Fin k→ n) a y
    have he:A.updateRow a f = X.submatrix r (enumSub I):= by
      ext b d
      simp only [updateRow_apply,submatrix_apply,r,Function.update_apply]
      split <;> rfl
    rw [he]
    exact minor_le X I y hC hm r ⟨a,Function.update_self ..⟩
  · have hh:z (enumSub J a) = (A *ᵥ u) a:= hz _
    rw [← hh]
    exact hzM _
end
variable (B:Betti S c)
public abbrev peak (v:S) (x:n→ K):= (loc i B v).mag 0 x
lemma peak_pos (v:S) {x:n→ K} (hx:x ≠ 0):0 < peak i B v x :=
  loc_pos i B v _ hx
lemma peak_attained (v:S) {x:n→ K} (hx:x ≠ 0) :
    ∃ j,‖obs i B v j x‖ = peak i B v x:= by
  have:Nonempty n:= by
    by_contra! h
    exact hx (Subsingleton.elim _ _)
  obtain ⟨j,hj⟩:= Finite.exists_max (fun j ↦ ‖obs i B v j x‖)
  exact ⟨j,le_antisymm (obs_le_zeroTime ..) (loc_le_zeroTime (norm_nonneg _) hj)⟩
variable {i B}
lemma NoBand.le_peak {a A:ℝ} {v:S} {x:n→ K} (hx:x ≠ 0)
    (h:NoBand a A (fun j ↦ ‖obs i B v j x‖)) (y:n)
    (hy:exp (-A) * peak i B v x ≤ ‖obs i B v y x‖) :
    exp (-a) * peak i B v x ≤ ‖obs i B v y x‖:= by
  obtain ⟨j,hj⟩:= peak_attained i B v hx
  have hh:= h y j (fun l ↦ (obs_le_zeroTime ..).trans_eq hj.symm)
    ((peak_pos i B v hx).trans_eq hj.symm)
  simp only [hj] at hh
  exact hh hy
private lemma exchange_le {k:ℕ} (v:S) {x:n→ K} {b:Basis n K (n→ K)}
    {I:powersetCard n k} (hx:∀ j,b.repr x j ≠ 0→ j ∈ I.val)
    (y:n) {C:ℝ} (hC:0 ≤ C)
    (hm:∀ J:powersetCard n k,y ∈ J →
      ‖obs i (wedge B k) v J (compoundBasis k b I)‖ ≤
        C * peak i (wedge B k) v (compoundBasis k b I)) :
    ‖obs i B v y x‖ ≤ (k * C) * peak i B v x:= by
  have he:x = ∑ a,b.repr x (enumSub I a) • b (enumSub I a):= by
    rw [sum_enumSub I (fun j ↦ b.repr x j • b j)]
    refine (b.sum_repr x).symm.trans (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    rw [not_not.mp (mt (hx j) hj),zero_smul]
  let X:= B.eval i v (basisMat b)
  let u a:= algebraMap K v.val.Completion (b.repr x (enumSub I a))
  have hx' j:obs i B v j x = (fun a ↦ X j (enumSub I a)) ⬝ᵥ u:= by
    conv_lhs => rw [he]
    rw [map_sum,dotProduct]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [map_smul,Algebra.smul_def,mul_comm]
    exact congrArg (· * u a) (obs_col i B v (basisMat b) j _)
  have hp:= (compoundBasis k b).ne_zero I
  obtain ⟨J,hJ⟩:= peak_attained i (wedge B k) v hp
  have hp':= peak_pos i (wedge B k) v hp
  apply le_of_mul_le_mul_left _ hp'
  simp_rw [obs_wedge] at hm hJ
  have hh:= exchange X I u _ hx' (fun j ↦ obs_le_zeroTime i B v j x) y
    (mul_nonneg hC hp'.le) hm J
  unfold X at hh
  rw [hJ] at hh
  exact hh.trans_eq (by ring)
lemma ht_lower {x:n→ K} (hx:x ≠ 0) {t:ℝ} (f:S→ ℝ)
    (h:∀ v,exp (f v) * peak i B v x ≤ (loc i B v).mag t x) :
    (sys i B).ht 0 x + (∑ v,v.val.weight * f v) ≤ (sys i B).ht t x:= by
  rw [← le_sub_iff_add_le',TestSystem.ht_sub_ht]
  refine Finset.sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le)
  have hh:= Real.log_le_log (mul_pos (Real.exp_pos _) (peak_pos i B v hx)) (h v)
  rw [Real.log_mul (Real.exp_ne_zero _) (peak_pos i B v hx).ne',Real.log_exp] at hh
  exact le_sub_iff_add_le.mpr hh
lemma ht_zero_lower (i:RootI K) (B:Betti S c):∃ C,∀ x,-C ≤ (sys i B).ht 0 x:= by
  obtain ⟨C,-,hC⟩:= (sys i B).ht_compare 0
  exact ⟨C,fun x ↦ ((abs_le.mp (hC x)).1).trans (sub_le_self _ (projHt_nonneg x))⟩
private lemma thin {x:n→ K} (hx:x ≠ 0) {v:S} {t:ℝ} (ht:0 ≤ t)
    (hw:∀ u j,0 ≤ B.wt u j)
    (hn:NoBand (1/2 * t) (2 * t) (fun j ↦ ‖obs i B v j x‖))
    (hc:(sys i B).ht t x < (sys i B).ht 0 x + v.val.weight * (1/2 * t))
    (j:n) (hj:1 ≤ B.wt v j) :
    ‖obs i B v j x‖ ≤ exp (-(2 * t)) * peak i B v x:= by
  classical
  by_contra! h
  have hv:= hn.le_peak hx j h.le
  apply hc.not_ge
  let f (u:S):= if u = v then 1/2 * t else 0
  rw [show v.val.weight * (1/2 * t) = ∑ u,u.val.weight * f u by simp [f,mul_ite]]
  apply ht_lower hx
  intro u
  unfold f
  split
  · next he =>
      subst u
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans
        (obs_le i B v j x t))
      rw [← mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (peak_pos i B v hx).le
      rw [Real.exp_le_exp]
      linear_combination mul_le_mul_of_nonneg_right hj ht
  · obtain ⟨l,hl⟩:= peak_attained i B u hx
    rw [← hl]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_nonneg (hw _ _) ht))
      (norm_nonneg _)).trans (obs_le i B u l x t)
variable {t:ℕ→ ℝ} {F:CmpFamily K}
section
variable [Gauge.MinkowskiLaws.{0,0}]
private lemma Run.le_of_repr {α:ℕ→ ℝ} (r:Run i B t α)
    {x:n→ K} {s:ℕ} {j} (hne:(r.b s).repr x j ≠ 0) :
    (sys i B).minimum (t s) (r.e j).val ≤ (sys i B).ht (t s) x:= by
  rw [TestSystem.minimum_eq]
  refine ((sys i B).discrete _).minimum_le_of_repr ((r.b s).reindex r.e)
    (fun _ ↦ (Set.mem_univ _)) ?_ (Set.mem_univ _) ?_
  · intro q
    rw [Basis.reindex_apply,r.minimizes s,Equiv.apply_symm_apply,TestSystem.minimum_eq]
  · simpa using hne
variable [GeometryResults]
private lemma no_tilt_low (key:Keys i F) (hc:F.mem c)
    (hw:∀ u j,0 ≤ B.wt u j)
    {v:S} (hv:Allowed c v) {y} (hy:1 ≤ B.wt v y)
    (ht:Tendsto t atTop atTop)
    {x:ℕ→ n→ K} (hx:∀ s,x s ≠ 0)
    (low:∀ δ,0 < δ→ ∀ᶠ s in atTop,(sys i B).ht (t s) (x s) ≤ δ * t s)
    (row:∀ s,exp (-(t s)) * peak i B v (x s) ≤ ‖obs i B v y (x s)‖) :
    False:= by
  obtain ⟨φ,hφ,α,hα⟩:= GeometryResults.profile (sys i B) ht
  obtain ⟨r⟩:= Run.nonempty hα
  let s₀:= Finset.univ.filter (fun j ↦ r.slope j ≤ 0)
  let k:= s₀.card
  let I:powersetCard n k:= ⟨s₀,rfl⟩
  have mem j:j ∈ I.val ↔ r.slope j ≤ 0:= by simp [I,s₀]
  have cut:r.Cut I :=
    ⟨0,fun j ↦ (mem j).mp,fun j hj ↦ not_le.mp (mt (mem j).mpr hj)⟩
  have nonpos:r.pw I ≤ 0:= Finset.sum_nonpos (fun j hj ↦ (mem j).mp hj)
  have band:= r.noBand key hc cut hv (show (0:ℝ) < 1/2 by norm_num) 2
  have supp:∀ᶠ s in atTop,∀ j,(r.b s).repr (x (φ s)) j ≠ 0→ j ∈ I.val:= by
    refine eventually_all.mpr (fun j ↦ ?_)
    by_cases hj:j ∈ I.val
    · exact Eventually.of_forall (fun _ _ ↦ hj)
    obtain ⟨δ,hδ,hδ'⟩:= exists_between (not_le.mp (mt (mem j).mpr hj))
    filter_upwards [(r.rate j).lower hδ',hφ.tendsto_atTop.eventually (low δ hδ)] with
      s h1 h2 h3
    exact False.elim (h1.not_ge ((r.le_of_repr h3).trans h2))
  obtain ⟨C,hC⟩:= ht_zero_lower i (wedge B k)
  have hup:= ((r.rate_pl I).add_const C).upper (nonpos.trans_lt
    (mul_pos v.val.weight_pos (show (0:ℝ) < 1/2 by norm_num)))
  obtain ⟨s,hsupp,hn,hc',ht₀,ht'⟩:= (supp.and (band.and (hup.and
    ((hα.times.eventually (eventually_ge_atTop 0)).and
     ((Real.tendsto_exp_atTop.comp hα.times).eventually
       (eventually_gt_atTop (k:ℝ))))))).exists
  have hk:(k:ℝ) * exp (-(2 * (t ∘ φ) s)) < exp (-((t ∘ φ) s)):= by
    refine (mul_lt_mul_of_pos_right ht' (Real.exp_pos _)).trans_eq ?_
    rw [Function.comp_apply,← Real.exp_add]
    congr 1
    ring
  exact (mul_lt_mul_of_pos_right hk (peak_pos i B v (hx (φ s)))).not_ge
    ((row (φ s)).trans (exchange_le v hsupp y (Real.exp_pos _).le (by
      intro J hJ
      refine thin (r.pl_ne I s) ht₀ ?_ hn ?_ J ?_
      · intro u M
        rw [wt_wedge]
        exact Finset.sum_nonneg (fun j _ ↦ hw u j)
      · rw [mul_assoc] at hc'
        linear_combination hc' + (hC (r.pl I s))
      · rw [wt_wedge]
        exact hy.trans (Finset.single_le_sum (fun j _ ↦ hw v j) hJ))))
end
section
open scoped Classical
variable {v:S}
private lemma sole_exists (i:RootI K) (B:Betti S c)
    (hv:Allowed c v) (y:n) :
    ∃ D:Betti S c,(∀ u j,D.wt u j = if u = v ∧ j = y then 1 else 0) ∧
      (∀ u j,obs i D u j = obs i B u j):= by
  refine ⟨{
    r:= B.r
    unit:= B.unit
    wt u j:= if u = v ∧ j = y then 1 else 0
    compat:= ?_ },fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  intro p w
  rcases hv with h | h
  · have hne:S.fin p ≠ v:= by rintro rfl; simp at h
    intro j k hjk
    simp [hne] at hjk
  · subst c
    rw [Comparison.mat_one,transpose_one,mul_one,mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (B.unit_r_map _ _))]
    exact RespectsWeight.one
private lemma sole_ht {y:n}
    (h:∀ u j,B.wt u j = if u = v ∧ j = y then 1 else 0)
    {x:n→ K} (hx:x ≠ 0) {t:ℝ}
    (hy:‖obs i B v y x‖ = exp (-t) * peak i B v x) :
    (sys i B).ht t x ≤ (sys i B).ht 0 x:= by
  have hloc u:(loc i B u).mag t x ≤ exp 0 * peak i B u x:= by
    rw [Real.exp_zero,one_mul]
    refine loc_le (peak_pos i B u hx).le (fun j ↦ ?_)
    rw [h]
    split
    · next hh =>
        obtain ⟨rfl,rfl⟩:= hh
        rw [hy,one_mul,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    · rw [zero_mul,Real.exp_zero,one_mul]
      exact obs_le_zeroTime ..
  simpa only [mul_zero,Finset.sum_const_zero,add_zero] using TestSystem.ht_le_of_marked
    (A:= sys i B) (B:= sys i B) (t:= t) (u:= 0) (C:= fun _ ↦ 0) hx hloc
private lemma peak_eq {D:Betti S c} (h:∀ u j,obs i D u j = obs i B u j)
    (u:S) (x:n→ K):peak i D u x = peak i B u x:= by
  refine le_antisymm (loc_le_zeroTime (Tests.mag_nonneg ..) (fun j ↦ ?_))
    (loc_le_zeroTime (Tests.mag_nonneg ..) (fun j ↦ ?_))
  · rw [h]
    exact obs_le_zeroTime ..
  · rw [← h]
    exact obs_le_zeroTime ..
variable [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]
lemma intensity (B:Betti S c) (key:Keys i F) (hc:F.mem c)
    (hv:Allowed c v) (y:n) :
    ∃ C:ℝ,0 < C ∧ ∀ x,obs i B v y x ≠ 0 →
      exp (-(C * (projHt x + 1))) * peak i B v x ≤ ‖obs i B v y x‖:= by
  obtain ⟨D,hw,ho⟩:= sole_exists i B hv y
  simp_rw [← peak_eq ho,← ho]
  by_contra! h
  choose x hn hl using fun s:ℕ ↦ h (s + 1) (by positivity)
  have hx s:x s ≠ 0:= by
    intro he
    exact hn s (by rw [he,_root_.map_zero])
  let t s:= -log (‖obs i D v y (x s)‖ / peak i D v (x s))
  have row s:‖obs i D v y (x s)‖ = exp (-(t s)) * peak i D v (x s):= by
    have hp:= peak_pos i D v (hx s)
    unfold t
    rw [neg_neg,Real.exp_log (div_pos (norm_pos_iff.mpr (hn s)) hp),
      div_mul_cancel₀ _ hp.ne']
  have lb s:((s:ℕ) + 1:ℝ) * (projHt (x s) + 1) < t s:= by
    have hh:= hl s
    rw [row s,mul_lt_mul_iff_of_pos_right (peak_pos i D v (hx s)),
      Real.exp_lt_exp,neg_lt_neg_iff] at hh
    exact hh
  refine no_tilt_low (B:= D) key hc ?_ hv (y:= y) ?_ (t:= t) ?_ hx ?_ (fun s ↦ (row s).ge)
  · intro u j
    rw [hw]
    split <;> positivity
  · simp [hw]
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro s
    exact (le_add_of_nonneg_right zero_le_one).trans ((le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (projHt_nonneg (x s)))).trans (lb s).le)
  · obtain ⟨C,-,hC⟩:= (sys i D).ht_compare 0
    intro δ hδ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 C / δ))] with s hs
    have hd:max 1 C ≤ δ * (s + 1:ℝ) :=
      (div_le_iff₀' hδ).mp (hs.trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨hd₁,hdC⟩:= max_le_iff.mp hd
    refine (sole_ht hw (hx s) (row s)).trans ?_
    linear_combination (abs_le.mp (hC (x s))).2 + hdC +
      mul_le_mul_of_nonneg_right hd₁ (projHt_nonneg (x s)) +
      mul_le_mul_of_nonneg_left (lb s).le hδ.le
end
public def Bright (i:RootI K) (B:Betti S c) (x:n→ K) (v:S) (h:ℝ):Prop :=
  ∀ j,obs i B v j x ≠ 0→ exp (-h) * peak i B v x ≤ ‖obs i B v j x‖
section
variable [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]
lemma Run.bright {α:ℕ→ ℝ} (r:Run i B t α)
    (key:Keys i F) (hc:F.mem c)
    {k:ℕ} {I:powersetCard n k} (cut:r.Cut I)
    {a:ℝ} (ha:0 < a) :
    ∀ᶠ s in atTop,∀ v:S,Allowed c v →
      Bright i (wedge B k) (r.pl I s) v (a * t s):= by
  simp only [Bright,eventually_all]
  intro v hv y
  obtain ⟨C,hC,hI⟩:= intensity (wedge B k) key (F.compound _ hc) (hv.compound k) y
  obtain ⟨D,-,hD⟩:= (sys i (wedge B k)).ht_compare_linear
  obtain ⟨p,hp⟩:= exists_gt (r.pw I)
  filter_upwards [r.noBand key hc cut hv ha (C * (p + D + 1)),
    (r.rate_pl I).upper hp,r.profile.times.eventually (eventually_ge_atTop 1)] with
    s hn ht ht₁
  intro hy
  refine hn.le_peak (r.pl_ne I s) y (le_trans ?_ (hI _ hy))
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (peak_pos i _ _ (r.pl_ne I s)).le
  rw [neg_le_neg_iff,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linear_combination (abs_le.mp (hD _ ht₁ (r.pl I s))).1 + ht.le + ht₁
public def Controls (i:RootI K) (B:Betti S c) (P:S→ Prop):Prop :=
  ∀ u β,Rate u (fun s ↦ (sys i B).minimum (u s) 0) β →
    ∀ t γ (x:ℕ→ n→ K),Rate t (fun s ↦ (sys i B).ht (t s) (x s)) γ→ (∀ s,x s ≠ 0) →
      (∀ a,0 < a→ ∀ᶠ s in atTop,∀ v,P v→ Bright i B (x s) v (a * t s))→ β ≤ γ
lemma convergence_of_controls
    (B:Betti S c) (key:Keys i F) (hc:F.mem c)
    (P:S→ Prop) (hp:∀ v,P v→ Allowed c v)
    (h:∀ k,Controls i (wedge B k) P) :
    (sys i B).Converges:= by
  apply convergence_of_cut
  intro t α r k I cut u β hβ
  exact h k u β hβ t _ _ (r.rate_pl I) (r.pl_ne I) fun _ ha ↦
    (r.bright key hc cut ha).mono (fun _ hb v hv ↦ hb v (hp _ hv))
end
lemma remove_loss {a b:ℝ} (S:Marks K) (h:∀ δ,0 < δ→ a ≤ b + S.mass * δ) :
    a ≤ b:= by
  by_contra! hn
  obtain ⟨δ,hδ,hδ'⟩:= exists_between (div_pos (sub_pos.mpr hn) (mass_pos S))
  rw [lt_div_iff₀' (mass_pos S),lt_sub_iff_add_lt'] at hδ'
  exact hδ'.not_ge (h δ hδ)
private lemma max_active (i:RootI K) (B:Betti S c) (v:S) {x:n→ K} (hx:x ≠ 0) :
    ∃ j,obs i B v j x ≠ 0 ∧ ∀ l,obs i B v l x ≠ 0→ B.wt v l ≤ B.wt v j:= by
  obtain ⟨j,hj⟩:= peak_attained i B v hx
  exact Set.exists_max_image {l | obs i B v l x ≠ 0} (B.wt v) (Set.toFinite _)
    ⟨j,norm_pos_iff.mp (hj.symm ▸ peak_pos i B v hx)⟩
section
variable [GeometryResults]
private lemma bright_estimate {u:ℕ→ ℝ} {β:ℝ}
    (hβ:Rate u (fun s ↦ (sys i B).minimum (u s) 0) β)
    {x:n→ K} (hx:x ≠ 0) {t a:ℝ} (ht:0 ≤ t)
    (hb:∀ v,Bright i B x v (a * t)) :
    (sys i B).ht 0 x + (β - S.mass * a) * t ≤ (sys i B).ht t x:= by
  choose y hy hmax using fun v ↦ max_active i B v hx
  let d:= ∑ v,v.val.weight * B.wt v (y v)
  have hβd:β ≤ d:= by
    apply hβ.mono ((Rate.slope hβ.times d).add_const ((sys i B).ht 0 x))
    filter_upwards [hβ.pos] with s hs
    refine (GeometryResults.shortest _ _ hx).trans ?_
    dsimp only [d]
    rw [add_comm,Finset.sum_mul]
    simp_rw [mul_assoc]
    refine TestSystem.ht_le_of_marked hx (fun v ↦ ?_)
    have hp:= peak_pos i B v hx
    refine loc_le (mul_pos (Real.exp_pos _) hp).le (fun j ↦ ?_)
    by_cases hj:obs i B v j x = 0
    · rw [hj,norm_zero,mul_zero]
      exact mul_nonneg (Real.exp_pos _).le hp.le
    · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hmax v _ hj) hs.le))
        (obs_le_zeroTime ..) (norm_nonneg _) (Real.exp_pos _).le
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub hβd le_rfl) ht)) ?_
  have he:(d - S.mass * a) * t = ∑ v,v.val.weight * (B.wt v (y v) * t + -(a * t)):= by
    simp_rw [mul_add,mul_neg,← mul_assoc]
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,
      ← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,sub_mul]
    rfl
  rw [he]
  refine ht_lower hx _ (fun v ↦ ?_)
  rw [Real.exp_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb v _ (hy v)) (Real.exp_pos _).le).trans
    (obs_le i B v (y v) x t)
lemma controls_all (i:RootI K) (B:Betti S c):Controls i B (fun _ ↦ True):= by
  intro u β hβ t γ x hγ hx hb
  refine remove_loss S (fun a ha ↦ ?_)
  rw [← sub_le_iff_le_add]
  obtain ⟨C,hC⟩:= ht_zero_lower i B
  apply ((Rate.slope hγ.times _).add_const (-C)).mono hγ
  filter_upwards [hγ.pos,hb a ha] with s hs hs'
  rw [add_comm]
  exact (add_le_add (hC (x s)) le_rfl).trans
    (bright_estimate hβ (hx s) hs.le (fun v ↦ hs' v True.intro))
end
lemma converge_trivial [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]
    (key:∀ (n:Type) [Fintype n] [DecidableEq n],Key i (1:Comparison K n)) :
    BettiConverge i S (1:Comparison K n):= by
  intro B
  have key':Keys i (CmpFamily.trivial K):= by
    intro d _ _ cmp hc
    rw [(CmpFamily.trivial_mem cmp).mp hc]
    exact key d
  exact convergence_of_controls B key' rfl (fun _ ↦ True)
    (fun _ _ ↦ Or.inr rfl) (fun _ ↦ controls_all i _)
private lemma expand_rows {F L V:Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T:Tests F L V) (hT:T.Spans) :
    ∃ T':Tests F L V,T'.Spans ∧ T'.DefinedOver ⊥ ∧ T'.Pulls T LinearMap.id ∧
      ∀ j,∃ k,T'.wt j = T.wt k ∧ ∀ x,T.row k x = 0→ T'.row j x = 0:= by
  let b (k):= Module.finBasis F (LinearMap.range (T.row k))
  let T':Tests F L V:= {
    ι:= (k:T.ι) × Fin (finrank F (LinearMap.range (T.row k)))
    row j:= Algebra.linearMap F L ∘ₗ (b j.1).coord j.2 ∘ₗ (T.row j.1).rangeRestrict
    wt j:= T.wt j.1 }
  have pull:T'.Pulls T LinearMap.id:= by
    intro k
    have he:T.row k = ∑ r,(b k r).val • T'.row ⟨k,r⟩:= by
      ext x
      have hx:= congrArg Subtype.val ((b k).sum_repr ((T.row k).rangeRestrict x)).symm
      rw [Submodule.coe_sum] at hx
      rw [LinearMap.sum_apply]
      refine hx.trans (Finset.sum_congr rfl (fun r _ ↦ ?_))
      rw [Submodule.coe_smul_of_tower,Algebra.smul_def,LinearMap.smul_apply,smul_eq_mul,
        mul_comm]
      rfl
    rw [LinearMap.comp_id,he]
    exact Submodule.sum_mem _ (fun r _ ↦
      Submodule.smul_mem _ _ (T'.row_mem_flag ⟨k,r⟩))
  refine ⟨T',?_,?_,pull,?_⟩
  · refine top_unique (hT.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨k,rfl⟩
    have hflag:T'.flag (T.wt k) ≤ Submodule.span L (Set.range T'.row) :=
      Tests.flag_le_iff.mpr (fun j _ ↦ Submodule.subset_span (Set.mem_range_self j))
    exact hflag (pull k)
  · rintro ⟨k,r⟩ x
    exact IntermediateField.mem_bot.mpr ⟨(b k).coord r ((T.row k).rangeRestrict x),rfl⟩
  · rintro ⟨k,r⟩
    refine ⟨k,rfl,fun x hx ↦ ?_⟩
    have h:(T.row k).rangeRestrict x = 0:= Subtype.ext hx
    change algebraMap F L ((b k).coord r ((T.row k).rangeRestrict x)) = 0
    rw [h,map_zero,map_zero]
private lemma proxy_row (i:RootI K) (B:Betti S c) (v:S) :
    ∃ (T':Tests K v.val.Completion (n→ K)) (C:ℝ),T'.Spans ∧ T'.DefinedOver ⊥ ∧
      T'.Pulls (loc i B v) LinearMap.id ∧
      ∀ (x) (r:ℝ),0 ≤ r→ (v.val.IsInf→ Bright i B x v r) →
        ∀ time,T'.mag time x ≤ exp (C + r) * (loc i B v).mag time x:= by
  by_cases hv:v.val.IsInf
  · obtain ⟨T',hs,hd,hp,hw⟩:= expand_rows (loc i B v) ((sys i B).spans v)
    choose c' hc using fun j ↦ ((sys i B).spans v).bound 0 (T'.row j)
    obtain ⟨C,hC⟩:= Finite.exists_le c'
    refine ⟨T',C,hs,hd,hp,fun x r _ hb t ↦ ?_⟩
    have hn:0 ≤ exp (C + r) * (loc i B v).mag t x :=
      mul_nonneg (Real.exp_pos _).le (Tests.mag_nonneg ..)
    refine Tests.mag_le hn (fun j ↦ ?_)
    obtain ⟨k,he,hk⟩:= hw j
    by_cases hz:obs i B v k x = 0
    · rw [hk x hz,norm_zero,mul_zero]
      exact hn
    have hpx:peak i B v x ≤ exp r * ‖obs i B v k x‖:= by
      have h:= hb hv k hz
      rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h
    have hrow:‖T'.row j x‖ ≤ exp (C + r) * ‖obs i B v k x‖:= by
      rw [Real.exp_add,mul_assoc]
      exact (hc j x).trans (mul_le_mul (Real.exp_le_exp.mpr (hC j)) hpx
        (Tests.mag_nonneg ..) (Real.exp_pos _).le)
    rw [he]
    refine (mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (obs_le i B v k x t) (Real.exp_pos _).le
  · refine ⟨loc i B v,0,(sys i B).spans v,?_,Tests.Pulls.refl _,fun x r hr _ t ↦
      le_mul_of_one_le_left (Tests.mag_nonneg ..)
        (Real.one_le_exp (add_nonneg le_rfl hr))⟩
    induction v using S.elim with
    | arch _ => simp at hv
    | nonarch p =>
      refine (Tests.ofMatrix_definedOver (B.test i (S.fin p)) _).mpr (fun j k ↦ ?_)
      rw [← B.map_finiteTest_test]
      exact IntermediateField.mem_bot.mpr ⟨_,rfl⟩
lemma controls_arch [GeometryResults] (i:RootI K) (B:Betti S c)
    (proxy:AllConverge (⊥:LocalCoeff S)) :
    Controls i B (fun v ↦ v.val.IsInf):= by
  intro u β hβ t γ x hγ hx hb
  have:Nonempty n:= by
    by_contra! hn
    exact hx 0 (Subsingleton.elim _ _)
  have hn:0 < Fintype.card n:= Fintype.card_pos
  choose T C hs hd hp hw using proxy_row i B
  let A:TestSystem S n:= ⟨T,hs⟩
  obtain ⟨α,hα⟩:= proxy n A hd
  have ha {z:ℕ→ ℝ} (hz:Tendsto z atTop atTop) :
      Rate z (fun s ↦ A.minimum (z s) 0) (α 0) :=
    ⟨hz,(hα 0 hn).comp hz⟩
  have hβα:β ≤ α 0:= by
    obtain ⟨D,hD⟩:= (show A.Pulls (sys i B) LinearMap.id from hp).ht_le
    refine hβ.mono ((ha hβ.times).add_const D) ?_
    filter_upwards [hβ.pos] with s hu
    let e:= Fintype.equivFin n
    obtain ⟨b,hb⟩:= GeometryResults.minimizing A (u s) e
    have h0:= hb (e.symm ⟨0,hn⟩)
    rw [Equiv.apply_symm_apply] at h0
    change _ = A.minimum (u s) 0 at h0
    rw [← h0]
    exact (GeometryResults.shortest _ _ (b.ne_zero _)).trans
      (hD _ hu.le _ (b.ne_zero _))
  refine hβα.trans (remove_loss S (fun δ hδ ↦ ?_))
  let D:= ∑ v,v.val.weight * C v
  refine (ha hγ.times).mono ((hγ.add_const D).add (Rate.slope hγ.times _)) ?_
  filter_upwards [hγ.pos,hb δ hδ] with s ht hb
  refine (GeometryResults.shortest _ _ (hx s)).trans ?_
  have h:= TestSystem.ht_le_of_marked (A:= A) (B:= sys i B) (t:= t s) (u:= t s)
    (C:= fun v ↦ C v + δ * t s) (hx s)
    (fun v ↦ hw v _ _ (mul_pos hδ ht).le (hb v) _)
  simp_rw [mul_add] at h
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Marks.mass,
    ← mul_assoc,← add_assoc] at h
  exact h
theorem assemblyStep [GeometryResults] [Gauge.MinkowskiLaws.{0,0}]:Reduction where
  trivial _ _ key _ _ _:= converge_trivial key
  general i _ _ key proxy _ _ _ _ hc B :=
    convergence_of_controls B key hc (fun v ↦ v.val.IsInf)
      (fun _ hv ↦ Or.inl hv) (fun _ ↦ controls_arch i _ proxy)
end OAT.CurvePeriods.Reduction
end
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro hm
  have g := @OAT.CurvePeriods.GeometryResults.assemblyStep hm
  exact ⟨g,@OAT.CurvePeriods.Reduction.assemblyStep g hm⟩
