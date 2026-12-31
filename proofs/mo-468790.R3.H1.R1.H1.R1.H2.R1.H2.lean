import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Arith.Geometry.Lattice
section
section
noncomputable section
namespace OAT.Arith
open Module (Basis finrank)
open scoped Classical
open MeasureTheory
public abbrev latticeMin {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L:Submodule ℤ E):ℕ→ ℝ :=
  minimum ℝ (L:Set E) (‖·‖)
lemma finite_inter_discrete {E:Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L:Submodule ℤ E) [DiscreteTopology L]
    {s:Set E} (hs:Bornology.IsBounded s):(s ∩ L).Finite:= by
  have:DiscreteTopology L.toAddSubgroup:= inferInstanceAs (DiscreteTopology L)
  change (s ∩ L.toAddSubgroup).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    AddSubgroup.isClosed_of_discrete
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
lemma discreteCost_lattice:DiscreteCost ℝ (L:Set E) (‖·‖) where
  span:= IsZLattice.span_top
  finite t:= ((finite_inter_discrete L
    (Metric.isBounded_closedBall (x:= (0:E)) (r:= t))).subset
      (fun x h => ⟨by simpa using h.2,h.1⟩)).image _
lemma latticeMin_pos {i:ℕ} (hi:i < finrank ℝ E):0 < latticeMin L i:= by
  obtain ⟨x,_,hx,he⟩:= (discreteCost_lattice L).exists_eq hi
  exact (norm_pos_iff.mpr hx).trans_le he.le
end
public def gonError (n:ℕ):ℝ:= ((n:ℝ) + 2) ^ ((n + 2)^3)
theorem gonError_ge (n):1 ≤ gonError n:= one_le_pow₀ (by linarith)
open Fintype
universe u
public class GonLaws:Prop where
  count {ι:Type u} [Fintype ι]
    (L:Submodule ℤ (ι→ ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (r:ℝ) (hr:0 ≤ r) :
    let N:= (Metric.closedBall (0:ι→ ℝ) r ∩ L).ncard
    let P:= ∏ i ∈ Finset.range (card ι),max 1 (r / latticeMin L i)
    P ≤ gonError (card ι) * N ∧ (N:ℝ) ≤ gonError (card ι) * P
  covolume {ι:Type u} [Fintype ι]
    (L:Submodule ℤ (ι→ ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    let P:= ∏ i ∈ Finset.range (card ι),latticeMin L i
    let V:= ZLattice.covolume L volume
    P ≤ gonError (card ι) * V ∧ V ≤ gonError (card ι) * P
  basis {ι:Type u} [Fintype ι]
    (L:Submodule ℤ (ι→ ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (e:ι ≃ Fin (card ι)) :
    ∃ b:Basis ι ℤ L,∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x,latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖
  volume_le_count {ι:Type u} [Fintype ι]
    (L:Submodule ℤ (ι→ ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t:Set (ι→ ℝ)} (ht:Bornology.IsBounded t)
    (h:∀ x ∈ s,Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    volume.real s ≤ (t ∩ L).ncard * ZLattice.covolume L volume
  count_le_volume {ι:Type u} [Fintype ι]
    (L:Submodule ℤ (ι→ ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t:Set (ι→ ℝ)} (ht:Bornology.IsBounded t)
    (h:∀ x ∈ s,Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    (s ∩ L).ncard * ZLattice.covolume L volume ≤ volume.real t
end OAT.Arith
end
end
end

-- Arith.Geometry.Mahler
section
section
namespace OAT.Arith
open Matrix
universe u
public class MahlerCompact:Prop where
  compact (n:Type u) [DecidableEq n] [Fintype n] (d:ℝ) {δ:ℝ} (hδ:0 < δ) :
    ∃ S:Set (GL n ℝ),IsCompact S ∧ ∀ L:GL n ℝ,|L.val.det| ≤ d →
      (∀ x:n→ ℤ,x ≠ 0→ δ ≤ ‖L.val *ᵥ (Int.cast ∘ x)‖) →
      ∃ M:GL n ℤ,L * GeneralLinearGroup.map (Int.castRingHom ℝ) M ∈ S
end OAT.Arith
end
end

-- Arith.Geometry.Count
section
section
noncomputable section
namespace OAT.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open Function
universe u
namespace Parity
variable {V:Type u} [AddCommGroup V]
public def Bound (B:Set V) (r:ℝ):Prop :=
  ∀ (X:Type u) [Fintype X] (f:X→ V),Injective f →
    (∀ x y,f x - f y ∈ B)→ Fintype.card X ≤ r
theorem Bound.ncard_le {B:Set V} {r} (h:Bound B r) {s:Set V} (hs:s.Finite)
    (hB:∀ x ∈ s,∀ y ∈ s,x - y ∈ B):s.ncard ≤ r:= by
  let:= hs.fintype
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop
theorem Bound.mono {B:Set V} {r s:ℝ} (h:Bound B r) (hrs:r ≤ s):Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs
variable [Module.IsTorsionFree ℤ V]
theorem Bound.split {B B':Set V} (hB:B.Finite)
    (hstep:∀ x ∈ Submodule.span ℤ B,x + x ∈ B→ x ∈ B')
    {r:ℝ} (h:Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r):= by
  let M:= Submodule.span ℤ B
  have:Module.Finite ℤ M:= Module.Finite.span_of_finite ℤ hB
  have:Module.Free ℤ M:= by infer_instance
  let:= Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  have:∃ v,∀ x,f x - v ∈ B:= by
    cases isEmpty_or_nonempty X
    · exact ⟨0,isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty,fun x => hd x _⟩
  obtain ⟨v,hv⟩:= this
  let g (x):M:= ⟨_,Submodule.subset_span (hv x)⟩
  let color (x):= ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color),Fintype.card_sigma,Nat.cast_sum]
  have he:∑ _c:ModN M 2,r = 2 ^ finrank ℤ M * r:= by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d,rfl⟩:= (show Function.Surjective (ModN.mkQ (G:= ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y:= {x // color x = ModN.mkQ 2 d}
  have lift (x:Y):∃ z:M,(z:V) + z = f x - v - d:= by
    obtain ⟨z,hz⟩:= (Submodule.Quotient.eq _).mp x.prop
    have hz':z + z = g x - d:= by simpa [two_smul] using hz
    exact ⟨z,congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y:Y):(z x:V) - z y + ((z x:V) - z y) = f x - f y:= by
    rw [sub_add_sub_comm,hz,hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e,hxy,sub_self,add_zero])))
theorem bound_zero {B:Set V} (hB:B.Finite) (h:finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1:= by
  have:= Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have:Subsingleton X:= ⟨fun x y => by
    have he:f x - f y ∈ Submodule.span ℤ B:= Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this
variable {ι:Type*}
private theorem prod_max (s:Finset ι) (q:ι→ ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s,max 1 (q i) ≤
      ∏ i ∈ s,max 1 (2 * q i):= by
  rw [← Finset.prod_const,Finset.prod_filter,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h),one_mul]; exact le_max_left ..
theorem count {T:Type*} (s:Finset ι) (d:ℕ)
    (B:T→ Set V) (q:T→ ι→ ℝ) (half:T→ T)
    (hq:∀ t i,2 * q (half t) i = q t i)
    (hB:∀ t,(B t).Finite)
    (hstep:∀ t,∀ x ∈ Submodule.span ℤ (B t),x + x ∈ B t→ x ∈ B (half t))
    (hd:∀ t,finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t:T) :
    Bound (B t) ((∏ i ∈ s,max 1 (2 * q t i)) ^ d):= by
  obtain ⟨n,hn⟩:∃ n:ℕ,∀ i ∈ s,q t i < 2 ^ n:= by
    obtain ⟨b,hb⟩:= (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n,hn⟩:= pow_unbounded_of_one_lt b (by norm_num:(1:ℝ) < 2)
    exact ⟨n,fun i hi => (hb ⟨i,hi,rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h:= hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge),Finset.card_empty,zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h:= hn i hi
      rw [← hq,pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _
end Parity
theorem prod_le_card_of_basis {K V ι:Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {S:Set V} (hS:S.Finite) (b:Basis ι K V) {q:ι→ ℝ} (hq:∀ i,0 ≤ q i)
    (u:ι→ Finset K) (hu:∀ i,q i ≤ (u i).card)
    (h:∀ a:ι→ K,(∀ i,a i ∈ u i)→ (∑ i,a i • b i) ∈ S) :
    ∏ i,q i ≤ S.ncard:= by
  refine (Finset.prod_le_prod (fun i _ => hq i) (fun i _ => hu i)).trans ?_
  rw [← Nat.cast_prod,Nat.cast_le,← Fintype.card_piFinset,Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card_of_injOn b.equivFun.symm
    (fun a ha => hS.mem_toFinset.mpr (by
      rw [Basis.equivFun_symm_apply]; exact h a (Fintype.mem_piFinset.mp ha)))
    b.equivFun.symm.injective.injOn
namespace GoN
open Metric
variable {E:Type*} [NormedAddCommGroup E]
public def points (L:Submodule ℤ E) (r:ℝ):= closedBall (0:E) r ∩ (L:Set E)
theorem mem_points {L:Submodule ℤ E} {r:ℝ} {x:E} :
    x ∈ points L r ↔ x ∈ L ∧ ‖x‖ ≤ r:= by
  simp [points,and_comm]
theorem points_finite [ProperSpace E] (L:Submodule ℤ E) [DiscreteTopology L] (r:ℝ) :
    (points L r).Finite:= finite_inter_discrete L isBounded_closedBall
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
theorem card_le (r:ℝ) :
    (points L r).ncard ≤
      ∏ i ∈ Finset.range (finrank ℝ E),max 1 (2 * ((2 * r) / latticeMin L i)):= by
  have span t:Submodule.span ℤ (points L t) ≤ L :=
    Submodule.span_le.mpr fun _ h => h.2
  have:Module.IsTorsionFree ℤ E:= Module.IsTorsionFree.trans ℝ
  rw [← pow_one (∏ _ ∈ _,_)]
  refine (Parity.count _ 1 (points L) (fun t i => t / latticeMin L i) (· / 2)
    (fun t i => by ring) (points_finite L) ?_ ?_ (2*r)).ncard_le (points_finite L r) ?_
  · intro t x hx h
    rw [mem_points] at h ⊢
    rw [← two_smul ℝ,norm_smul,Real.norm_ofNat] at h
    exact ⟨span _ hx,by linarith [h.2]⟩
  · intro t
    have hd:DiscreteTopology (Submodule.span ℤ (points L t)) :=
      (Topology.IsEmbedding.inclusion (t:= (L:Set E)) (span t)).discreteTopology
    change (points L t).finrank ℤ ≤ _
    have hf:= Finset.filter_congr (fun i hi =>
      show 1 ≤ t / latticeMin L i ↔ minimum ℝ (L:Set E) (‖·‖) i ≤ t from
      one_le_div (latticeMin_pos L (Finset.mem_range.mp hi)))
    rw [← Real.finrank_eq_int_finrank_of_discrete hd,hf,
      (discreteCost_lattice L).range_filter,Finset.card_range,mul_one]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun x hx =>
      mem_lowSpan (mem_points.mp hx).1 (mem_points.mp hx).2)
  · intro x hx y hy
    rw [mem_points] at *
    exact ⟨L.sub_mem hx.1 hy.1,(norm_sub_le ..).trans (by linarith [hx.2,hy.2])⟩
theorem le_card (r:ℝ) (hr:0 ≤ r) :
    ∏ i ∈ Finset.range (finrank ℝ E),max 1 ((r / (finrank ℝ E + 1)) / latticeMin L i) ≤
      (points L r).ncard:= by
  let C:= r / (finrank ℝ E + 1)
  have hC:0 ≤ C:= by unfold C; positivity
  obtain ⟨b,hb,he⟩:= (discreteCost_lattice L).exists_basis rfl
  let u (i:Fin (finrank ℝ E)):Finset ℝ :=
    (Finset.range (⌊C / latticeMin L i⌋₊ + 1)).image Nat.cast
  have hb_i (i) (a) (ha:a ∈ u i):a • b i ∈ L ∧ ‖a • b i‖ ≤ C:= by
    obtain ⟨j,hj,rfl⟩:= Finset.mem_image.mp ha
    constructor
    · rw [Nat.cast_smul_eq_nsmul]; exact L.toAddSubgroup.nsmul_mem (hb i) j
    have hpos:= latticeMin_pos L i.isLt
    rw [norm_smul,Real.norm_natCast,he]
    exact (le_div_iff₀ hpos).mp
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
        (Nat.floor_le (div_nonneg hC hpos.le)))
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_le_card_of_basis (points_finite L r) b (fun _ => by positivity) u ?_ ?_
  · intro i
    unfold u
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range,
      Nat.cast_add,Nat.cast_one]
    exact max_le (by simp) (Nat.lt_floor_add_one _).le
  intro a ha
  refine mem_points.mpr ⟨L.sum_mem (fun i _ => (hb_i i _ (ha i)).1),?_⟩
  refine (norm_sum_le ..).trans
    ((Finset.sum_le_sum (fun i _ => (hb_i i _ (ha i)).2)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC).trans
    (mul_div_cancel₀ _ (by positivity)).le
public def k (n m:ℕ):ℝ:= ((n:ℝ) + 2) ^ m
lemma k_one (n):k n 1 = n + (2:ℝ):= pow_one _
lemma k_le (n):Monotone (k n):= fun _ _ h => pow_le_pow_right₀ (by linarith) h
lemma one_le_k (n m):1 ≤ k n m:= one_le_pow₀ (by linarith)
lemma k_pos (n m):0 < k n m:= one_pos.trans_le (one_le_k ..)
lemma k_mul (n a b):k n a * k n b = k n (a+b):= (pow_add ..).symm
lemma k_pow (n a b):k n a ^ b = k n (a*b):= (pow_mul ..).symm
lemma two_le_k (n):2 ≤ k n 1:= by rw [k_one]; simp
lemma nat_le_k (n):n ≤ k n 1:= by rw [k_one]; simp
lemma k_le_error (n m) (h:m ≤ (n+2)^3):k n m ≤ gonError n:= k_le n h
public def profile (r:ℝ):ℝ :=
  ∏ i ∈ Finset.range (finrank ℝ E),max 1 (r / latticeMin L i)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_nonneg (r):0 ≤ profile L r:= Finset.prod_nonneg (fun _ _ => by positivity)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_scale {c a:ℝ} (hc:1 ≤ c) (ha:c ≤ a) (r:ℝ) :
    profile L (c*r) ≤ a^(finrank ℝ E) * profile L r:= by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) ha _) (profile_nonneg L r))
  unfold profile
  nth_rw 2 [← Finset.card_range (finrank ℝ E)]
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  rw [mul_div_assoc]
  exact max_le (one_le_mul_of_one_le_of_one_le hc (le_max_left ..))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))
theorem card_le_profile (r:ℝ) :
    (points L r).ncard ≤ k (finrank ℝ E) (2 * finrank ℝ E) * profile L r:= by
  rw [← k_pow]
  refine (card_le L r).trans (le_trans ?_ (profile_scale L (c:= 4) (by norm_num) ?_ r))
  · simp_rw [← mul_div_assoc,← mul_assoc,show (2:ℝ) * 2 = 4 by norm_num]; exact le_rfl
  · rw [show 4 = (2:ℝ)^2 by norm_num]; unfold k; gcongr; simp
theorem profile_le_card (r:ℝ) (hr:0 ≤ r) :
    profile L r ≤ k (finrank ℝ E) (finrank ℝ E) * (points L r).ncard:= by
  have h:= profile_scale L (c:= finrank ℝ E + 1) (a:= finrank ℝ E + 2)
    (by linarith) (by linarith) (r / (finrank ℝ E + 1))
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_card L r hr) (by positivity))
theorem count (r:ℝ) (hr:0 ≤ r) {n} (hn:finrank ℝ E = n) :
    let N:= (points L r).ncard
    let P:= ∏ i ∈ Finset.range n,max 1 (r / latticeMin L i)
    P ≤ gonError n * N ∧ (N:ℝ) ≤ gonError n * P:= by
  subst n
  exact ⟨(profile_le_card L r hr).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (Nat.cast_nonneg _)),
    (card_le_profile L r).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (profile_nonneg ..))⟩
omit [IsZLattice ℝ L] in
private theorem exists_reduced {n:ℕ} (R:Fin n→ ℝ)
    (b:Basis (Fin n) ℝ E) (hb:∀ i,b i ∈ points L (R i)) :
    ∃ a:Basis (Fin n) ℝ E,(∀ i,a i ∈ points L (R i)) ∧
      ∀ i,∀ x ∈ points L (R i),|a.repr x i| < 1→ a.repr x i = 0:= by
  have hs:{a:Basis (Fin n) ℝ E | ∀ i,a i ∈ points L (R i)}.Finite :=
    (Set.Finite.pi' (fun i => points_finite L (R i))).preimage
      (DFunLike.coe_injective.injOn)
  obtain ⟨a,ha,hm⟩:= Set.exists_min_image _ (fun a:Basis (Fin n) ℝ E => |b.det a|) hs ⟨b,hb⟩
  refine ⟨a,ha,fun i x hx he => ?_⟩
  by_contra hn
  obtain ⟨c,hc⟩:= Gauge.exists_basis_det a
    (show a.det (update (⇑a) i x) ≠ 0 by rwa [Gauge.det_update])
  have h:= hm c (fun j => by
    rw [hc]
    rcases eq_or_ne j i with rfl | hji
    · rwa [update_self]
    · rw [update_of_ne hji]; exact ha j)
  rw [← b.det_mul_det a c,abs_mul,hc,Gauge.det_update] at h
  exact h.not_gt (mul_lt_of_lt_one_right (abs_pos.mpr (b.isUnit_det a).ne_zero) he)
theorem lattice_basis_of_small_box {n:ℕ} (hn:finrank ℝ E = n)
    (a:Basis (Fin n) ℝ E) (ha:∀ i,a i ∈ L)
    (h:∀ x ∈ L,(∀ i,|a.repr x i| ≤ 1/2)→ x = 0) :
    ∃ b:Basis (Fin n) ℤ L,∀ i,(b i:E) = a i:= by
  let z (i):L:= ⟨a i,ha i⟩
  have hs:⊤ ≤ Submodule.span ℤ (Set.range z):= by
    intro x _
    let m (i):= round (a.repr x i)
    let y:= ∑ i,m i • z i
    have ey:(y:E) = ∑ i,(m i:ℝ) • a i:= by simp [y,z,Int.cast_smul_eq_zsmul]
    have he:(x:E) - y = 0:= by
      apply h _ (L.sub_mem x.prop y.prop)
      intro i
      rw [map_sub,Finsupp.sub_apply,ey,a.repr_sum_self]
      exact abs_sub_round _
    rw [show x = y from Subtype.ext (sub_eq_zero.mp he)]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hi:= linearIndependent_of_top_le_span_of_card_le_finrank hs
    (by rw [Fintype.card_fin,ZLattice.rank ℝ,hn])
  exact ⟨Basis.mk hi hs,fun i => by rw [Basis.coe_mk]⟩
theorem short_basis {n} (hn:finrank ℝ E = n) :
    ∃ b:Basis (Fin n) ℤ L,∀ i,‖b i‖ ≤ k n n * latticeMin L i:= by
  have hi (i:Fin n):i.val < finrank ℝ E:= hn.symm ▸ i.isLt
  let R (i:Fin n):= k n i.val * latticeMin L i
  have hR i:0 < R i:= mul_pos (k_pos ..) (latticeMin_pos L (hi i))
  have hmono (j i:Fin n) (hji:j < i):k n 1 * R j ≤ R i:= by
    unfold R
    rw [← mul_assoc,mul_comm (k n 1),k_mul]
    exact mul_le_mul (k_le n hji)
      ((discreteCost_lattice L).minimum_mono (Fin.le_def.mp hji.le) (hi i))
      (latticeMin_pos L (hi j)).le (k_pos ..).le
  obtain ⟨d,hd,he⟩:= (discreteCost_lattice L).exists_basis hn
  obtain ⟨a,ha,ha'⟩:= exists_reduced L R d (fun i =>
    mem_points.mpr ⟨hd i,(he i).trans_le (le_mul_of_one_le_left
      (latticeMin_pos L (hi i)).le (one_le_k ..))⟩)
  simp_rw [mem_points] at ha
  suffices h:∀ x ∈ L,(∀ i,|a.repr x i| ≤ 1/2)→ x = 0 by
    obtain ⟨b,hb⟩:= lattice_basis_of_small_box L hn a (fun i => (ha i).1) h
    refine ⟨b,fun i => ?_⟩
    rw [← Submodule.norm_coe,hb]
    exact (ha i).2.trans (mul_le_mul_of_nonneg_right (k_le n i.isLt.le)
      (latticeMin_pos L (hi i)).le)
  intro x hx h
  by_contra hne
  obtain ⟨i,himem,himax⟩:= Finset.exists_max_image (a.repr x).support id
    (Finsupp.support_nonempty_iff.mpr (by simpa))
  refine (Finsupp.mem_support_iff.mp himem)
    (ha' i x (mem_points.mpr ⟨hx,?_⟩) ((h i).trans_lt (by norm_num)))
  rw [← a.sum_repr x]
  refine (norm_sum_le ..).trans ?_
  have hj j:‖a.repr x j • a j‖ ≤ R j / 2:= by
    rw [norm_smul,Real.norm_eq_abs,div_eq_inv_mul,← one_div]
    exact mul_le_mul (h j) (ha j).2 (norm_nonneg _) (by norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← add_halves (R i)]
  refine add_le_add (hj i) ((mul_le_mul_iff_right₀ (k_pos n 1)).mp ?_)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (R i / 2) (fun j hj' => ?_)).trans ?_
  · by_cases hz:a.repr x j = 0
    · rw [hz,zero_smul,norm_zero,mul_zero]
      exact (half_pos (hR i)).le
    have hle:j ≤ i:= himax j (Finsupp.mem_support_iff.mpr hz)
    refine (mul_le_mul_of_nonneg_left (hj j) (k_pos ..).le).trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact hmono j i (hle.lt_of_ne (Finset.mem_erase.mp hj').1)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (nat_le_k n)) (half_pos (hR i)).le
    exact_mod_cast (Finset.card_erase_le ..).trans_eq (by simp)
open MeasureTheory Bornology
open scoped Pointwise ENNReal
variable [MeasurableSpace E] [BorelSpace E]
variable (μ:Measure E) [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [BorelSpace E] in
theorem min_nonneg (i):0 ≤ latticeMin L i:= by
  by_cases h:i < finrank ℝ E
  · exact (latticeMin_pos L h).le
  unfold latticeMin minimum
  rw [Set.eq_empty_of_forall_notMem (s:= {t | i < finrank ℝ
    (lowSpan ℝ (L:Set E) (‖·‖) t)}) (fun _ ht => h (lt_of_lt_of_le ht (Submodule.finrank_le _))),
    Real.sInf_empty]
public def radius (n:ℕ):ℝ:= gonError n * latticeMin L (n-1)
omit [MeasurableSpace E] [BorelSpace E] in
lemma radius_nonneg (n):0 ≤ radius L n :=
  mul_nonneg (by linarith [gonError_ge n]) (min_nonneg ..)
omit [μ.IsAddHaarMeasure] in
theorem domain {n} (hn:finrank ℝ E = n) :
    ∃ F,IsAddFundamentalDomain L F μ ∧ F ⊆ closedBall (0:E) (radius L n):= by
  obtain ⟨b,hb⟩:= short_basis L hn
  let a:= b.ofZLatticeBasis ℝ L
  refine ⟨_,ZLattice.isAddFundamentalDomain b μ,fun x hx => ?_⟩
  have hw (i:Fin n):‖a.repr x i • a i‖ ≤ k n n * latticeMin L (n-1):= by
    obtain ⟨hl,hu⟩:= (ZSpan.mem_fundamentalDomain a).mp hx i
    rw [norm_smul,Real.norm_of_nonneg hl]
    unfold a; rw [Basis.ofZLatticeBasis_apply,Submodule.norm_coe]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu.le).trans ((hb i).trans ?_)
    exact mul_le_mul_of_nonneg_left ((discreteCost_lattice L).minimum_mono
      (by omega) (by have:= i.isLt; omega)) (k_pos ..).le
  rw [mem_closedBall,dist_zero_right,← a.sum_repr x]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hw i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,radius]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (nat_le_k n)
    (k_pos n n).le).trans ?_) (min_nonneg ..)
  rw [k_mul]
  exact k_le_error _ _ (by ring_nf; omega)
omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L] in
lemma tsum_points {s:Set E} (hs:IsBounded s) (v:ℝ≥0∞) :
    (∑' x:L,if (x:E) ∈ s then v else 0) = (s ∩ L).ncard * v:= by
  let t:= {x:L | (x:E) ∈ s}
  have e:Subtype.val '' t = s ∩ L:= by ext; simp [t,and_comm]
  have ht:t.Finite:= Set.Finite.of_finite_image
    (e.symm ▸ finite_inter_discrete L hs) Subtype.val_injective.injOn
  rw [← e,Set.ncard_image_of_injective _ Subtype.val_injective,
    tsum_eq_sum (s:= ht.toFinset)
      (fun x hx => if_neg (fun h:(x:E) ∈ s => hx (ht.mem_toFinset.mpr h)))]
  rw [Set.ncard_eq_toFinset_card t ht,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl (fun x hx => if_pos (ht.mem_toFinset.mp hx))
theorem measure_compare {n} (hn:finrank ℝ E = n)
    {s t:Set E} (ht:IsBounded t)
    (h:∀ x ∈ s,closedBall x (radius L n) ⊆ t) :
    μ.real s ≤ (t ∩ L).ncard * ZLattice.covolume L μ ∧
    (s ∩ L).ncard * ZLattice.covolume L μ ≤ μ.real t:= by
  have:VAddInvariantMeasure L E μ:= ⟨fun x u _ => measure_preimage_vadd μ (x:E) u⟩
  obtain ⟨F,hF,hf⟩:= domain L μ hn
  have hdist (x:L) {y:E} (hy:y ∈ x +ᵥ F):dist y x ≤ radius L n:= by
    obtain ⟨z,hz,rfl⟩:= hy
    change dist ((x:E) + z) x ≤ _
    simpa using hf hz
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  constructor
  · have:μ s ≤ (t ∩ L).ncard * μ F:= by
      rw [hF.measure_eq_tsum',← tsum_points L ht]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      · exact (measure_mono Set.inter_subset_right).trans_eq (measure_vadd μ x F)
      next hx =>
        have he:s ∩ (x +ᵥ F) = ∅:= Set.eq_empty_of_forall_notMem (fun y hy =>
          hx (h y hy.1 (mem_closedBall'.mpr (hdist x hy.2))))
        rw [he,measure_empty]
    have hfb:= isBounded_closedBall.subset hf
    simpa [measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hfb.measure_lt_top.ne) this
  · have hs:IsBounded s:= ht.subset
      (fun x hx => h x hx (mem_closedBall_self (radius_nonneg ..)))
    have:(s ∩ L).ncard * μ F ≤ μ t:= by
      rw [hF.measure_eq_tsum' t,← tsum_points L hs]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      next hx =>
        exact (measure_vadd μ x F).symm.trans_le
          (measure_mono (fun y hy => ⟨h x hx (hdist x hy),hy⟩))
      exact zero_le
    simpa [measureReal_def] using ENNReal.toReal_mono ht.measure_lt_top.ne this
public def prodMin (n:ℕ):= ∏ i ∈ Finset.range n,latticeMin L i
omit [MeasurableSpace E] [BorelSpace E] in
lemma prodMin_pos {n} (hn:finrank ℝ E = n):0 < prodMin L n :=
  Finset.prod_pos fun _ hi => latticeMin_pos L (by rw [hn]; exact Finset.mem_range.mp hi)
omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_mul {n} (hn:finrank ℝ E = n) {r:ℝ} (hr:radius L n ≤ r) :
    profile L r * prodMin L n = r^n:= by
  subst n
  unfold profile prodMin
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Finset.card_range (finrank ℝ E),← Finset.prod_const]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hpos:= latticeMin_pos L hi
  have hle:latticeMin L i ≤ r :=
    ((discreteCost_lattice L).minimum_mono (j:= finrank ℝ E - 1)
      (by omega) (by omega)).trans
        ((le_mul_of_one_le_left (min_nonneg ..) (gonError_ge _)).trans hr)
  rw [max_eq_right ((one_le_div hpos).mpr hle),div_mul_cancel₀ _ hpos.ne']
theorem covol_estimate {n} (hn:finrank ℝ E = n)
    (hμ:∀ r:ℝ,0 ≤ r→ μ.real (closedBall (0:E) r) = (2*r)^n) :
    prodMin L n ≤ k n (2*n) * ZLattice.covolume L μ ∧
    ZLattice.covolume L μ ≤ k n (3*n) * prodMin L n:= by
  let r:= radius L n + 1
  have hr:radius L n < r:= lt_add_one _
  have hr0:= (radius_nonneg L n).trans_lt hr
  have h2r:r ≤ 2*r:= by linarith
  obtain ⟨h₁,h₂⟩:= measure_compare L μ hn
    (s:= closedBall (0:E) r) (t:= closedBall (0:E) (2*r)) isBounded_closedBall
    (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))
  rw [hμ r hr0.le] at h₁
  rw [hμ _ (hr0.le.trans h2r),← mul_assoc,mul_pow] at h₂
  have hv:= ZLattice.covolume_pos L μ
  have hp t:0 < profile L t:= Finset.prod_pos (fun _ _ => by positivity)
  constructor
  · apply (mul_le_mul_iff_right₀ (hp (2*r))).mp
    rw [profile_mul L hn (hr.le.trans h2r),← mul_assoc,mul_comm _ (k _ _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right (hn ▸ card_le_profile L (2*r)) hv.le)
  · apply (mul_le_mul_iff_right₀ (hp r)).mp
    rw [mul_left_comm (profile _ r) (k n _),profile_mul L hn hr.le]
    have h:= profile_le_card L r hr0.le
    rw [hn] at h
    refine (mul_le_mul_of_nonneg_right h hv.le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₂ (k_pos ..).le).trans ?_
    rw [show 3*n = n + 2*n by omega,← k_mul,← k_pow,← mul_assoc]
    have:2 * 2 ≤ k n 2:= by
      rw [← k_mul n 1 1]
      exact mul_self_le_mul_self zero_le_two (two_le_k n)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) this _) (k_pos ..).le) (by positivity)
end GoN
open MeasureTheory Fintype
namespace GoN
variable {ι:Type*} [Fintype ι]
variable (L:Submodule ℤ (ι→ ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
theorem covol_pi :
    prodMin L (card ι) ≤ k (card ι) (2 * card ι) * ZLattice.covolume L volume ∧
    ZLattice.covolume L volume ≤ k (card ι) (3 * card ι) * prodMin L (card ι) :=
  covol_estimate L volume (Module.finrank_fintype_fun_eq_card ℝ) (fun r hr => by
    rw [measureReal_def,Real.volume_pi_closedBall _ hr,
      ENNReal.toReal_ofReal (by positivity)])
theorem det_le [DecidableEq ι] (x:ι→ ι→ ℝ) :
    |(Pi.basisFun ℝ ι).det x| ≤ k (card ι) (card ι) * ∏ i,‖x i‖:= by
  rw [Basis.det_apply,Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (∏ i,‖x i‖) (fun σ _ => ?_)).trans ?_
  · rw [abs_mul,← Int.cast_abs,show |(Equiv.Perm.sign σ:ℤ)| = 1 by simp,Int.cast_one,
      one_mul,Finset.abs_prod]
    simp_rw [Basis.toMatrix_apply,Pi.basisFun_repr]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => norm_le_pi_norm (x i) (σ i))
  · rw [nsmul_eq_mul,Finset.card_univ,card_perm]
    gcongr
    refine le_trans (b:= (card ι:ℝ) ^ card ι) (by exact_mod_cast Nat.factorial_le_pow _) ?_
    unfold k; gcongr; simp
theorem det_short [DecidableEq ι] (e:ι ≃ Fin (card ι)) (x:ι→ ι→ ℝ)
    (h:∀ i,‖x i‖ ≤ k (card ι) (card ι) * latticeMin L (e i)) :
    |(Pi.basisFun ℝ ι).det x| ≤ gonError (card ι) * ZLattice.covolume L volume:= by
  have hm:∏ i,latticeMin L (e i) = prodMin L (card ι) :=
    (e.prod_comp (fun i => latticeMin L i.val)).trans (Fin.prod_univ_eq_prod_range ..)
  refine (det_le x).trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => norm_nonneg _) (fun i _ => h i)) (k_pos ..).le).trans ?_)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hm,
    k_pow,← mul_assoc,k_mul]
  refine (mul_le_mul_of_nonneg_left (covol_pi L).1 (k_pos ..).le).trans ?_
  rw [← mul_assoc,k_mul]
  exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
    (ZLattice.covolume_pos L volume).le
theorem covol_mul_det [DecidableEq ι] (b:Basis ι ℤ L) (x:ι→ ι→ ℝ) :
    ZLattice.covolume L volume * |(b.ofZLatticeBasis ℝ L).det x| =
      |(Pi.basisFun ℝ ι).det x|:= by
  rw [ZLattice.covolume_eq_det L b,← Pi.basisFun_det_apply]
  have e:((↑):L→ _) ∘ b = ⇑(b.ofZLatticeBasis ℝ L) :=
    funext (fun _ => (Basis.ofZLatticeBasis_apply ..).symm)
  rw [e,← abs_mul,Basis.det_apply,Basis.det_apply,Basis.det_apply,← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]
theorem basis (e:ι ≃ Fin (card ι)) :
    ∃ b:Basis ι ℤ L,∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x,latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖:= by
  have hn:finrank ℝ (ι→ ℝ) = card ι:= Module.finrank_fintype_fun_eq_card ℝ
  obtain ⟨d,hd⟩:= short_basis L hn
  let b:= d.reindex e.symm
  have hb i:‖b i‖ ≤ k (card ι) (card ι) * latticeMin L (e i):= by
    rw [show b i = d (e i) from Basis.reindex_apply ..]
    exact hd _
  let a:= b.ofZLatticeBasis ℝ L
  refine ⟨b,fun i => ⟨(hb i).trans ?_,fun x => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega)) (min_nonneg ..)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx':= norm_pos_iff.mpr hx
  let c:= latticeMin L (e i) / ‖x‖
  have hc:0 ≤ c:= div_nonneg (min_nonneg ..) hx'.le
  have hj (j):‖update (⇑a) i (c • x) j‖ ≤ k (card ι) (card ι) * latticeMin L (e j):= by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self,norm_smul,Real.norm_of_nonneg hc]
      unfold c
      rw [div_mul_cancel₀ _ hx'.ne']
      exact le_mul_of_one_le_left (min_nonneg ..) (one_le_k ..)
    · unfold a
      rw [update_of_ne h,Basis.ofZLatticeBasis_apply]
      exact hb j
  have h:= det_short L e _ hj
  unfold a at h
  rw [← covol_mul_det L b,Gauge.det_update,mul_comm (gonError _),
    mul_le_mul_iff_right₀ (ZLattice.covolume_pos L volume),map_smul,Finsupp.smul_apply,
    smul_eq_mul,abs_mul,abs_of_nonneg hc] at h
  exact (div_le_iff₀ hx').mp (by rwa [mul_div_right_comm])
end GoN
open GoN
theorem GonLaws.assemblyStep:GonLaws where
  count L _ _ r hr:= GoN.count L r hr (Module.finrank_fintype_fun_eq_card ℝ)
  basis L _ _:= GoN.basis L
  volume_le_count L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).1
  count_le_volume L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).2
  covolume L _ _ :=
    ⟨(covol_pi L).1.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (ZLattice.covolume_pos L volume).le),
     (covol_pi L).2.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (prodMin_pos L (Module.finrank_fintype_fun_eq_card ℝ)).le)⟩
open Matrix
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator in
theorem GoN.isCompact_box (B D:ℝ) (hD:0 < D) :
    IsCompact {g:GL ι ℝ | (∀ i j,|g.val i j| ≤ B) ∧ D ≤ |g.val.det|}:= by
  have hc:IsCompact {M:Matrix ι ι ℝ | ∀ i j,|M i j| ≤ B}:= by
    have hp:IsCompact {x:ι→ ι→ ℝ | ∀ i j,|x i j| ≤ B} :=
      isCompact_pi_infinite (fun _:ι => isCompact_pi_infinite (fun _:ι =>
        show IsCompact {a:ℝ | |a| ≤ B} by simp only [abs_le]; exact isCompact_Icc))
    exact hp
  have he:Topology.IsEmbedding (Units.val:GL ι ℝ→ Matrix ι ι ℝ) :=
    (Units.isOpenEmbedding_val (R:= Matrix ι ι ℝ)).isEmbedding
  refine he.isCompact_preimage' (hc.inter_right
    (isClosed_le continuous_const continuous_id.matrix_det.abs)) ?_
  rintro M ⟨-,hm⟩
  exact (M.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp (hD.trans_le hm))))
namespace GoN
private theorem exists_lattice (g:GL ι ℝ) :
    ∃ (L:Submodule ℤ (ι→ ℝ)) (_:DiscreteTopology L) (_:IsZLattice ℝ L)
        (b:Basis ι ℤ L),∀ i j,(b j:ι→ ℝ) i = g.val i j:= by
  let c:= fun j i => g.val i j
  obtain ⟨a,ha⟩:= Gauge.exists_basis_det (Pi.basisFun ℝ ι)
    (show (Pi.basisFun ℝ ι).det c ≠ 0 by
      rw [Pi.basisFun_det_apply,show of c = g.val.transpose from rfl,det_transpose]
      exact (g.val.isUnit_iff_isUnit_det.mp g.isUnit).ne_zero)
  exact ⟨_,inferInstance,inferInstance,a.restrictScalars ℤ,
    fun i j => by rw [Basis.restrictScalars_apply,ha]⟩
variable {L:Submodule ℤ (ι→ ℝ)} (b:Basis ι ℤ L) (g:GL ι ℝ)
variable (hb:∀ i j,(b j:ι→ ℝ) i = g.val i j)
include hb
private theorem mul_repr (x:L) (i:ι) :
    (∑ j,g.val i j * (b.repr x j:ℝ)) = (x:ι→ ℝ) i:= by
  have h:= congrArg (fun y:L => (y:ι→ ℝ) i) (b.sum_repr x)
  simpa [-Basis.sum_repr,hb,mul_comm] using h
private theorem exists_change (c:Basis ι ℤ L) :
    ∃ m:GL ι ℤ,∀ i j,(c j:ι→ ℝ) i =
      (g * GeneralLinearGroup.map (Int.castRingHom ℝ) m).val i j:= by
  have hu:= b.isUnit_det c
  rw [Basis.det_apply,← isUnit_iff_isUnit_det] at hu
  refine ⟨hu.unit,fun i j => ?_⟩
  rw [Units.val_mul,mul_apply]
  simp only [GeneralLinearGroup.map_apply,IsUnit.unit_spec,Basis.toMatrix_apply]
  exact (mul_repr b g hb (c j) i).symm
variable [DiscreteTopology L] [IsZLattice ℝ L]
private theorem covol_gl:ZLattice.covolume L volume = |g.val.det|:= by
  rw [ZLattice.covolume_eq_det L b,
    show of (((↑):L→ _) ∘ b) = g.val.transpose from Matrix.ext (fun i j => hb j i),
    det_transpose]
private theorem leMin {δ:ℝ}
    (hx:∀ x:ι→ ℤ,x ≠ 0→ δ ≤ ‖g.val *ᵥ (Int.cast ∘ x)‖)
    (i:ℕ) (hi:i ∈ Finset.range (card ι)):δ ≤ latticeMin L i:= by
  obtain ⟨x,hL,hne,he⟩:= (discreteCost_lattice L).exists_eq (i:= i)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact Finset.mem_range.mp hi)
  let z:= fun j => b.repr (⟨x,hL⟩:L) j
  have e:g.val *ᵥ (Int.cast ∘ z) = x :=
    funext (mul_repr b g hb (⟨x,hL⟩:L))
  have hz:z ≠ 0:= by
    intro h
    have ez:Int.cast (R:= ℝ) ∘ z = 0:= by rw [h]; ext; simp
    exact hne (by rw [← e,ez,mulVec_zero])
  exact (show δ ≤ ‖x‖ by rw [← e]; exact hx z hz).trans_eq he
end GoN
theorem MahlerCompact.assemblyStep:MahlerCompact where
  compact ι _ _ d δ hδ:= by
    let n:= card ι
    let C:= k n (2*n)
    have hc:= k_pos n (2*n)
    refine ⟨_,isCompact_box (gonError n * (C*d / δ^(n-1))) (δ^n / C)
      (div_pos (pow_pos hδ _) hc),fun g hd hx => ?_⟩
    obtain ⟨L,_,_,b,hb⟩:= exists_lattice g
    have hd':ZLattice.covolume L volume ≤ d:= by rwa [covol_gl b g hb]
    have hprod:prodMin L n ≤ C * d :=
      (covol_pi L).1.trans (mul_le_mul_of_nonneg_left hd' hc.le)
    have hl:= leMin b g hb hx
    have hdlo:δ^n ≤ prodMin L n:= by
      exact (show δ ^ n = ∏ _ ∈ Finset.range n,δ from by simp).trans_le
        (Finset.prod_le_prod (fun _ _ => hδ.le) hl)
    have hu (i) (hi:i ∈ Finset.range n):latticeMin L i ≤ C*d / δ^(n-1):= by
      refine (le_div_iff₀ (pow_pos hδ _)).mpr (le_trans ?_ hprod)
      rw [prodMin,← Finset.mul_prod_erase _ _ hi]
      refine mul_le_mul_of_nonneg_left ?_ (min_nonneg ..)
      rw [show n-1 = ((Finset.range n).erase i).card by rw [Finset.card_erase_of_mem hi,
        Finset.card_range],← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hδ.le)
        (fun j hj => hl j (Finset.mem_erase.mp hj).2)
    let e:= Fintype.equivFin ι
    obtain ⟨b',hb'⟩:= GoN.basis L e
    obtain ⟨m,hm⟩:= exists_change b g hb b'
    refine ⟨m,fun i j => ?_,?_⟩
    · rw [← hm]
      exact (norm_le_pi_norm (b' j:ι→ ℝ) i).trans ((hb' j).1.trans
        (mul_le_mul_of_nonneg_left (hu (e j) (Finset.mem_range.mpr (e j).isLt))
          (zero_le_one.trans (gonError_ge n))))
    · rw [← covol_gl b' _ hm]
      exact (div_le_iff₀' hc).mpr (hdlo.trans (covol_pi L).1)
end OAT.Arith
end
end
end

-- Arith.Place.Approx
section
section
noncomputable section
open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace OAT.Arith
variable {K:Type*} [Field K] [NumberField K] {ι:Type*}
namespace Place
public instance (v:Place K):ProperSpace v.Completion:= by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have:Fact w.resPrime.val.Prime:= ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩:PPlace K w.resPrime.val)
private lemma denseRange_finite [Finite ι] {v:ι→ Place K} (hv:Injective v) :
    DenseRange (algebraMap K ((i:ι)→ (v i).Completion)):= by
  have h:= AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i):= (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i:Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i:DenseRange (f i):= by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x,rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)
lemma denseRange_algebraMap_pi {v:ι→ Place K} (hv:Injective v) :
    DenseRange (algebraMap K ((i:ι)→ (v i).Completion)):= by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩:= isOpen_pi_iff.mp hs y hy
  have ho:IsOpen (Set.univ.pi fun i:I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩:= (denseRange_finite (v:= fun i:I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i,fun i _ => (h i i.property).2⟩
  exact ⟨_,hle (fun i hi => hx (i:= ⟨i,hi⟩) trivial),x,rfl⟩
lemma denseRange_diagonal (K:Type*) [Field K] [NumberField K] :
    DenseRange (algebraMap K ((v:Place K)→ v.Completion)) :=
  denseRange_algebraMap_pi injective_id
lemma weak_approx {v:ι→ Place K} (hv:Injective v) {s:Set ι} (hs:s.Finite)
    (a:(i:ι)→ (v i).Completion) {ε:ι→ ℝ} (hε:∀ i ∈ s,0 < ε i) :
    ∃ x:K,∀ i ∈ s,‖algebraMap K _ x - a i‖ < ε i:= by
  have ho:IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩:= (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a,fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x,fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi
end Place
namespace FinPlace
lemma exists_small_step (v:FinPlace K) {r:ℝ} (hr:0 < r) :
    ∃ n:ℕ,v.step ^ (-(n:ℤ)) < r:= by
  simp_rw [zpow_neg,zpow_natCast,← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)
lemma crt {s:Set (FinPlace K)} (hs:s.Finite)
    (a:FinPlace K→ 𝓞 K) {ε:FinPlace K→ ℝ} (hε:∀ v ∈ s,0 < ε v) :
    ∃ b:𝓞 K,∀ v ∈ s,v.abv ((b:K) - a v) < ε v:= by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩:= exists_forall_sub_mem_ideal (s:= hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b,fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)
lemma integral_cutoff {s:Set (FinPlace K)} (hs:s.Finite)
    {ε:FinPlace K→ ℝ} (hε:∀ v ∈ s,0 < ε v)
    {R:FinPlace K→ ℝ} (hR:∀ v,0 < R v) (hR':∀ᶠ v in cofinite,1 ≤ R v) :
    ∃ b:𝓞 K,(∀ v ∈ s,v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s,v.abv (b:K) ≤ R v:= by
  let e v:= if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩:= crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε:= e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b,fun v hv => ?_,fun v hv => ?_⟩
  · simpa [e,hv] using hb v (Or.inl hv)
  · by_cases h:1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e,hv] using (hb v (Or.inr h)).le
lemma strong_approx (a:(v:FinPlace K)→ v.place.Completion)
    (ha:∀ᶠ v in cofinite,‖a v‖ ≤ 1)
    {R:FinPlace K→ ℝ} (hR:∀ v,0 < R v) (hR':∀ᶠ v in cofinite,1 ≤ R v) :
    ∃ x:K,∀ v,‖algebraMap K _ x - a v‖ ≤ R v:= by
  let s:= {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs:s.Finite:= eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩:= Place.weak_approx (v:= fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε:= R) (fun v _ => hR v)
  let d v:= R v / max 1 (v.abv x)
  have hd (v):0 < d v:= div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd':∀ᶠ v in cofinite,1 ≤ d v:= by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x),hR'] with v hv hv'
    simpa [d,max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩:= integral_cutoff hs (ε:= d) (fun v _ => hd v) hd hd'
  refine ⟨b * x,fun v => ?_⟩
  have h {y} (hy:v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v:= by
    rw [Place.norm_algebraMap,map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv:v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring,map_add,add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s,Set.mem_ofPred_eq,not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2
lemma approx_set {s:Set (FinPlace K)} (hs:s.Finite)
    (a:(v:FinPlace K)→ v.place.Completion)
    {ε:FinPlace K→ ℝ} (hε:∀ v ∈ s,0 < ε v) :
    ∃ x:K,(∀ v ∈ s,‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s,v.abv x ≤ 1:= by
  let R v:= if v ∈ s then ε v / 2 else 1
  have hs':∀ᶠ v in cofinite,v ∉ s:= by simpa [eventually_cofinite]
  have hR v:0 < R v:= by
    by_cases hv:v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩:= strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x,fun v hv => ?_,fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv] using hx v
lemma approx_integer_set {s:Set (FinPlace K)} (hs:s.Finite)
    (a:(v:FinPlace K)→ v.place.Completion) (ha:∀ v ∈ s,‖a v‖ ≤ 1)
    {ε:FinPlace K→ ℝ} (hε:∀ v ∈ s,0 < ε v) :
    ∃ x:𝓞 K,∀ v ∈ s,‖algebraMap K _ (x:K) - a v‖ < ε v:= by
  obtain ⟨x,hx,hx'⟩:= approx_set hs a (ε:= fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi:IsIntegral ℤ x:= by
    rw [isIntegral_iff]
    intro v
    by_cases hv:v ∈ s
    · have h:= IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel,Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩,fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩
variable (v:FinPlace K)
lemma approx_integer (a:v.place.Completion) (ha:‖a‖ ≤ 1)
    {ε:ℝ} (hε:0 < ε) :
    ∃ x:𝓞 K,‖algebraMap K _ (x:K) - a‖ < ε:= by
  obtain ⟨x,hx⟩:= approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε:= fun _ => ε) (fun _ _ => hε)
  exact ⟨x,by simpa using hx v rfl⟩
lemma exists_abv_eq_norm (a:v.place.Completion):∃ x,v.abv x = ‖a‖:= by
  by_cases ha:a = 0
  · exact ⟨0,by simp [ha]⟩
  obtain ⟨x,hx⟩:= v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm,dist_eq_norm] at hx
  have e:= IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel,Place.norm_algebraMap,max_eq_right hx.le] at e
  exact ⟨x,e⟩
lemma norm_eq_step {a:v.place.Completion} (ha:a ≠ 0) :
    ∃ n:ℤ,‖a‖ = v.step ^ n:= by
  obtain ⟨x,hx⟩:= v.exists_abv_eq_norm a
  have hx0:x ≠ 0:= v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_,hx.symm.trans (v.abv_eq_step hx0)⟩
lemma norm_lt_step_iff (a:v.place.Completion):‖a‖ < v.step ↔ ‖a‖ ≤ 1:= by
  obtain ⟨x,hx⟩:= v.exists_abv_eq_norm a
  rw [← hx,abv_lt_step_iff]
lemma exists_norm_eq_step_zpow (n:ℤ):∃ a:v.place.Completion,‖a‖ = v.step ^ n:= by
  obtain ⟨x,hx⟩:= v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x,by simpa⟩
end FinPlace
open FractionalIdeal
public abbrev FracIdeal (K:Type*) [Field K] [NumberField K]:= FractionalIdeal (𝓞 K)⁰ K
variable {I J:FracIdeal K}
namespace FinPlace
variable (v:FinPlace K)
public def radius:FracIdeal K →*₀ ℝ where
  toFun I:= if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero':= if_pos rfl
  map_one':= by rw [if_neg one_ne_zero,count_one,neg_zero,zpow_zero]
  map_mul' I J:= by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [if_neg (mul_ne_zero hI hJ),if_neg hI,if_neg hJ,count_mul K v hI hJ,
      neg_add,zpow_add₀ v.step_pos.ne']
lemma radius_eq (hI:I ≠ 0):v.radius I = v.step ^ (- count K v I) :=
  if_neg hI
lemma radius_pos (hI:I ≠ 0):0 < v.radius I:= by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _
lemma radius_nonneg (I:FracIdeal K):0 ≤ v.radius I:= by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le
lemma radius_mono:Monotone v.radius:= by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ:J ≠ 0:= by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI,radius_eq v hJ,zpow_le_zpow_iff_right₀ v.one_lt_step,neg_le_neg_iff]
  exact count_mono K v hI h
lemma radius_span_algebraMap (z:𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z):= by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz':algebraMap (𝓞 K) K z ≠ 0:= by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'),← coeIdeal_span_singleton,
    count_coe K v (by simpa),abv_eq_val,HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz,valToReal_exp]
@[simp] lemma radius_span (x:K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x:= by
  obtain ⟨a,b,hb,e⟩:= IsFractionRing.div_surjective (𝓞 K) x
  have hb':algebraMap (𝓞 K) K b ≠ 0:= by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv,← radius_span_algebraMap v b,← map_mul,
    spanSingleton_mul_spanSingleton,← e,radius_span_algebraMap]
lemma eventually_radius (hI:I ≠ 0) :
    ∀ᶠ v:FinPlace K in cofinite,v.radius I = 1:= by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI,hv,neg_zero,zpow_zero]
lemma abv_le_radius {x:K} (hx:x ∈ I):v.abv x ≤ v.radius I:= by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)
lemma le_iff_radius_le:I ≤ J ↔ ∀ v:FinPlace K,v.radius I ≤ v.radius J:= by
  refine ⟨fun h v => v.radius_mono h,fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ:J ≠ 0:= by
    rintro rfl
    let w:FinPlace K:= (Classical.ofNonempty:PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle:I * J⁻¹ ≤ 1 by
    simpa [mul_assoc,inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi:IsIntegral ℤ x:= (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul,map_inv₀,← div_eq_mul_inv,div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩
lemma mem_iff_le_radius {x:K}:x ∈ I ↔ ∀ v:FinPlace K,v.abv x ≤ v.radius I:= by
  rw [← spanSingleton_le_iff_mem,le_iff_radius_le]
  simp
lemma approx_fracIdeal (hI:I ≠ 0) (a:(v:FinPlace K)→ v.place.Completion)
    (ha:∀ v,‖a v‖ ≤ v.radius I) {s:Set (FinPlace K)} (hs:s.Finite)
    {ε:FinPlace K→ ℝ} (hε:∀ v ∈ s,0 < ε v) :
    ∃ x ∈ I,∀ v ∈ s,‖algebraMap K _ x - a v‖ < ε v:= by
  let R v:= if v ∈ s then min (ε v / 2) (v.radius I) else v.radius I
  have ha':∀ᶠ v in cofinite,‖a v‖ ≤ 1 :=
    (eventually_radius hI).mono fun v hv => (ha v).trans hv.le
  have hR v:0 < R v:= by
    by_cases hv:v ∈ s
    · exact (lt_min (half_pos (hε v hv)) (v.radius_pos hI)).trans_le (if_pos hv).symm.le
    · exact (v.radius_pos hI).trans_le (if_neg hv).symm.le
  have hs':∀ᶠ v in cofinite,v ∉ s:= by simpa [eventually_cofinite]
  obtain ⟨x,hx⟩:= strong_approx a ha' hR (by
    filter_upwards [hs',eventually_radius hI] with v hv e; simp [R,hv,e])
  refine ⟨x,mem_iff_le_radius.mpr fun v => ?_,fun v hv => ?_⟩
  · have h:= IsUltrametricDist.norm_add_le_max (algebraMap K _ x - a v) (a v)
    rw [sub_add_cancel,Place.norm_algebraMap] at h
    exact h.trans (max_le ((hx v).trans (by unfold R; split <;> simp)) (ha v))
  · have h:= hx v
    simp [R,hv] at h
    exact h.1.trans_lt (half_lt_self (hε v hv))
lemma exists_abv_eq_radius (I:FracIdeal K):∃ x ∈ I,v.abv x = v.radius I:= by
  rcases eq_or_ne I 0 with rfl | hI
  · exact ⟨0,by simp,by simp⟩
  choose a ha using (fun w:FinPlace K =>
    show ∃ y:w.place.Completion,‖y‖ = w.radius I by
      rw [radius_eq _ hI]
      exact w.exists_norm_eq_step_zpow _)
  obtain ⟨x,hx,h⟩:= approx_fracIdeal hI a (fun w => (ha w).le) (Set.finite_singleton v)
    (ε:= fun w => w.radius I) (fun w _ => w.radius_pos hI)
  have hlt:‖algebraMap K _ x - a v‖ < ‖a v‖:= (h v rfl).trans_le (ha v).ge
  have e:= IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel,max_eq_right hlt.le,ha,Place.norm_algebraMap] at e
  exact ⟨x,hx,e⟩
lemma absNorm_eq_finprod (hI:I ≠ 0) :
    (absNorm I:ℝ) = ∏ᶠ w:FinPlace K,(w.radius I)⁻¹ ^ w.deg:= by
  let f (w:FinPlace K):= (w.asIdeal:FracIdeal K) ^ count K w I
  have hf:HasFiniteMulSupport f:= by
    apply (eventually_cofinite (p:= fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h:∏ᶠ w,f w = I:= finprod_heightOneSpectrum_factorization' K hI
  let g:FracIdeal K →*₀ ℝ:= (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h,map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal:FracIdeal K) ^ count K w I):ℝ) = _
  rw [map_zpow₀,coeIdeal_absNorm,Rat.cast_zpow,Rat.cast_natCast,← w.step_pow_deg,
    radius_eq w hI,zpow_neg,inv_inv,← zpow_natCast,← zpow_mul,mul_comm _ (count ..),
    zpow_mul,zpow_natCast]
lemma log_absNorm (hI:I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w:FinPlace K,-(w.deg * Real.log (w.radius I)):= by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow,Real.log_inv,mul_neg])
public def floorLog (r:ℝ):ℤ:= ⌊r / Real.log v.step⌋
@[simp] lemma floorLog_zero:v.floorLog 0 = 0:= by simp [floorLog]
lemma le_floorLog_iff (r:ℝ) (n:ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r:= by
  rw [floorLog,Int.le_floor,le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _),Real.log_zpow]
lemma step_floorLog_le (r:ℝ):v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl
lemma exp_lt_step_floorLog_mul (r:ℝ) :
    Real.exp r < v.step ^ (v.floorLog r) * v.step:= by
  rw [← zpow_add_one₀ v.step_pos.ne',← not_le,← le_floorLog_iff]
  exact not_le_of_gt (lt_add_one _)
lemma le_step_floorLog_iff (r:ℝ) (x:K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r:= by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg,(zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx,zpow_le_zpow_iff_right₀ v.one_lt_step,le_floorLog_iff]
lemma step_floorLog_eq {r:ℝ} (h:∃ x,v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r:= by
  obtain ⟨x,hx⟩:= h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))
public def idealOfBox (R:FinPlace K→ ℝ):FracIdeal K :=
  ∏ᶠ w:FinPlace K,(w.asIdeal:FracIdeal K) ^ (- w.floorLog (R w))
lemma idealOfBox_ne_zero (R:FinPlace K→ ℝ):idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))
variable {R:FinPlace K→ ℝ}
lemma count_idealOfBox (hR:HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v):= by
  refine count_finprod K v (fun w:FinPlace K => - w.floorLog (R w)) ?_
  have h:∀ᶠ w in cofinite,R w = 0:= eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw,floorLog_zero,neg_zero])
lemma radius_idealOfBox (hR:HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v):= by
  rw [radius_eq v (idealOfBox_ne_zero R),count_idealOfBox v hR,neg_neg]
lemma mem_idealOfBox (hR:HasFiniteSupport R) (x:K) :
    x ∈ idealOfBox R ↔ ∀ v:FinPlace K,v.abv x ≤ Real.exp (R v):= by
  simp_rw [mem_iff_le_radius,radius_idealOfBox _ hR,le_step_floorLog_iff]
lemma exists_fracIdeal (hR:HasFiniteSupport R)
    (hex:∀ w:FinPlace K,∃ x,w.abv x = Real.exp (R w)) :
    ∃ I:(FracIdeal K)ˣ,
      (∀ x ∈ I.val,∀ w:FinPlace K,w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w:FinPlace K,-(w.deg * R w):= by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R),fun x => (mem_idealOfBox hR x).mp,?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR,w.step_floorLog_eq (hex w),Real.log_exp]
end FinPlace
variable {L M:Type*} [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {u:Place M} {v:Place K} {w:Place L}
lemma comap_comp_eq {i:K →+* L} {j:L →+* M}
    (h:w.comap i = v) (h':u.comap j = w):u.comap (j.comp i) = v:= by
  rw [comap_comp,h',h]
lemma comap_symm_eq (e:K ≃+* L) (h:w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w:= by
  subst v
  exact ext (by simp)
lemma continuous_ringHom_ext {E:Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g:v.Completion →+* E} (hf:Continuous f) (hg:Continuous g)
    (h:∀ x:K,f (algebraMap K _ x) = g (algebraMap K _ x)):f = g :=
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))
public def map (i:K →+* L) (h:w.comap i = v):v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)
@[simp] lemma map_algebraMap (i:K →+* L) (h:w.comap i = v) (x:K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _
lemma map_isometry (i:K →+* L) (h:w.comap i = v):Isometry (map i h) :=
  v.extend_isometry _ _
@[simp] lemma norm_map (i:K →+* L) (h:w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..
lemma continuous_map (i:K →+* L) (h:w.comap i = v):Continuous (map i h) :=
  (map_isometry i h).continuous
@[simp] lemma map_id (v:Place K) :
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp)
lemma map_comp (i:K →+* L) (j:L →+* M) (h:w.comap i = v) (h':u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  continuous_ringHom_ext (continuous_map _ _)
    ((continuous_map j h').comp (continuous_map i h)) (by simp)
lemma map_comp_apply (i:K →+* L) (j:L →+* M) (h:w.comap i = v) (h':u.comap j = w) (x) :
    map (j.comp i) (comap_comp_eq h h') x = map j h' (map i h x) :=
  RingHom.congr_fun (map_comp i j h h') _
lemma map_symm_apply_apply (e:K ≃+* L) (h:w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x:= by
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp
public def mapEquiv (e:K ≃+* L) (h:w.comap e.toRingHom = v) :
    v.Completion ≃+* w.Completion where
  __:= map e.toRingHom h
  invFun:= map e.symm.toRingHom (comap_symm_eq e h)
  left_inv:= map_symm_apply_apply e h
  right_inv:= map_symm_apply_apply e.symm (comap_symm_eq e h)
lemma mapEquiv_apply (e:K ≃+* L) (h:w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x:= rfl
@[simp] lemma mapEquiv_symm (e:K ≃+* L) (h:w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h):= rfl
public abbrev mapAlgebra (i:K →+* L) (h:w.comap i = v) :
    NormedAlgebra v.Completion w.Completion where
  toAlgebra:= (map i h).toAlgebra
  norm_smul_le x y:= by
    change ‖map i h x * y‖ ≤ _
    rw [norm_mul,norm_map]
lemma mapAlgebra_finite (i:K →+* L) (h:w.comap i = v) :
    letI:= mapAlgebra i h
    FiniteDimensional v.Completion w.Completion:= by
  let:= mapAlgebra i h
  exact FiniteDimensional.of_locallyCompactSpace _
lemma map_commutes_of_dense {F:Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd:DenseRange ((↑):ℚ→ F))
    (i:K →+* L) (h:w.comap i = v) (y:F) :
    map i h (algebraMap F _ y) = algebraMap F _ y:= by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast,map_ratCast,map_ratCast]
lemma map_commutes_real (i:K →+* L) {z:InfinitePlace K} {z':InfinitePlace L}
    (h:(inf z').comap i = inf z) (y:ℝ) :
    map i h (algebraMap ℝ _ y) = algebraMap ℝ _ y :=
  map_commutes_of_dense Rat.denseRange_cast _ _ _
lemma deg_eq_mul_finrank (i:K →+* L) (h:w.comap i = v) :
    letI:= mapAlgebra i h
    w.deg = v.deg * Module.finrank v.Completion w.Completion:= by
  subst v
  cases w with
  | inf z =>
    let v:= inf (z.comap i)
    let:= mapAlgebra (v:= v) (w:= inf z) i rfl
    have:IsScalarTower ℝ v.Completion (inf z).Completion :=
      IsScalarTower.of_algebraMap_eq (fun y =>
        (map_commutes_real (z':= z) (z:= z.comap i) i rfl y).symm)
    change z.mult = (z.comap i).mult * Module.finrank v.Completion (inf z).Completion
    simpa only [v,Infinity.finrank] using
      (Module.finrank_mul_finrank ℝ v.Completion (inf z).Completion).symm
  | fin z =>
    let p:= z.resPrime.val
    have:Fact p.Prime:= ⟨z.resPrime.property⟩
    let y:PPlace L p:= ⟨z,rfl⟩
    let x:= y.comap i
    let:= mapAlgebra (v:= x.place) (w:= y.place) i rfl
    have:IsScalarTower ℚ_[p] x.place.Completion y.place.Completion :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (map_commutes_of_dense (v:= x.place) (w:= y.place)
          (Padic.denseRange_ratCast p) i rfl a).symm)
    change y.val.deg = x.val.deg * Module.finrank x.place.Completion y.place.Completion
    simpa only [PPlace.finrank] using
      (Module.finrank_mul_finrank ℚ_[p] x.place.Completion y.place.Completion).symm
section
variable (K) [Algebra K L]
public abbrev subAlgebra (w:Place L):Algebra K w.Completion :=
  Algebra.compHom _ (algebraMap K L)
omit [NumberField K] in
lemma subAlgebra_tower (w:Place L) :
    letI:= w.subAlgebra K
    IsScalarTower K L w.Completion:= by
  let:= w.subAlgebra K
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
end
lemma mapAlgebra_tower [Algebra K L] [Algebra K w.Completion]
    [IsScalarTower K L w.Completion] (h:w.comap (algebraMap K L) = v) :
    letI:= mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion:= by
  let:= mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)
end Place
namespace PPlace
variable {p:ℕ}
variable {u:PPlace M p} {v:PPlace K p} {w:PPlace L p}
lemma place_injective:Injective (place (K:= K) (p:= p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)
lemma place_comap (i:K →+* L) (w:PPlace L p) :
    (w.comap i).place = w.place.comap i:= rfl
lemma comap_eq_iff (i:K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm
@[simp] lemma comap_id (v:PPlace K p):v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id
lemma comap_comp (j:L →+* M) (i:K →+* L) (u:PPlace M p) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  place_injective (u.place.comap_comp j i)
lemma comap_comp_eq {i:K →+* L} {j:L →+* M}
    (h:w.comap i = v) (h':u.comap j = w):u.comap (j.comp i) = v:= by
  rw [comap_comp,h',h]
lemma comap_symm_eq (e:K ≃+* L) (h:w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))
variable [Fact p.Prime]
public def map (i:K →+* L) (h:w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __:= Place.map i ((comap_eq_iff i).mp h)
  commutes':= Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _
lemma map_apply (i:K →+* L) (h:w.comap i = v) (x) :
    map i h x = Place.map i ((comap_eq_iff i).mp h) x:= rfl
@[simp] lemma map_algebraMap (i:K →+* L) (h:w.comap i = v) (x:K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x
@[simp] lemma norm_map (i:K →+* L) (h:w.comap i = v) (x):‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x
@[simp] lemma map_id (v:PPlace K p) :
    map (RingHom.id K) v.comap_id = AlgHom.id _ _ :=
  v.algHom_ext (by simp)
lemma map_comp (i:K →+* L) (j:L →+* M) (h:w.comap i = v) (h':u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  v.algHom_ext (by simp)
public def mapEquiv (e:K ≃+* L) (h:w.comap e.toRingHom = v) :
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion where
  __:= Place.mapEquiv e ((comap_eq_iff _).mp h)
  commutes':= (map e.toRingHom h).commutes
lemma mapEquiv_apply (e:K ≃+* L) (h:w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x:= rfl
@[simp] lemma mapEquiv_symm (e:K ≃+* L) (h:w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h):= rfl
end PPlace
namespace RootI
open Place
variable (i:RootI K) (j:K →+* L) (w:InfinitePlace L)
lemma equiv_map (x:(inf (w.comap j)).Completion) :
    (i.map j).equiv w (Place.map j (w:= inf w) (v:= inf (w.comap j)) rfl x) =
      i.equiv (w.comap j) x:= by
  refine (inf (w.comap j)).denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((isometry_equiv _ _).continuous.comp (continuous_map _ _))
      (isometry_equiv _ _).continuous
  · intro a
    erw [Place.map_algebraMap j (v:= inf (w.comap j)) (w:= inf w) rfl a]
    exact i.embedding_map_apply j w a
lemma map_equiv_symm (z:ℂ) :
    Place.map j (w:= inf w) (v:= inf (w.comap j)) rfl ((i.equiv (w.comap j)).symm z) =
      ((i.map j).equiv w).symm z :=
  ((i.map j).equiv w).injective (by rw [equiv_map]; simp)
end RootI
end OAT.Arith
end
end
end

-- Arith.Gauge.Minkowski
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
open Filter NumberField
variable {K:Type*} [Field K] [NumberField K]
theorem finrank_pos:(0:ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos
theorem finrank_mul_mean {R:Place K→ ℝ} (hR:Light R) :
    finrank ℚ K * mean R = (∑ w:InfinitePlace K,w.mult * R (.inf w)) +
      ∑ᶠ w:FinPlace K,w.deg * R (.fin w):= by
  have:finrank ℚ K * mean R = ∑ᶠ v:Place K,v.deg * R v:= by
    rw [mean_place,mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight,← mul_assoc,mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))
open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal
private theorem minkowskiBound_le (I:(FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K):= by
  rw [minkowskiBound,volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,ENNReal.coe_toReal,Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add,exp_add,mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _),log_abs]
    linarith [le_abs_self (log (discr K)),abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _
private theorem exp_le_volume (f:InfinitePlace K→ ℝ) :
    exp (∑ w,w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal:= by
  rw [convexBodyLT_volume,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow,Real.coe_toNNReal _ (exp_pos _).le,exp_sum,exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)
theorem exists_small_scalar {R:Place K→ ℝ} (hR:Light R)
    (hf:∀ v:Place K,¬ v.IsInf→ ∃ a:K,v.abv a = exp (R v))
    (hm:|log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a:K,a ≠ 0 ∧ ∀ v,v.abv a ≤ exp (R v):= by
  obtain ⟨I,hI,hlog⟩:= FinPlace.exists_fracIdeal (R:= fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h:(minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal:= by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog,finsum_neg_distrib]
    have hpos:= finrank_pos (K:= K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x,hx,hx0,hx'⟩:= exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x,hx0,?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w
variable (K) in
theorem exists_basis_spanLoss :
    ∃ b:Basis (Fin (finrank ℚ K)) ℚ K,(∀ i,IsIntegral ℤ (b i)) ∧
      ∀ w:InfinitePlace K,(∑ i,w (b i)) ≤ exp (spanLoss K + 1):= by
  have h:= lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_,b,hb,h'⟩,ht⟩ => ⟨b,hb,fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e:= (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b:= (integralBasis K).reindex e
  obtain ⟨c,hc⟩:= exists_exp_upper (fun w:InfinitePlace K => ∑ i,w (b i))
  refine ⟨max 0 c,le_max_left ..,b,fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply ..,integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop
theorem weak_approx_inf (c:InfinitePlace K→ K) (r:InfinitePlace K→ ℝ)
    (hr:∀ w,0 < r w):∃ x:K,∀ w:InfinitePlace K,w (x - c w) < r w:= by
  obtain ⟨x,hx⟩:= Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε:= r) (fun w _ => hr w)
  refine ⟨x,fun w => ?_⟩
  have h:= hx w trivial
  rwa [← map_sub,Place.norm_algebraMap] at h
private theorem floor_shift (q:ℚ) {t:ℝ} (ht:1 ≤ t) (n:Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n:ℤ):ℚ) - q‖ ≤ t:= by
  change |((_:ℚ):ℝ)| ≤ _
  push_cast
  have hl:(⌊q⌋:ℝ) ≤ q:= by exact_mod_cast Int.floor_le q
  have hu:(q:ℝ) < ⌊q⌋ + 1:= by exact_mod_cast Int.lt_floor_add_one q
  have hn:(n:ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem many_integral_near_inf (c:InfinitePlace K→ K) {t:ℝ} (ht:0 ≤ t) :
    ∃ s:Finset K,exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s,IsIntegral ℤ x ∧ ∀ w:InfinitePlace K,w (x - c w) ≤ exp (t + spanLoss K + 2):= by
  obtain ⟨b,hb,hw⟩:= exists_basis_spanLoss K
  obtain ⟨y,hy⟩:= weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid:= Fin (finrank ℚ K)→ Fin (⌊exp t⌋₊+1)
  let z (n:Grid) (i):ℤ:= ⌊b.repr y i⌋ + (n i)
  let x (n:Grid):= ∑ i,(z n i:ℚ) • b i
  have repr (n:Grid) (i):b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj:Function.Injective x:= by
    intro n m e
    funext i
    have:(z n i:ℚ) = z m i:= by rw [← repr,e,repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n,_,rfl⟩:= Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def,Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h:w (x n - y) ≤ exp (t + (spanLoss K + 1)):= by
    rw [exp_add,← b.sum_repr (x n - y)]
    refine le_trans (b:= ∑ i,w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def,map_mul,InfinitePlace.map_ratCast,map_sub,Finsupp.sub_apply,repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring,exp_add]
  refine le_trans (b:= w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1:= one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1
theorem cover_fin {R:Place K→ ℝ} (hR:Light R)
    (c:Place K→ K) (hc:∀ᶠ v:Place K in cofinite,v.abv (c v) ≤ 1) :
    ∃ x:K,∀ v,¬ v.IsInf→ v.abv (x - c v) ≤ exp (R v):= by
  have hc':∀ᶠ w:FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1:= by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x,hx⟩:= FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x,?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub,Place.norm_algebraMap] using hx w
theorem cover_many {R:Place K→ ℝ} (hR:Light R)
    (hf:∀ v:Place K,¬ v.IsInf→ ∃ a:K,v.abv a = exp (R v))
    (c:Place K→ K) (hc:∀ᶠ v:Place K in cofinite,v.abv (c v) ≤ 1)
    {t:ℝ} (ht:0 ≤ t) (hm:t + fieldLoss K - 50 ≤ mean R) :
    ∃ s:Finset K,exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s,∀ v,v.abv (x - c v) ≤ exp (R v):= by
  let C:= t + spanLoss K + 2
  have h:= hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a,ha0,ha⟩:= exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv,sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y,hy⟩:= cover_fin hR c hc
  obtain ⟨s,hcard,hs⟩:= many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj:Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z),by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z,hz,rfl⟩:= Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b:K):y + a*z - b = a * (z - (b-y)/a):= by
      rw [mul_sub,mul_div_cancel₀ _ ha0]; abel
    rw [he,map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,sub_add_cancel]
  | .fin w =>
    have hw:¬ (Place.fin w).IsInf:= by simp
    rw [arch_eq_zero hw,sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha
theorem cover_ne {R:Place K→ ℝ} (hR:Light R)
    (hf:∀ v:Place K,¬ v.IsInf→ ∃ a:K,v.abv a = exp (R v))
    (hm:fieldLoss K - 50 ≤ mean R)
    (c:Place K→ K) (hc:∀ᶠ v:Place K in cofinite,v.abv (c v) ≤ 1)
    (y:K) :
    ∃ a:K,a ≠ y ∧ ∀ v,v.abv (a - c v) ≤ exp (R v):= by
  obtain ⟨s,hcard,hs⟩:= cover_many hR hf c hc le_rfl (by rwa [zero_add])
  rw [mul_zero,exp_zero,Nat.one_lt_cast] at hcard
  obtain ⟨x,hx,z,hz,hxz⟩:= Finset.one_lt_card.mp hcard
  rcases eq_or_ne x y with rfl | h
  · exact ⟨z,hxz.symm,hs z hz⟩
  · exact ⟨x,h,hs x hx⟩
theorem ScalarCover.assemblyStep:ScalarCover where
  cover hR hf hm c hc:= cover_ne hR hf (by linarith) c
    ((show ∀ᶠ v in cofinite,c v = 0 from hc).mono (fun v hv => by simp [hv])) _
theorem finite_box {R:Place K→ ℝ} (hR:Light R) :
    {x:K | ∀ v,v.abv x ≤ exp (R v)}.Finite:= by
  have hf:Function.HasFiniteSupport (fun v:FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a,ha,ha0⟩:= Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C,hC⟩:= exists_exp_upper
    (fun w:InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_),fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,neg_add_cancel,exp_zero]
  · rw [map_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))
variable {V:Type*}
variable {g:Place K→ V→ ℝ} {E:Place K→ ℝ}
theorem ball_mono:Monotone (ball g) :=
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))
theorem Rounds.mean_nonneg (h:Rounds g E):0 ≤ mean E :=
  hasMean_zero.le h.light.hasMean h.nonneg
variable [AddCommGroup V] [Module K V]
theorem Good.zero_mem_ball (hg:Good g) (t):(0:V) ∈ ball g t :=
  fun v => (hg.map_zero v).trans_le (exp_pos _).le
theorem Good.height_le_of_mem (hg:Good g) {x:V} {t:ℝ}
    (hx:x ∈ ball g t) (hne:x ≠ 0):height g x ≤ t :=
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)
theorem Good.finite [FiniteDimensional K V] (hg:Good g) (t:ℝ) :
    (ball g t).Finite:= by
  let b:= Module.finBasis K V
  obtain ⟨E,hE,hl⟩:= hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)
theorem Good.card_pos [FiniteDimensional K V] (hg:Good g) (t:ℝ) :
    (0:ℝ) < (ball g t).ncard :=
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_,hg.zero_mem_ball _⟩)
public def baseLoss (E:Place K→ ℝ):ℝ:= fieldLoss K + mean E - 40
theorem Good.cover_smul (hg:Good g) (hE:Rounds g E) {x:V} (hx:x ≠ 0)
    {t:ℝ} (ht:height g x + baseLoss E ≤ t)
    (c:Place K→ K) (hc:Function.HasFiniteSupport c) :
    ∃ s:Finset K,exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s,∀ v,g v ((a - c v) • x) ≤ exp (arch v (t - 1)):= by
  have h (v):∃ r,log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf→ ∃ a,v.abv a = exp r):= by
    by_cases hv:v.IsInf
    · exact ⟨_,le_rfl,le_add_of_nonneg_right (hE.nonneg v),fun hf => absurd hv hf⟩
    obtain ⟨a,ha,ha'⟩:= hE.up v hv x
    have ha0:= (hg.pos v hx).trans_le ha
    exact ⟨_,log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha',fun _ => ⟨a,(exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr:Light r:= by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually,hE.light.eventually] with v h₁ h₂
    linarith [rl v,ru v]
  have hR:= (hasMean_arch (t - 1)).sub hr.hasMean
  have hr':= hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s,hcard,hs⟩:= cover_many hR.light
    (fun v hv => by
      obtain ⟨a,ha⟩:= rf v hv
      exact ⟨a⁻¹,by rw [map_inv₀,ha,arch_eq_zero hv,zero_sub,exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite,c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq,baseLoss]; linarith)
  refine ⟨s,hcard,fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add,sub_add_cancel]
theorem Good.represent (hg:Good g) (hE:Rounds g E) (x:V) :
    ∃ a:K,a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E):= by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1,one_ne_zero,by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s,hcard,hs⟩:= hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left,sub_self,mul_zero,exp_zero,Nat.one_lt_cast] at hcard
  obtain ⟨a,ha,hne⟩:= (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a,hne,ball_mono (a:= height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v
theorem Good.discrete [FiniteDimensional K V] (hg:Good g) :
    DiscreteCost K Set.univ (height g) where
  span:= Submodule.span_univ
  finite t:= by
    obtain ⟨E,hE⟩:= hg.exists_rounds
    refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
    rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    obtain ⟨a,ha,ha'⟩:= hg.represent hE x
    exact ⟨_,ball_mono (by gcongr) ha',hg.height_smul ha x⟩
theorem exists_step_gap (w:FinPlace K) {r:ℝ} (hr:0 < r) :
    ∃ t:ℝ,r < t ∧ ∀ a,w.abv a < t→ w.abv a ≤ r:= by
  obtain ⟨i,hl,hu⟩:= exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_,hu,fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0,zpow_lt_zpow_iff_right₀ w.one_lt_step,Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl
omit [NumberField K] in
theorem sub_of_mkQ_eq {x y z:V} (e:(K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a:K,a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply,map_sub,e,sub_self]))
theorem IsGauge.lift_eq_of_nonarch {x:V} {v:Place K} {f:V→ ℝ} (hf:IsGauge v f)
    (hv:¬ v.IsInf) (hx:x ≠ 0) (y:V ⧸ (K ∙ x)) :
    ∃ z,(K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y:= by
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp:= (K ∙ x).mkQ_surjective
    have hq:= hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0,by rw [map_zero],by rw [hf.map_zero,hq.map_zero]⟩
    have hx':= hf.pos hx
    obtain ⟨t,ht,h⟩:= exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z,e,hzt⟩:= exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z,e,le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u,e',hu⟩:= exists_lift_lt hp hz
    obtain ⟨a,ha⟩:= sub_of_mkQ_eq (e.trans e'.symm)
    have eaz:w.abv a * f x = f z:= by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm,ha,sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle:= (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)
theorem Rounds.quotient_line (hE:Rounds g E) (hg:Good g) {x:V} (hx:x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E where
  light:= hE.light
  nonneg:= hE.nonneg
  up v hv y:= by
    obtain ⟨z,-,e⟩:= (hg.isGauge v).lift_eq_of_nonarch hv hx y
    rw [← e]; exact hE.up v hv z
theorem Good.fiber_many (hg:Good g) (hE:Rounds g E) {x:V} (hx:x ≠ 0)
    {t:ℝ} (ht:height g x + baseLoss E ≤ t) {s r:ℝ} (hr:exp s + exp t ≤ exp r)
    {y:V ⧸ (K ∙ x)} (hy:y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    ∃ u:Finset V,exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u,z ∈ ball g r ∧ (K ∙ x).mkQ z = y:= by
  have hp:= (K ∙ x).mkQ_surjective
  obtain ⟨z,hz⟩:= hp y
  let B (v:Place K):= exp (arch v s) + arch v (exp t / 2)
  have lift (v):∃ w,(K ∙ x).mkQ w = y ∧ g v w ≤ B v:= by
    by_cases hv:IsArch v
    · obtain ⟨w,hw,h⟩:= exists_lift_lt hp (c:= B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w,hw,h.le⟩
    · obtain ⟨w,hw,e⟩:= (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w,hw,e.trans_le ((hy v).trans (by simp [B,arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v,∃ a:K,g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w,hw,h⟩:= lift v
    obtain ⟨a,e⟩:= sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a,by rw [e,add_sub_cancel]; exact h⟩)
  let c (v):= if g v z ≤ B v then 0 else a v
  have hc (v):g v (z + c v • x) ≤ B v:= by
    unfold c; split
    · rwa [zero_smul,add_zero]
    · exact ha v
  have hcf:∀ᶠ v in cofinite,c v = 0:= by
    obtain ⟨F,hF,h⟩:= hg.upper z
    filter_upwards [hF.eventually,(light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact if_pos ((h v).trans (by simp [B,h1,h2,h3]))
  obtain ⟨u,hcard,hu⟩:= hg.cover_smul hE hx ht c hcf
  have inj:Function.Injective (fun b:K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x),by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le,?_⟩
  intro w hw
  obtain ⟨b,hb,rfl⟩:= Finset.mem_image.mp hw
  refine ⟨fun v => ?_,?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv:IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf:exp (t - 1) ≤ exp t / 2:= by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B,arch_eq hv]
      linarith only [hr,hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B,arch_eq_zero hv]))
  · have:(K ∙ x).mkQ x = 0:= (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add,map_smul,this,smul_zero,add_zero,hz]
private theorem card_lower {X Y:Type*} [DecidableEq Y] {s:Set X} {u:Set Y}
    (hs:s.Finite) (hu:u.Finite) (f:X→ Y) {C:ℝ}
    (h:∀ y ∈ u,∃ w:Finset X,C ≤ w.card ∧ ∀ x ∈ w,x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard:= by
  rw [Set.ncard_eq_toFinset_card s hs,Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset,C:= by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset,({x ∈ hs.toFinset | f x = y}.card:ℝ):= by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w,hw,hw'⟩:= h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1,(hw' x hx).2⟩)))
    _ ≤ _:= by
      rw [← Nat.cast_sum,Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)
public def logCount (g:Place K→ V→ ℝ) (t:ℝ):ℝ :=
  log (ball g t).ncard / finrank ℚ K
variable [FiniteDimensional K V]
theorem Good.logCount_nonneg (hg:Good g) (t:ℝ):0 ≤ logCount g t :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le
theorem Good.logCount_le_iff (hg:Good g) (t r:ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r):= by
  rw [logCount,div_le_iff₀' finrank_pos,log_le_iff_le_exp (hg.card_pos t)]
theorem Good.le_logCount_iff (hg:Good g) (t r:ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard:= by
  rw [logCount,le_div_iff₀' finrank_pos,le_log_iff_exp_le (hg.card_pos t)]
theorem Good.fiber_count (hg:Good g) (hE:Rounds g E) {x:V} (hx:x ≠ 0)
    {t:ℝ} (ht:height g x + baseLoss E ≤ t) {s r:ℝ} (hr:exp s + exp t ≤ exp r) :
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r:= by
  have hq:= hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff,mul_add,exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))
theorem Good.eventually_le_logCount (hg:Good g) (hE:Rounds g E)
    {N:ℝ} (hN:finrank K V ≤ N) :
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)):= by
  induction hr:finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton,← hr,Module.finrank_zero_of_subsingleton,
        Nat.cast_zero,zero_mul,sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x,hx⟩:= exists_ne (0:V)
    have hq:= hg.quotient (K ∙ x).mkQ_surjective
    have hE':= hE.quotient_line hg hx
    have h1:finrank K (K ∙ x) = 1:= finrank_span_singleton hx
    have hn:= (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN':finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih':= ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih',eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z:K ∙ x:= ⟨x,Submodule.mem_span_singleton_self x⟩
    have hc:= hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1,Nat.cast_one,one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr,← hn,Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s:= t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add,exp_add,exp_log (by positivity),exp_log (by positivity),mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN
theorem finrank_span_int {S:Set V} (hS:S.Finite)
    (W:Submodule K V) (h:S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K:= by
  have:Module.IsTorsionFree ℤ V:= Module.IsTorsionFree.trans K
  have:= Module.Finite.span_of_finite ℤ hS
  let b:= Module.finBasis ℤ (Submodule.span ℤ S)
  let f:Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p':= W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf:= b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let:= Module.compHom W (algebraMap ℚ K)
  have:Module.Finite ℚ W:= Module.Finite.trans K _
  rw [mul_comm,Module.finrank_mul_finrank,← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank
theorem Good.finrank_ball (hg:Good g) (t) :
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K:= by
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)
omit [FiniteDimensional K V] in
theorem Good.half (hg:Good g) (t) (x)
    (hx:x ∈ Submodule.span ℤ (ball g t)) (h:x + x ∈ ball g t) :
    x ∈ ball g (t - log 2):= by
  intro v
  by_cases hv:IsArch v
  · have h':= h v
    have h2:abv v 2 = 2:= by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat,w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => simp at hv
    rw [← two_smul K,hg.smul,h2,arch_eq hv] at h'
    rw [arch_eq hv,exp_sub,exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S:AddSubgroup V :=
      { carrier:= {x | g v x ≤ 1}
        zero_mem':= (hg.map_zero v).trans_le zero_le_one
        add_mem':= fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem':= fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv,exp_zero]
    have hs:Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv,exp_zero])
    exact hs hx
public def profile (g:Place K→ V→ ℝ) (t:ℝ):ℝ :=
  ∑ i ∈ Finset.range (finrank K V),max 0 (t - minHeight g i)
theorem Good.bound (hg:Good g) (t) :
    ∀ (Y:Set V),Y.Finite→ (∀ x ∈ Y,∀ y ∈ Y,x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)):= by
  have:Module.IsTorsionFree ℤ V:= Module.IsTorsionFree.trans K
  have hsplit:= Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm,exp_sub,exp_log (by norm_num),mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff,sub_nonneg]
      rw [minHeight,hg.discrete.range_filter,Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul,profile,exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max,exp_zero,add_comm t,add_sub_assoc,exp_add,exp_log (by norm_num)]
omit [FiniteDimensional K V] in
theorem profile_le {s t r:ℝ} (hr:0 ≤ r) (h:s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r:= by
  have e:∑ _ ∈ Finset.range (finrank K V),r = finrank K V * r:= by simp
  rw [profile,profile,← e,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))
theorem Good.logCount_le (hg:Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2:= by
  have hlog:log 2 ≤ 1:= (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s:= t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv:IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv,arch_eq hv,exp_add,exp_log (by norm_num),mul_two]
  · rw [sub_eq_add_neg,arch_eq_zero hv,← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))
theorem Good.le_logCount (hg:Good g) (hE:Rounds g E) (t:ℝ) :
    profile g t ≤ logCount g (t + loss (finrank K V) E):= by
  obtain ⟨b,-,he⟩:= hg.discrete.exists_basis rfl
  have h (i:Fin (finrank K V)):∃ u:Finset K,
      exp (finrank ℚ K * max 0 (t - minHeight g i)) ≤ u.card ∧
      ∀ a ∈ u,a • b i ∈ ball g (t + baseLoss E - 1):= by
    rw [show minHeight g i = _ from (he i).symm]
    rcases le_total t (height g (b i)) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      exact ⟨{0},by simp,by simpa using hg.zero_mem_ball _⟩
    obtain ⟨u,hu,hu'⟩:= hg.cover_smul hE (b.ne_zero i)
      (t:= t + baseLoss E) (by gcongr) _ Function.hasFiniteSupport_zero
    rw [add_sub_right_comm,add_sub_cancel_right] at hu
    rw [max_eq_right (sub_nonneg.mpr hi)]
    exact ⟨u,hu.le,fun a ha v => by simpa using hu' a ha v⟩
  choose u hu hu' using h
  rw [hg.le_logCount_iff,profile,← Fin.sum_univ_eq_sum_range,Finset.mul_sum,exp_sum]
  refine prod_le_card_of_basis (hg.finite _) b (fun _ => (exp_pos _).le) u hu (fun a ha v => ?_)
  refine ((hg.seminorm v).sum_bound' (exp_pos _).le (fun i => hu' i _ (ha i) v)).trans ?_
  rw [← exp_add,exp_le_exp,← arch_add,Fintype.card_fin]
  apply arch_mono
  have hlog:log (finrank K V) ≤ log (finrank K V + 1):= by
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · simp [h]
    exact log_le_log (by positivity) (by simp)
  unfold baseLoss loss
  linarith [log_natCast_nonneg (finrank K V)]
theorem Good.abs_logCount (hg:Good g) (hE:Rounds g E) (t:ℝ) :
    |logCount g t - profile g t| ≤ finrank K V * loss (finrank K V) E:= by
  have hL:2 ≤ loss (finrank K V) E:= by
    unfold loss
    linarith [fieldLoss_ge K,hE.mean_nonneg,log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)]
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  constructor
  · exact (hg.logCount_le t).trans (by gcongr)
  · refine (profile_le (t:= t - loss (finrank K V) E) (zero_le_two.trans hL)
      (by linarith)).trans (add_le_add ?_ le_rfl)
    simpa using hg.le_logCount hE (t - loss (finrank K V) E)
theorem Good.cost_le_sum_min (hg:Good g) :
    cost g ≤ ∑ i ∈ Finset.range (finrank K V),minHeight g i:= by
  obtain ⟨b,-,he⟩:= hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))
theorem Good.sum_minHeight (hg:Good g) (hE:Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V),minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E):= by
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min,?_⟩
  obtain ⟨C,hC⟩:= ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog:= log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t,ht,h⟩:= ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N:= finrank K V + 1) (by simp))).exists
  have h':= h.trans (hg.logCount_le _)
  have he i (hi:i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i,hi,rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile,Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at h'
  have he':baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E:= by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V:ℝ) * he'
theorem MinkowskiLaws.assemblyStep:MinkowskiLaws where
  finite:= Good.finite
  height_le hg:= hg.height_le_of_mem
  represent hg:= hg.represent
  discrete:= Good.discrete
  sum_minHeight hg:= hg.sum_minHeight
  log_count hg:= hg.abs_logCount
end OAT.Arith.Gauge
end
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1.H2 := by
  exact ⟨@OAT.Arith.Gauge.MinkowskiLaws.assemblyStep.{0,0}, @OAT.Arith.Gauge.ScalarCover.assemblyStep.{0}⟩
