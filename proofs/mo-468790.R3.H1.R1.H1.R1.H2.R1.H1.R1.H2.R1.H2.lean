import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Arith.Gauge.Absolute
section
section
noncomputable section
namespace OAT.Arith.Gauge
variable {K:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
public instance:System (Emb K) K where
  abv:= Emb.abv
  IsArch v:= v.base = none
  nonarch:= Emb.isNonarchimedean
  mean:= Emb.mean K
  light:= Emb.light
@[simp] theorem abv_emb (v:Emb K):abv v = v.abv:= rfl
@[simp] theorem isArch_emb (v:Emb K):IsArch v ↔ v.base = none:= Iff.rfl
@[simp] theorem arch_emb (v:Emb K) (c:ℝ):arch v c = v.arch c:= by
  simp [arch,Emb.arch]
theorem mean_emb (f:Emb K→ ℝ):mean f = Emb.mean K f:= rfl
theorem light_emb (f:Emb K→ ℝ):Light f ↔ Emb.light f:= Iff.rfl
end OAT.Arith.Gauge
end
end
end

-- Curves.RCost.DetCost
section
section
noncomputable section
namespace OAT.Curves
namespace RCost
open Arith
public def jetCost {L:Line qbar} (A:Cover L) (c:qbar) (n l:ℕ):ℝ :=
  Gauge.cost (P:= Emb qbar) (fun v (x:A.W n) => Gauge.sup v (A.jets c l x))
public class DetCost:Prop where
  spec (L:Line qbar) (c:qbar) (hc:L.d.eval c ≠ 0) :
    ∃ C:ℝ,1 ≤ C ∧
    ∀ A T:Cover L,A.SplitBy T→ T.Regular →
    ∀ n:ℕ,L.d.natDegree + 1 ≤ n→ n ≤ 4 * (L.d.natDegree + 1) →
    ∀ l:ℕ,n + 1 ≤ l→ l ≤ 4 * (L.d.natDegree + 1) + 2 →
    jetCost A c n l ≤ C * A.deg * Real.log (A.deg + T.deg + 2)
end RCost
end OAT.Curves
end
end
end

-- Arith.Gauge.Pivot
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J:Type*}
public def Pivot (f:V →ₗ[K] (J→ K)) (b:Basis I K V):Prop :=
  ∀ i,∃ j,∀ x,f x j = b.repr x i
variable [Fintype I] [DecidableEq I]
private theorem basis_exchange (b:Basis I K V) (f:V →ₗ[K] (J→ K))
    (i:I) (j:J) (h:f (b i) j ≠ 0) :
    ∃ a:Basis I K V,
      (∀ x,f x j = a.repr x i) ∧
      (∀ k,k ≠ i→ ∀ x,b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k,b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i:= by
  let t (k:I):= (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k:I):= b k - t k • b i
  have ho (k) (hk:k ≠ i) (l):b.repr (A l) k = b.repr (b l) k:= by
    simp [A,Finsupp.single_apply,Ne.symm hk]
  have hd:b.det A = (f (b i) j)⁻¹:= by
    have hm:b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i):= by
      ext k l
      rw [Matrix.updateRow_apply,Basis.toMatrix_apply,Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply,hm,← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one,A,t]
    field_simp; ring
  obtain ⟨a,ha⟩:= exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a,?_,?_,by rw [ha,hd],fun k => by simp [ha,A,t]⟩
  · have he:(LinearMap.proj j).comp f = a.coord i:= by
      apply a.ext
      intro k
      rw [Basis.coord_apply,Basis.repr_self_apply,ha]
      simp [A,t,div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he:b.coord k = a.coord k:= by
      apply a.ext
      intro l
      rw [Basis.coord_apply,Basis.coord_apply,a.repr_self_apply,ha,
        ho _ hk,b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x
variable {f:V →ₗ[K] (J→ K)} {b:Basis I K V}
theorem Pivot.exchange (hb:Pivot f b) {i:I} {j:J} (h:f (b i) j ≠ 0) :
    ∃ a:Basis I K V,Pivot f a ∧
      (∀ x,f x j = a.repr x i) ∧
      (∀ k,k ≠ i→ ∀ x,b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k,b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i:= by
  obtain ⟨a,ha,ho,hm⟩:= basis_exchange b f i j h
  refine ⟨a,fun k => ?_,ha,ho,hm⟩
  by_cases hk:k = i
  · subst k; exact ⟨_,ha⟩
  · obtain ⟨l,hl⟩:= hb k
    exact ⟨l,fun x => (hl x).trans (ho k hk x)⟩
omit [DecidableEq I] in
theorem exists_pivot (b:Basis I K V) (hf:Function.Injective f) :
    ∃ a:Basis I K V,Pivot f a:= by
  suffices ∀ s:Finset I,∃ a:Basis I K V,∀ i ∈ s,∃ j,∀ x,f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b,by simp⟩
  | insert i s hi ih =>
    obtain ⟨b',hb⟩:= ih
    have:∃ j,f (b' i) j ≠ 0:= by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j,h⟩:= this
    obtain ⟨a,ha,ho,-⟩:= basis_exchange b' f i j h
    refine ⟨a,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_,ha⟩
    obtain ⟨l,hl⟩:= hb k hk
    exact ⟨l,fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩
omit [DecidableEq I] in
theorem finite_pivot [Finite J]:Set.Finite {b:Basis I K V | Pivot f b}:= by
  let T:= {b:Basis I K V // Pivot f b}
  choose j hj using (fun b:T => b.property)
  have hin:Function.Injective j:= by
    intro b c h
    have he (x) (i):b.val.repr x i = c.val.repr x i:= by rw [← hj,← hj,h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply,he,c.val.repr_self_apply])
  exact Finite.of_injective _ hin
omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α:AbsoluteValue K ℝ)
    (b:Basis I K V) (hf:Function.Injective f) :
    ∃ a:Basis I K V,Pivot f a ∧ ∀ i j,α (f (a i) j) ≤ 1:= by
  obtain ⟨a,ha,hmin⟩:= Set.exists_min_image _
    (fun a:Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a,ha,fun i j => ?_⟩
  by_cases h:f (a i) j = 0
  · rw [h,map_zero]; exact zero_le_one
  obtain ⟨c,hc,-,-,hd,-⟩:= ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c,hd,map_mul,map_inv₀,← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)
theorem exists_retraction [Finite J] [DecidableEq J] (α:AbsoluteValue K ℝ)
    (f:V →ₗ[K] (J→ K)) (hf:Function.Injective f) :
    ∃ p:(J→ K) →ₗ[K] V,(∀ x,p (f x) = x) ∧
      (∀ j i,α (f (p (Pi.single j 1)) i) ≤ 1) ∧
      (∀ j i,α ((Pi.single j (1:K):J→ K) i - f (p (Pi.single j 1)) i) ≤ 1):= by
  have:= FiniteDimensional.of_injective f hf
  obtain ⟨a,ha,hs⟩:= exists_pivot_small α (Module.finBasis K V) hf
  choose j hj using ha
  have hin:Function.Injective j:= by
    intro i k h
    by_contra hik
    have he:= hj i (a i)
    rw [h,hj,Basis.repr_self_apply,Basis.repr_self_apply,if_neg hik,if_pos rfl] at he
    exact zero_ne_one he
  let p:(J→ K) →ₗ[K] V:= a.equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.proj (φ:= fun _ => K) (j i)))
  have hp x i:a.repr (p x) i = x (j i):= by
    rw [← Basis.equivFun_apply]
    change a.equivFun (a.equivFun.symm (fun k => x (j k))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hr x:p (f x) = x:= a.ext_elem (fun i => by rw [hp,hj])
  refine ⟨p,hr,?_⟩
  rw [← forall_and]
  intro k
  rw [← forall_and]
  intro l
  by_cases h:k ∈ Set.range j
  · obtain ⟨i,rfl⟩:= h
    have he:p (Pi.single (j i) 1) = a i:= by
      apply a.ext_elem
      intro m
      rw [hp,Basis.repr_self_apply]
      by_cases him:i = m
      · simp [him]
      rw [Pi.single_eq_of_ne (hin.ne (Ne.symm him)),if_neg him]
    rw [he]
    refine ⟨hs i l,?_⟩
    by_cases hl:l = j i
    · rw [hl,Pi.single_eq_same,hj,Basis.repr_self_apply,if_pos rfl,sub_self,map_zero]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hl,zero_sub,α.map_neg]
      exact hs ..
  · have he:p (Pi.single k 1) = 0:= by
      apply a.ext_elem
      intro i
      rw [hp,Pi.single_eq_of_ne (show j i ≠ k from fun e => h ⟨i,e⟩)]
      simp
    rw [he,map_zero,Pi.zero_apply,map_zero,sub_zero]
    refine ⟨zero_le_one,?_⟩
    by_cases hl:l = k
    · simp [hl]
    rw [Pi.single_eq_of_ne hl,map_zero]
    exact zero_le_one
omit [DecidableEq I] in
theorem exists_pivot_with {S:Type*} [Finite S]
    (b:Basis I K V) (hf:Function.Injective f)
    (t:S→ J) (ht:Function.Surjective (fun x s => f x (t s))) :
    ∃ a:Basis I K V,Pivot f a ∧ ∀ s,∃ i,∀ x,f x (t s) = a.repr x i:= by
  cases nonempty_fintype S
  suffices ∀ u:Finset S,∃ a:Basis I K V,Pivot f a ∧
      ∀ s ∈ u,∃ i,∀ x,f x (t s) = a.repr x i by simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using exists_pivot b hf
  | insert s u hs ih =>
    obtain ⟨a,ha,ho⟩:= ih
    obtain ⟨x,hx⟩:= ht (Pi.single s 1)
    have:∃ i,a.repr x i ≠ 0 ∧ f (a i) (t s) ≠ 0:= by
      by_contra! hn
      have h:= congrFun hx s
      dsimp only at h
      rw [← a.sum_repr x,map_sum,Finset.sum_apply,Pi.single_eq_same] at h
      exact zero_ne_one ((Finset.sum_eq_zero (by
        intro i _
        rw [map_smul,Pi.smul_apply]
        by_cases he:a.repr x i = 0
        · rw [he,zero_smul]
        · rw [hn i he,smul_zero])).symm.trans h)
    obtain ⟨i,hi,hn⟩:= this
    obtain ⟨a',ha',he,ho',-⟩:= ha.exchange hn
    refine ⟨a',ha',fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨_,he⟩
    obtain ⟨k,hk⟩:= ho r hr
    have ne:k ≠ i:= by
      rintro rfl
      apply hi
      rw [← hk]
      exact (congrFun hx r).trans (Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
    exact ⟨k,fun y => (hk y).trans (ho' k ne y)⟩
omit [Fintype I] [DecidableEq I] in
theorem Pivot.le_test [Finite J] (hb:Pivot f b) (v:P) (x:V) (i) :
    abv v (b.repr x i) ≤ test v f x:= by
  obtain ⟨j,hj⟩:= hb i
  rw [← hj]
  exact Gauge.le_test ..
omit [Fintype I] [DecidableEq I] in
theorem Pivot.injective (hb:Pivot f b):Function.Injective f:= by
  intro x y h
  apply b.ext_elem
  intro i
  obtain ⟨j,hj⟩:= hb i
  rw [← hj,← hj,h]
variable [Finite J]
theorem Pivot.logDet_lower (hb:Pivot f b) (v:P) :
    0 ≤ logDet v (test v f) b + finrank K V * arch v (log (finrank K V)):= by
  have h:= le_logDet_of_repr_const (v:= v) (g:= test v f) b 0
    (fun x i => by rw [exp_zero,one_mul]; exact hb.le_test ..)
  linear_combination h
theorem Pivot.entry_le (hb:Pivot f b) (v:P) (i j) :
    abv v (f (b i) j) ≤
      exp (logDet v (test v f) b + finrank K V * arch v (log (finrank K V))):= by
  by_cases h:f (b i) j = 0
  · rw [h,map_zero]; exact (exp_pos _).le
  obtain ⟨c,hc,-,-,hd,-⟩:= hb.exchange h
  have h':= hc.logDet_lower v
  rw [(isGauge_test v hb.injective).logDet_change b c,hd,map_inv₀,log_inv] at h'
  rw [← log_le_iff_le_exp ((abv v).pos h)]
  linear_combination h'
omit [DecidableEq I] in
theorem exists_pivot_unit (v:P) (b:Basis I K V) (hf:Function.Injective f) :
    ∃ a:Basis I K V,Pivot f a ∧ ∀ i,test v f (a i) ≤ 1:= by
  obtain ⟨a,ha,hs⟩:= exists_pivot_small (abv v) b hf
  exact ⟨a,ha,fun i => test_le zero_le_one (hs i)⟩
omit [DecidableEq I] in
theorem Pivot.exists_height_bound [Laws P] (hb:Pivot f b) :
    ∃ E:P→ ℝ,
      HasMean E (cost (fun v:P => test v f) + finrank K V * log (finrank K V)) ∧
      (∀ v,0 ≤ E v) ∧ ∀ v i j,abv v (f (b i) j) ≤ exp (E v):= by
  exact ⟨_,((good_test hb.injective).hasMean_logDet b).add
    ((hasMean_arch _).const_mul _),hb.logDet_lower,hb.entry_le⟩
theorem cost_test_lower [Laws P] (hf:Function.Injective f) :
    0 ≤ cost (fun v:P => test v f) + finrank K V * log (finrank K V):= by
  have:= FiniteDimensional.of_injective f hf
  obtain ⟨b,hb⟩:= exists_pivot (Module.finBasis K V) hf
  obtain ⟨E,he,h0,-⟩:= hb.exists_height_bound (P:= P)
  exact hasMean_zero.le he h0
theorem tensor_test_le (hf:Function.Injective f) {v:P} {h:W→ ℝ}
    (hh:IsSeminorm v h) (z:V ⊗[K] W) {C:ℝ} (hC:0 ≤ C)
    (hz:∀ j,h (evalLeft ((LinearMap.proj j).comp f) z) ≤ C) :
    tensor v (test v f) h z ≤ exp (arch v (log (finrank K V))) * C:= by
  have:= FiniteDimensional.of_injective f hf
  obtain ⟨a,ha,hs⟩:= exists_pivot_unit v (Module.finBasis K V) hf
  conv_lhs => rw [← sum_evalLeft a z]
  conv_rhs => rw [Module.finrank_eq_card_basis a]
  apply (isSeminorm_tensor ..).sum_bound' hC
  intro i
  refine ((isSeminorm_test v f).tensor_tmul_le hh ..).trans ?_
  obtain ⟨j,hj⟩:= ha i
  rw [← show (LinearMap.proj j).comp f = a.coord i from LinearMap.ext hj]
  exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)
variable {L:Type*} [Finite L]
theorem tensor_test_test_le (hf:Function.Injective f) (g:W →ₗ[K] (L→ K))
    (t:J→ L→ V ⊗[K] W →ₗ[K] K)
    (ht:∀ j k x y,t j k (x ⊗ₜ y) = f x j * g y k)
    (v:P) (z:V ⊗[K] W) {C:ℝ} (hC:0 ≤ C) (hz:∀ j k,abv v (t j k z) ≤ C) :
    tensor v (test v f) (test v g) z ≤ exp (arch v (log (finrank K V))) * C:= by
  refine tensor_test_le hf (isSeminorm_test ..) z hC (fun j => test_le hC fun k => ?_)
  have h (u:V ⊗[K] W):g (evalLeft ((LinearMap.proj j).comp f) u) k = t j k u:= by
    induction u with
    | zero => simp
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx,hy]
  rw [h]
  exact hz ..
theorem le_tensor_test_test (f:V →ₗ[K] (J→ K)) (g:W →ₗ[K] (L→ K))
    (t:V ⊗[K] W →ₗ[K] K) (j:J) (k:L)
    (ht:∀ x y,t (x ⊗ₜ y) = f x j * g y k)
    (v:P) (z:V ⊗[K] W) :
    abv v (t z) ≤ tensor v (test v f) (test v g) z:= by
  refine ((isSeminorm_abv v).comp t).le_tensor (fun x y => ?_) z
  rw [ht,map_mul]
  exact mul_le_mul (le_test ..) (le_test ..) ((abv v).nonneg _) (test_nonneg ..)
end OAT.Arith.Gauge
end
end
end

-- Curves.RCost.LiftKit
section
section
noncomputable section
namespace OAT.Curves
namespace Cover
public class LiftKit:Prop where
  complex {L:Line ℂ} (A:Cover L) {R:ℝ} (hR:1 ≤ R) {z:ℂ} (hz:‖z‖ ≤ R)
      (hd:∀ w,‖w - z‖ < R⁻¹→ L.d.eval w ≠ 0)
      (y:A.Fiber (.id ℂ) z→ ℂ) (hy:∀ p,‖y p‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + 1),
      (∀ p:A.Fiber (.id ℂ) z,p.val x = y p) ∧
      A.spectral (.id ℂ) x ≤
        (64 * (L.d.natDegree + 2:ℝ) * (A.deg + 1) * R) ^
          (64 * (L.d.natDegree + 3)^2)
  finite {k:Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Ω:Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {L:Line k} (A:Cover L) (ι:k →+* Ω)
      {g:ℕ} (hg:A.SplittingBudget g) (hu:‖(g:Ω)‖ = 1)
      {c:k} (hc:‖ι c‖ ≤ 1) (hd:∀ w,‖w - ι c‖ < 1→ L.d.eval₂ ι w ≠ 0)
      (j:ℕ) (y:A.Fiber (.id k) c × Fin j→ k) (hy:∀ i,‖ι (y i)‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + j),A.jets c j x = y ∧ A.spectral ι x ≤ 1
end Cover
end OAT.Curves
end
end
end

-- Curves.RCost.TaylorSplit
section
section
noncomputable section
namespace OAT.Curves
namespace Cover
open scoped Polynomial
open PowerSeries
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {ι:Type}
variable {R:Type} [CommRing R] {σ:k →+* R} {z:R}
variable {I:Type} [Fintype I]
public def fiberTaylor (p:A.Fiber σ z):A.Fiber (C.comp σ) (C z + X) :=
  ⟨A.taylor p.1,by change A.taylor p.1 A.t = _; rw [A.taylor_t,p.2]⟩
namespace IsSplitting
variable {x:I→ A.Fiber σ z} (h:A.IsSplitting x)
include h
variable [Nontrivial R]
theorem taylor:A.IsSplitting (fun i => fiberTaylor (x i)):= by
  classical
  have hz:IsUnit (L.d.eval₂ (C.comp σ) (C z + X)):= by
    rw [isUnit_iff_constantCoeff,Polynomial.hom_eval₂,← RingHom.comp_assoc]
    simpa using h.good
  let b:= (Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
  rw [iff_isUnit_det b hz,isUnit_iff_constantCoeff,RingHom.map_det]
  convert (iff_isUnit_det b h.good).mp h using 2
  ext i j
  exact A.constantCoeff_taylor _ _
end IsSplitting
theorem coe_taylor_map (f:k[X]) :
    (Polynomial.taylor z (f.map σ):R⟦X⟧) = f.eval₂ (C.comp σ) (C z + X):= by
  suffices Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom z).toRingHom.comp
      (Polynomial.mapRingHom σ)) = Polynomial.eval₂RingHom (C.comp σ) (C z + X) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext <;> simp [add_comm]
namespace IsSplitting
variable {x:I→ A.Fiber σ z} (h:A.IsSplitting x)
variable [Nontrivial R]
include h
theorem tracePoly_taylor (F:A.Frame ι)
    {u:A} (hu:u ∈ A.reg) :
    (Polynomial.taylor z ((A.tracePoly u).map σ):R⟦X⟧) =
      ∑ i,A.taylor (x i).1 u:= by
  rw [coe_taylor_map]
  exact h.taylor.eval₂_tracePoly F hu
theorem trace_taylor_poly {u:A} {f:k[X]}
    (hf:algebraMap k[X] L.R f = Algebra.trace L.R A u) :
    (Polynomial.taylor z (f.map σ):R⟦X⟧) =
      ∑ i,A.taylor (x i).1 u:= by
  have:= h.taylor.trace u
  rw [← hf,L.sol_poly,L.eval_t,← coe_taylor_map] at this
  exact this
theorem coordPoly_taylor (F:A.Frame ι)
    {u:A} (hu:u ∈ A.reg) (j:ι) :
    (Polynomial.taylor z ((F.coordPoly j u).map σ):R⟦X⟧) =
      ∑ i,A.taylor (x i).1 u * A.taylor (x i).1 (A.traceDual F.toBasis j):= by
  simp_rw [← map_mul]
  apply h.trace_taylor_poly
  rw [A.trace_traceDual,F.algebraMap_coordPoly hu]
end IsSplitting
end Cover
end OAT.Curves
end
end
end

-- Curves.RCost.Wjets
section
section
noncomputable section
namespace OAT.Curves
namespace Cover
open Polynomial Module
variable {k:Type} [Field k] {L:Line k} {A:Cover L}
variable {m n:ℤ} {u:A}
section scalar
variable (A)
public def Wpoly (m n:ℤ) (f:k[X]) (hf:f.natDegree + m ≤ n) :
    A.W m →ₗ[k] A.W n where
  toFun u:= ⟨algebraMap k[X] A f * (u:A),A.W_mono hf <|
    mul_mem_W (A.polynomial_mem_W (fun _ => le_rfl)) u.property⟩
  map_add' _ _:= Subtype.ext (mul_add ..)
  map_smul' _ _:= Subtype.ext (mul_smul_comm ..)
@[simp] theorem Wpoly_val {f:k[X]} (hf:f.natDegree + m ≤ n)
    (u:A.W m) :
    (A.Wpoly m n f hf u:A) = algebraMap k[X] A f * (u:A):= rfl
theorem mul_poly_injective {f:k[X]} (hne:f ≠ 0) :
    Function.Injective ((algebraMap k[X] A f) * ·):= by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A]
  simp_rw [← Algebra.smul_def]
  exact smul_right_injective A ((map_ne_zero_iff _ L.injective).mpr hne)
theorem Wpoly_injective {f:k[X]} (hf:f.natDegree + m ≤ n)
    (hne:f ≠ 0) :
    Function.Injective (A.Wpoly m n f hf) :=
  fun _ _ h => Subtype.ext <| A.mul_poly_injective hne (congrArg Subtype.val h)
public def Wshift (c:k) (l:ℕ) (hlt:l + m ≤ n):A.W m →ₗ[k] A.W n :=
  A.Wpoly m n ((X - C c)^l) (by simpa using hlt)
theorem algebraMap_shift (c:k) (l:ℕ) :
    algebraMap k[X] A ((X - C c)^l) =
      (A.t - algebraMap k A c)^l:= by
  rw [map_pow,map_sub,← t_eq,← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
theorem shift_mem (c:k) (l:ℕ) :
    (A.t - algebraMap k A c)^l ∈ A.W l:= by
  rw [← A.algebraMap_shift]
  exact A.polynomial_mem_W (fun _ => by simp)
@[simp] theorem Wshift_val (c:k) (l:ℕ) (hlt:l + m ≤ n)
    (u:A.W m) :
    (A.Wshift c l hlt u:A) = (A.t - algebraMap k A c)^l * (u:A):= by
  rw [Wshift,Wpoly_val,algebraMap_shift]
theorem Wshift_injective (c:k) (l:ℕ) (hlt:l + m ≤ n) :
    Function.Injective (A.Wshift c l hlt) :=
  A.Wpoly_injective _ (pow_ne_zero l (X_sub_C_ne_zero _))
end scalar
public def Wjets (A:Cover L) (m:ℤ) (c:k) (l:ℕ) :
    A.W m →ₗ[k] (A.Fiber (.id k) c × Fin l→ k) :=
  A.jets c l ∘ₗ (A.W m).subtype
theorem Wjets_apply (c:k) (l:ℕ) (x:A.W m) :
    A.Wjets m c l x = A.jets c l x:= rfl
variable {ι:Type} {c:k} {l:ℕ}
theorem jets_shift_zero (c:k) (l:ℕ) (u:A) :
    A.jets c l ((A.t - algebraMap k A c)^l * u) = 0:= by
  ext i
  rw [jets_shift,if_neg (not_le.mpr i.2.isLt)]
  rfl
namespace Frame
variable (F:A.Frame ι) (hs:A.IsSplitting (fun p:A.Fiber (.id k) c => p))
include hs
theorem dvd_coordPoly_of_jets_zero (hu:u ∈ A.reg) (hz:A.jets c l u = 0) (i:ι) :
    (X - C c)^l ∣ F.coordPoly i u:= by
  have hd:PowerSeries.X ^ l ∣ (Polynomial.taylor c (F.coordPoly i u):PowerSeries k):= by
    rw [← Polynomial.map_id (p:= F.coordPoly i u),hs.coordPoly_taylor F hu]
    exact Finset.dvd_sum (fun p _ => dvd_mul_of_dvd_left
      (PowerSeries.X_pow_dvd_iff.mpr ((A.jets_zero_iff ..).mp hz p)) _)
  rw [X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
  simpa [taylor_apply] using PowerSeries.X_pow_dvd_iff.mp hd
include F
theorem jets_zero_iff (hu:u ∈ A.W m) :
    A.jets c l u = 0 ↔
      ∃ v ∈ A.W (m - l),u = (A.t - algebraMap k A c)^l * v:= by
  constructor
  · intro hz
    have:= F.finiteIndex
    let:= Fintype.ofFinite ι
    choose f hf using F.dvd_coordPoly_of_jets_zero hs hu.1 hz
    let v:= ∑ i,f i • F i
    have hv:v ∈ A.reg :=
      A.reg.sum_mem (fun i _ => A.reg.smul_mem (F.mem_reg i) _)
    have h:algebraMap k[X] A ((X - C c)^l) * v = u:= by
      simp only [v,← Algebra.smul_def,Finset.smul_sum,smul_smul,← hf]
      exact F.sum_coordPoly hu.1
    refine ⟨v,?_,(A.algebraMap_shift c l ▸ h.symm)⟩
    have:= (F.mul_mem_W_iff (pow_ne_zero l (X_sub_C_ne_zero c)) hv).mp (h.symm ▸ hu)
    simpa using this
  · rintro ⟨v,_,rfl⟩; exact jets_shift_zero ..
theorem zero_of_jets_zero (hlt:m < l) (hu:u ∈ A.W m) (hz:A.jets c l u = 0) :
    u = 0:= by
  obtain ⟨v,hv,rfl⟩:= (F.jets_zero_iff hs hu).mp hz
  rw [F.W_neg (by omega),Submodule.mem_bot] at hv
  rw [hv,mul_zero]
theorem Wjets_injective (hlt:m < l) :
    Function.Injective (A.Wjets m c l) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    Subtype.ext (F.zero_of_jets_zero hs hlt x.property hx)
theorem ker_Wjets (he:l + n = m) :
    LinearMap.ker (A.Wjets m c l) =
      LinearMap.range (A.Wshift c l he.le):= by
  ext x:1
  rw [LinearMap.mem_ker,Wjets_apply,F.jets_zero_iff hs x.property,
    show m - l = n by omega,LinearMap.mem_range]
  simp only [Subtype.ext_iff,Wshift_val,Subtype.exists]
  simp [eq_comm]
theorem finrank_range_Wjets (m:ℤ) (l:ℕ) :
    finrank k (LinearMap.range (A.Wjets m c l)) + finrank k (A.W (m - l)) =
      finrank k (A.W m):= by
  have:= F.finite_W m
  have:= (A.Wjets m c l).finrank_range_add_finrank_ker
  rwa [F.ker_Wjets hs (n:= m - l) (by omega),
    LinearMap.finrank_range_of_inj (A.Wshift_injective ..)] at this
omit hs in
theorem finrank_add_deg (hlt:∀ i,(F.wt i:ℤ) + l ≤ m + 1) :
    finrank k (A.W (m - l)) + A.deg * l = finrank k (A.W m):= by
  have:= F.finiteIndex
  let:= Fintype.ofFinite ι
  have e:A.deg * l = ∑ _i:ι,l:= by
    simp [deg,finrank_eq_card_basis F.toBasis]
  rw [F.finrank_W,F.finrank_W,e,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize hlt i
  omega
theorem Wjets_surjective (hlt:∀ i,(F.wt i:ℤ) + l ≤ m + 1) :
    Function.Surjective (A.Wjets m c l):= by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,hs.card]
  have:= F.finrank_add_deg hlt
  have:= F.finrank_range_Wjets hs m l
  omega
omit hs in
theorem finrank_W_le (m:ℤ) :
    finrank k (A.W m) ≤ A.deg * (m + 1).toNat:= by
  have:= F.finiteIndex
  let:= Fintype.ofFinite ι
  rw [F.finrank_W,deg,finrank_eq_card_basis F.toBasis]
  simpa using (Finset.sum_le_sum (s:= Finset.univ)
    (fun i _ => show (m - F.wt i + 1).toNat ≤ (m + 1).toNat by omega))
end Frame
end Cover
end OAT.Curves
end
end
end

-- Arith.Gauge.AbsoluteLaws
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι:Type*}
public instance:Laws (Emb K) where
  light_arch c:= by simp only [arch_emb]; exact Emb.light_arch c
  light_log:= Emb.light_log
  light_of_le hg:= Emb.light.mono hg
  light_add hf hg:= Emb.light.add hf hg
  light_mul c _ hf:= Emb.light.const_mul hf c
  mean_arch c:= by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula:= Emb.product_formula
  mean_mono hf hg:= Emb.mean_mono hf hg
  mean_add _ _:= Emb.mean_add ..
  mean_mul _ _ _:= Emb.mean_const_mul ..
lemma log_sup_emb (v:Emb K) (x:ι→ K):log (sup v x) = v.logs x:= rfl
lemma height_sup_emb {x:ι→ K} (hx:(Set.range x).Finite) :
    height (sup (P:= Emb K)) x = projectiveHeight x :=
  Emb.mean_logs hx
lemma height_sup_emb_finite [Finite ι] (x:ι→ K) :
    height (sup (P:= Emb K)) x = projectiveHeight x :=
  height_sup_emb (Set.finite_range _)
lemma height_test_emb [Finite ι] {V:Type*} [AddCommGroup V] [Module K V]
    (f:V →ₗ[K] (ι→ K)) (x:V) :
    height (fun v:Emb K => test v f) x = projectiveHeight (f x) :=
  height_sup_emb_finite _
lemma height_affine_emb {x:ι→ K} (hx:(Set.range x).Finite) :
    height (sup (P:= Emb K)) (fun o => Option.elim o 1 x) = affineHeight x :=
  Emb.mean_logsAff hx
end OAT.Arith.Gauge
end
end
end

-- Curves.RCost.LocalJet
section
section
noncomputable section
namespace OAT.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {c:k}
public abbrev D (L:Line k):= L.d.natDegree + 1
public abbrev Sheet (A:Cover L) (c:k):= A.Fiber (.id k) c
public abbrev J (A:Cover L) (c:k) (l:ℕ):= Sheet A c × Fin l
public abbrev Ordinary (A:Cover L) (c:k) :=
  A.IsSplitting (fun p:Sheet A c => p)
theorem D_pos (L:Line k):0 < D L:= Nat.succ_pos _
public def Framed (A:Cover L):Prop :=
  ∃ F:A.Frame (Fin A.deg),(∀ i,F.wt i ≤ D L) ∧
    ∀ i,L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i:ℤ))
public def jet (p:Sheet A c) (i:ℕ):A →ₗ[k] k where
  toFun f:= coeff i (A.taylor p.val f)
  map_add' _ _:= by simp
  map_smul' _ _:= by simp [taylor_smul]
theorem jet_apply (p:Sheet A c) (i:ℕ) (f:A) :
    jet p i f = coeff i (A.taylor p.val f):= rfl
theorem jet_shift (p:Sheet A c) (i j:ℕ) (f:A) :
    jet p i ((A.t - algebraMap k A c)^j * f) =
      if j ≤ i then jet p (i-j) f else 0:= by
  simp only [jet_apply,map_mul,map_pow,A.fiber_taylor_sub,coeff_X_pow_mul']
public def tail (c:k) (l j:ℕ) (f:A):J A c l→ k :=
  fun i => jet i.1 (j + i.2.val) f
public structure Witness (g:A):Prop where
  clear:L.d • g ∈ A.W (D L)
  test {f:A} {n:ℤ} (hf:f ∈ A.W n) :
    Algebra.trace L.R A (f * g) ∈ L.Bdd n
section Formula
variable {ι:Type} [Fintype ι] (F:A.Frame ι) (r:ι→ k[X])
theorem witness_sum (hd:∀ i,
      L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i:ℤ)))
    (hr:∀ i,(r i).natDegree ≤ F.wt i) :
    Witness (∑ i,r i • A.traceDual F.toBasis i) where
  clear:= by
    rw [Finset.smul_sum]
    refine (A.W _).sum_mem (fun i _ => ?_)
    rw [smul_comm,Algebra.smul_def]
    exact A.W_mono (show F.wt i + (D L - (F.wt i:ℤ)) ≤ D L by omega)
      (mul_mem_W (A.polynomial_mem_W (fun _ => by exact_mod_cast hr i)) (hd i))
  test {f n} hf:= by
    rw [Finset.mul_sum,map_sum]
    refine (L.Bdd _).sum_mem (fun i _ => ?_)
    rw [mul_smul_comm,← IsScalarTower.algebraMap_smul (R:= k[X]) L.R,
      map_smul,smul_eq_mul,trace_traceDual]
    exact L.Bdd_mono (show F.wt i + (n - F.wt i) ≤ n by omega)
      (L.mul_mem_Bdd
        (L.algebraMap_mem_Bdd.mpr (fun _ => by exact_mod_cast hr i))
        (F.mem_W_iff.mp hf i))
private theorem reconstruct (hs:Ordinary A c)
    (z:Sheet A c→ k⟦X⟧) (p:Sheet A c) :
    ∑ i,(∑ q:Sheet A c,z q * A.taylor q.1 (F i)) *
      A.taylor p.1 (A.traceDual F.toBasis i) = z p:= by
  classical
  have h (q:Sheet A c) :
      ∑ i,A.taylor q.1 (F i) * A.taylor p.1 (A.traceDual F.toBasis i) =
        if q = p then 1 else 0 :=
    hs.taylor.dot F.toBasis q p
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,h]
  simp
end Formula
theorem witnesses (hs:Ordinary A c) (hF:Framed A)
    {m:ℕ} {z:Sheet A c→ k⟦X⟧}
    (h:∀ f ∈ A.W (m - 1:ℤ),
      coeff m (∑ p,z p * A.taylor p.1 f) = 0) :
    ∃ g:A,Witness g ∧ ∀ p i,i ≤ m→ jet p i g = coeff i (z p):= by
  obtain ⟨F,_,hd⟩:= hF
  let b (i:Fin A.deg):= ∑ p,z p * A.taylor p.1 (F i)
  let r (i:Fin A.deg):= Polynomial.taylor (-c) (trunc (m+1) (b i))
  refine ⟨_,witness_sum F r hd ?_,?_⟩
  · intro i
    rw [Polynomial.natDegree_taylor,Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_trunc]
    split
    · have e:= h _ (A.W_mono (by omega)
        (mul_mem_W (A.shift_mem c (m-n)) (F.mem_W i)))
      simp_rw [map_mul,map_pow,A.fiber_taylor_sub,
        mul_left_comm (z _) (X ^ _),← Finset.mul_sum] at e
      rwa [coeff_X_pow_mul',if_pos (by omega),show m-(m-n) = n by omega] at e
    · rfl
  · intro p j hj
    rw [← reconstruct F hs z p,jet_apply,← sub_eq_zero,← map_sub]
    refine (X_pow_dvd_iff (n:= m+1)).mp ?_ j (by omega)
    rw [map_sum,← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def,map_mul,← sub_mul,fiber_taylor_poly]
    apply dvd_mul_of_dvd_left
    change X ^ (m+1) ∣ (Polynomial.taylor c (r i):k⟦X⟧) - b i
    refine X_pow_dvd_iff.mpr (fun k hk => ?_)
    simp [r,Polynomial.taylor_taylor,coeff_trunc,hk]
theorem Witness.zero_coeff (hs:Ordinary A c) {g:A} (hg:Witness g)
    {f:A} {n:ℕ} (hf:f ∈ A.W (n - 1:ℤ)) :
    coeff n (∑ p:Sheet A c,A.taylor p.1 f * A.taylor p.1 g) = 0:= by
  obtain ⟨r,hr,e⟩:= L.mem_Bdd.mp (hg.test hf)
  simp_rw [← map_mul]
  rw [← hs.trace_taylor_poly e,Polynomial.map_id,Polynomial.coeff_coe]
  by_cases hz:r = 0
  · simp [hz]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  specialize hr hz
  omega
public def row (c:k) (m:ℕ) (g:A):J A c (m+1)→ k :=
  fun i => jet i.1 (m-i.2.val) g
private theorem coeff_mul_split (f g:k⟦X⟧) (m j:ℕ) :
    coeff (j+m) (f*g) =
      (∑ i:Fin j,coeff (j+m-i.val) g * coeff i.val f) +
        (∑ i:Fin (m+1),coeff (m-i.val) g * coeff (j+i.val) f):= by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (j+m).succ = j+(m+1) from rfl,Finset.sum_range_add _ j (m+1),← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm,show ∀ i,j+m-(j+i) = m-i by omega]
theorem Witness.pair (hs:Ordinary A c) {g:A} (hg:Witness g)
    {m j:ℕ} {f:A} (hf:f ∈ A.W (m - 1 + (j:ℤ))) :
    row c m g ⬝ᵥ tail c (m+1) j f =
      -∑ i:J A c j,jet i.1 (j + m - i.2.val) g * A.jets c j f i:= by
  have h:= hg.zero_coeff hs (n:= j + m)
    (A.W_mono (by omega) hf)
  simp_rw [map_sum,coeff_mul_split,Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero,add_comm,dotProduct,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact h
theorem witness_row (hs:Ordinary A c) (hF:Framed A)
    {m:ℕ} (r:J A c (m+1)→ k)
    (h:∀ f ∈ A.W (m - 1:ℤ),r ⬝ᵥ A.jets c (m+1) f = 0) :
    ∃ g:A,Witness g ∧ row c m g = r:= by
  let z (p:Sheet A c) :=
    mk (fun n => r (p,⟨m-n,by omega⟩))
  have hz (p:Sheet A c) (i:Fin (m+1)) :
      coeff (m-i.val) (z p) = r (p,i):= by
    rw [coeff_mk]
    congr
    omega
  obtain ⟨g,hg,e⟩:= witnesses hs hF (m:= m) (z:= z) (by
    intro f hf
    rw [map_sum,← h f hf,dotProduct,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm]
    simpa [hz,jets_apply] using coeff_mul_split (A.taylor p.1 f) (z p) m 0)
  refine ⟨g,hg,?_⟩
  funext ⟨p,i⟩
  exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)
end RCost
end OAT.Curves
namespace OAT.Curves
namespace RCost
open Cover PowerSeries
variable {k:Type} [Field k]
public structure Carry (α:AbsoluteValue k ℝ) (N:ℕ) (r:ℝ):Prop where
  one:1 ≤ r
  size:IsNonarchimedean α ∨ (N:ℝ) ≤ r
variable {α:AbsoluteValue k ℝ} {N:ℕ} {r M:ℝ}
namespace Carry
variable (h:Carry α N r)
include h
theorem nonneg:0 ≤ r:= zero_le_one.trans h.one
theorem mono {N':ℕ} {r':ℝ} (hN:N' ≤ N) (hr:r ≤ r') :
    Carry α N' r' :=
  ⟨h.one.trans hr,h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩
theorem sum {ι:Type*} {s:Finset ι} {f:ι→ k} (hs:s.card ≤ N)
    (hM:0 ≤ M) (hf:∀ i ∈ s,α (f i) ≤ M) :
    α (∑ i ∈ s,f i) ≤ r*M:= by
  rcases h.size with hv | hN
  · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
    rcases Finset.eq_empty_or_nonempty s with rfl | ht
    · simpa using hM
    exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
  · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM
theorem add {x y:k} (hN:2 ≤ N) (hx:α x ≤ M) (hy:α y ≤ M) :
    α (x + y) ≤ r*M:= by
  simpa using h.sum (f:= ![x,y]) (s:= Finset.univ) (by simpa using hN)
    ((α.nonneg _).trans hx) (by intro i _; fin_cases i <;> assumption)
theorem sub {x y:k} (hN:2 ≤ N) (hx:α x ≤ M) (hy:α y ≤ M) :
    α (x - y) ≤ r*M:= by
  rw [sub_eq_add_neg]
  exact h.add hN hx (by rwa [α.map_neg])
end Carry
public def ShortPS (α:AbsoluteValue k ℝ) (l:ℕ) (f:k⟦X⟧) (M:ℝ):Prop :=
  ∀ i,i < l→ α (coeff i f) ≤ M
variable {l:ℕ}
namespace ShortPS
theorem mono {l':ℕ} {M':ℝ} {f:k⟦X⟧} (hf:ShortPS α l f M)
    (hl:l' ≤ l) (hM:M ≤ M'):ShortPS α l' f M' :=
  fun i hi => (hf i (hi.trans_le hl)).trans hM
theorem one:ShortPS α l 1 1:= by
  intro i hi
  rw [coeff_one]
  split <;> simp
theorem mul {f g:k⟦X⟧} {m:ℝ}
    (hf:ShortPS α l f m) (hg:ShortPS α l g M) (h:Carry α N r) (hl:l ≤ N) :
    ShortPS α l (f*g) (r*(m*M)):= by
  intro i hi
  have hm:= (α.nonneg _).trans (hf i hi)
  have hM:= (α.nonneg _).trans (hg i hi)
  rw [coeff_mul]
  apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
  rintro ⟨a,b⟩ hab
  have:a+b = i:= by simpa using hab
  rw [map_mul]
  exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm
end ShortPS
variable {L:Line k} {A:Cover L} {c:k} {f:A}
public def ShortJet (α:AbsoluteValue k ℝ) (c:k) (l:ℕ) (f:A) (M:ℝ):Prop :=
  ∀ p:Sheet A c,∀ i,i < l→ α (jet p i f) ≤ M
namespace ShortJet
theorem mono {l':ℕ} {M':ℝ} (hf:ShortJet α c l f M)
    (hl:l' ≤ l) (hM:M ≤ M'):ShortJet α c l' f M' :=
  fun p i hi => (hf p i (hi.trans_le hl)).trans hM
theorem jets (hf:ShortJet α c l f M) (i:J A c l) :
    α (A.jets c l f i) ≤ M :=
  hf i.1 _ i.2.isLt
theorem of_jets (hf:∀ i,α (A.jets c l f i) ≤ M):ShortJet α c l f M :=
  fun p i hi => hf (p,⟨i,hi⟩)
theorem of_row {m:ℕ} (hf:∀ i,α (row c m f i) ≤ M):ShortJet α c (m+1) f M:= by
  intro p i hi
  rw [← show m - (m-i) = i by omega]
  exact hf (p,⟨m-i,by omega⟩)
theorem ps (hf:ShortJet α c l f M) (p:Sheet A c) :
    ShortPS α l (A.taylor p.1 f) M :=
  hf p
theorem shift {l':ℕ} (hf:ShortJet α c l f M) (hM:0 ≤ M) (j:ℕ)
    (hl:l' ≤ j + l) :
    ShortJet α c l' ((A.t - algebraMap k A c)^j * f) M:= by
  intro p i hi
  rw [jet_shift]
  split
  · exact hf p _ (by omega)
  · simpa
theorem of_shift {l':ℕ} {j:ℕ}
    (hf:ShortJet α c l ((A.t - algebraMap k A c)^j * f) M)
    (hl:j + l' ≤ l):ShortJet α c l' f M:= by
  intro p i hi
  simpa [jet_shift] using hf p (i+j) (by omega)
end ShortJet
public def boundary (L:Line k) (c a:k):k⟦X⟧ :=
  C a * (Polynomial.taylor c L.d:k⟦X⟧)
theorem taylor_boundary (p:Sheet A c) (a:k) (f:A) :
    A.taylor p.1 (a • L.d • f) = boundary L c a * A.taylor p.1 f:= by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,
    taylor_algebraMap,fiber_taylor_poly,RingHom.id_apply,← mul_assoc]
  rfl
public structure Boundary (α:AbsoluteValue k ℝ) (L:Line k) (c a:k) (l:ℕ)
    (r:ℝ):Prop where
  unit:IsUnit (boundary L c a)
  short:ShortPS α l (boundary L c a) r
  inv:ShortPS α l (boundary L c a)⁻¹ r
namespace Boundary
variable {a:k} (hb:Boundary α L c a l r)
include hb
theorem mono {l':ℕ} {r':ℝ} (hl:l' ≤ l) (hr:r ≤ r') :
    Boundary α L c a l' r' :=
  ⟨hb.unit,hb.short.mono hl hr,hb.inv.mono hl hr⟩
theorem forward (h:Carry α N r) (hl:l ≤ N) (hf:ShortJet α c l f M) :
    ShortJet α c l (a • L.d • f) (r*(r*M)):= by
  intro p i hi
  rw [jet_apply,taylor_boundary]
  exact hb.short.mul (hf.ps p) h hl i hi
theorem backward (h:Carry α N r) (hl:l ≤ N) (hf:ShortJet α c l (a • L.d • f) M) :
    ShortJet α c l f (r*(r*M)):= by
  intro p i hi
  have:= hb.inv.mul (hf.ps p) h hl i hi
  rwa [taylor_boundary,← mul_assoc,PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
    one_mul] at this
end Boundary
public structure Local (α:AbsoluteValue k ℝ) (A:Cover L) (c:k)
    (l:ℕ) (r:ℝ):Prop where
  ord:Ordinary A c
  frame:Framed A
  carry:Carry α (l*(A.deg+1)) r
  boundary:∃ a,Boundary α L c a l r
  grow {n:ℕ} (hn:n < l) {f:A} (hf:f ∈ A.W n) {M:ℝ}
    (hM:0 ≤ M) (hs:ShortJet α c (n+1) f M) :
    ShortJet α c l f (r*M)
namespace Local
variable (h:Local α A c l r)
include h
theorem one:1 ≤ r:= h.carry.one
theorem nonneg:0 ≤ r:= h.carry.nonneg
theorem carry_l:Carry α l r :=
  h.carry.mono (by rw [Nat.mul_add,Nat.mul_one]; omega) le_rfl
theorem carry_j {j:ℕ} (hj:j ≤ l) :
    Carry α (Fintype.card (J A c j)) r:= by
  refine h.carry.mono ?_ le_rfl
  rw [Fintype.card_prod,Fintype.card_fin,h.ord.card,Nat.mul_comm]
  exact Nat.mul_le_mul hj (by omega)
theorem witness (hl:D L < l) {g:A} (hg:Witness g) (hM:0 ≤ M)
    (hs:ShortJet α c (D L + 1) g M) :
    ShortJet α c l g (r^5*M):= by
  obtain ⟨a,hb⟩:= h.boundary
  have:= (hb.mono hl le_rfl).forward h.carry_l hl hs
  have hr:= h.nonneg
  have:= h.grow hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
  exact (hb.backward h.carry_l le_rfl this).mono le_rfl (by apply le_of_eq; ring)
theorem dual_tail {m j:ℕ} (hm:D L ≤ m) (hl:j + m < l)
    (hf:f ∈ A.W (m - 1 + (j:ℤ))) (hM:0 ≤ M) (hs:ShortJet α c j f M)
    {t:J A c (m+1)→ k}
    (ht:∀ x ∈ A.W (m-1:ℤ),t ⬝ᵥ A.jets c (m+1) x = 0)
    (hb:∀ i,α (t i) ≤ 1) :
    α (t ⬝ᵥ tail c (m+1) j f) ≤ r^6*M:= by
  obtain ⟨g,hg,rfl⟩:= witness_row h.ord h.frame t ht
  have hgs:ShortJet α c l g (r^5):= by
    simpa only [mul_one] using h.witness (by omega) hg zero_le_one
      ((ShortJet.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
  rw [hg.pair h.ord hf,α.map_neg,show r^6*M = r*(r^5*M) by ring]
  have hr:= h.nonneg
  refine (h.carry_j (j:= j) (by omega)).sum (by simp) (by positivity)
    (fun i _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hgs _ _ (by omega)) (hs.jets i) (α.nonneg _) (by positivity)
end Local
end RCost
end OAT.Curves
namespace OAT.Curves
namespace RCost
open PowerSeries
open scoped Polynomial
variable {k:Type} [Field k] {α:AbsoluteValue k ℝ} {l:ℕ} {r:ℝ}
private theorem geometric_coeff (a:k) (n:ℕ) :
    coeff n (1 - C a * X)⁻¹ = a^n:= by
  induction n with
  | zero => simp
  | succ n ih =>
    have h:= congrArg (coeff (n+1))
      (PowerSeries.mul_inv_cancel (1 - C a * X) (by simp)).symm
    rw [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,ih] at h
    rw [pow_succ',← sub_eq_zero,← h]
    simp [coeff_one]
private theorem geometric_short (hr:1 ≤ r) (a:k) (ha:α a ≤ r) :
    ShortPS α l (1 - C a * X) (r ^ l) ∧
      ShortPS α l (1 - C a * X)⁻¹ (r ^ l):= by
  constructor
  · intro i hi
    rw [map_sub,coeff_one,coeff_C_mul,coeff_X]
    have h:1 ≤ r^l:= one_le_pow₀ hr
    have h':= ha.trans (le_self_pow₀ hr (by omega:l ≠ 0))
    rcases i with _|_|i
    · simpa
    · simpa [α.map_neg]
    · simpa using zero_le_one.trans h
  · intro i hi
    rw [geometric_coeff,map_pow]
    exact (pow_le_pow_left₀ (α.nonneg _) ha _).trans (pow_le_pow_right₀ hr hi.le)
private def normPoly (c:k) (p:k[X]):k⟦X⟧ :=
  C (p.eval c)⁻¹ * (Polynomial.taylor c p:k⟦X⟧)
private theorem normPoly_mul (c:k) (p q:k[X]) :
    normPoly c (p*q) = normPoly c p * normPoly c q:= by
  simp [normPoly,Polynomial.taylor_mul]
  ring
private theorem normPoly_of_constant (c:k) {p:k[X]} (hp:p.natDegree = 0)
    (hne:p.eval c ≠ 0):normPoly c p = 1:= by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at hne ⊢
  simp only [Polynomial.eval_C] at hne
  simp [normPoly,← map_mul,hne]
private theorem normPoly_linear (c a:k) (hne:a - c ≠ 0) :
    normPoly c (Polynomial.X - Polynomial.C a) = 1 - C (a - c)⁻¹ * X:= by
  have h:C (a - c)⁻¹ * (C a - C c) = 1:= by
    rw [← map_sub,← map_mul,inv_mul_cancel₀ hne,map_one]
  simp [normPoly]
  rw [← neg_sub a c,inv_neg,map_neg]
  linear_combination h
private theorem normPoly_short [IsAlgClosed k] (h:Carry α l r)
    (c:k) (p:k[X]) (hd:∀ a,α (a - c) < r⁻¹→ p.eval a ≠ 0) :
    ShortPS α l (normPoly c p) (r ^ ((l+1)*p.natDegree)) ∧
      ShortPS α l (normPoly c p)⁻¹ (r ^ ((l+1)*p.natDegree)):= by
  have hr:0 < r:= zero_lt_one.trans_le h.one
  generalize he:p.natDegree = n
  induction n generalizing p with
  | zero =>
    rw [normPoly_of_constant _ he (hd c (by simpa)),show (1:k⟦X⟧)⁻¹ = 1 by
      simp,
      Nat.mul_zero,pow_zero]
    exact ⟨ShortPS.one,ShortPS.one⟩
  | succ n ih =>
    have hp:p ≠ 0:= by rintro rfl; simp at he
    obtain ⟨a,ha⟩:= IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp,he]
      positivity)
    have hge:r⁻¹ ≤ α (a-c):= not_lt.mp (fun he => hd a he ha)
    have hne:a - c ≠ 0:= by intro e; simp [e] at hge; linarith
    have hle:α (a-c)⁻¹ ≤ r:= by
      rw [map_inv₀]
      simpa using one_div_le_one_div_of_le (by positivity) hge
    obtain ⟨hab,hai⟩:= geometric_short (l:= l) h.one _ hle
    obtain ⟨q,rfl⟩:= Polynomial.dvd_iff_isRoot.mpr ha
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
      Polynomial.natDegree_X_sub_C] at he
    simp_rw [Polynomial.eval_mul] at hd
    obtain ⟨hqb,hqi⟩:= ih q (fun b hb => right_ne_zero_of_mul (hd b hb)) (by omega)
    rw [normPoly_mul,normPoly_linear _ _ hne,PowerSeries.mul_inv_rev,
      Nat.mul_add,Nat.mul_one,pow_add,pow_succ]
    exact ⟨(hab.mul hqb h le_rfl).mono le_rfl (by apply le_of_eq; ring),
      (hqi.mul hai h le_rfl).mono le_rfl (by apply le_of_eq; ring)⟩
theorem boundary_unit {L:Line k} {c a:k} (hc:L.d.eval c ≠ 0) (ha:a ≠ 0) :
    IsUnit (boundary L c a):= by
  rw [isUnit_iff_constantCoeff,boundary,map_mul,← coeff_zero_eq_constantCoeff_apply
    (φ:= (Polynomial.taylor c L.d:k⟦X⟧)),Polynomial.coeff_coe,Polynomial.taylor_coeff_zero]
  simpa using (mul_ne_zero ha hc).isUnit
theorem boundary_of_disk [IsAlgClosed k] {L:Line k} {c:k}
    (h:Carry α l r) (hd:∀ a,α (a - c) < r⁻¹→ L.d.eval a ≠ 0) :
    Boundary α L c (L.d.eval c)⁻¹ l (r ^ ((l+1)*L.d.natDegree)):= by
  have hc:= hd c (by simpa using zero_lt_one.trans_le h.one)
  obtain ⟨hb,hi⟩:= normPoly_short h c L.d hd
  exact ⟨boundary_unit hc (inv_ne_zero hc),hb,hi⟩
end RCost
end OAT.Curves
namespace OAT.Curves.RCost
open Cover
open scoped Classical
section Retraction
variable {k V I:Type} [Field k] [AddCommGroup V] [Module k V]
public structure Retraction (α:AbsoluteValue k ℝ) (f:V →ₗ[k] (I→ k)) where
  back:(I→ k) →ₗ[k] V
  left:∀ x,back (f x) = x
  bound:∀ j i,α (f (back (Pi.single j 1)) i) ≤ 1
  diff:∀ j i,α ((Pi.single j 1:I→ k) i - f (back (Pi.single j 1)) i) ≤ 1
namespace Retraction
theorem exists_of_injective [Finite I] (α:AbsoluteValue k ℝ) (f:V →ₗ[k] (I→ k))
    (hf:Function.Injective f):Nonempty (Retraction α f):= by
  obtain ⟨p,hp,hb,hd⟩:= Arith.Gauge.exists_retraction α f hf
  exact ⟨p,hp,hb,hd⟩
variable {α:AbsoluteValue k ℝ} {f:V →ₗ[k] (I→ k)} (p:Retraction α f)
public def mat (i j:I):k :=
  f (p.back (Pi.single j 1)) i
public def diffMat (i j:I):k :=
  (Pi.single j 1:I→ k) i - p.mat i j
variable [Fintype I]
theorem mul (x:I→ k) (i:I) :
    p.mat i ⬝ᵥ x = f (p.back x) i:= by
  conv_rhs => rw [show x = ∑ j,x j • Pi.single j (1:k) by
    ext; simp [Finset.sum_apply,Pi.single_apply]]
  simp [Finset.sum_apply,mat,dotProduct,mul_comm]
theorem diff_mul (x:I→ k) (i:I) :
    p.diffMat i ⬝ᵥ x = x i - f (p.back x) i:= by
  rw [← p.mul]
  simp [diffMat,dotProduct,sub_mul,Finset.sum_sub_distrib,Pi.single_apply]
theorem kill (x:V) (i:I) :
    p.diffMat i ⬝ᵥ f x = 0:= by
  rw [p.diff_mul,p.left,sub_self]
theorem error_le {x y:I→ k} {r M:ℝ}
    (h:Carry α (Fintype.card I) r) (hM:0 ≤ M)
    (hy:∀ i,α (x i - y i) ≤ M) (i:I) :
    α (f (p.back x) i - f (p.back y) i) ≤ r*M:= by
  rw [← p.mul,← p.mul,← dotProduct_sub,dotProduct]
  apply h.sum (by simp) hM
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)
end Retraction
end Retraction
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {c:k}
public abbrev window (A:Cover L) (c:k) (m:ℕ) :
    A.W (m-1:ℤ) →ₗ[k] (J A c (m+1)→ k) :=
  A.Wjets (m-1:ℤ) c (m+1)
theorem Framed.window_injective (hF:Framed A) (hs:Ordinary A c) (m:ℕ) :
    Function.Injective (window A c m):= by
  obtain ⟨F,_⟩:= hF
  exact F.Wjets_injective hs (by omega)
namespace Local
variable {α:AbsoluteValue k ℝ} {l m j:ℕ} {r M:ℝ}
variable (h:Local α A c l r)
include h
theorem tail_error (p:Retraction α (window A c m)) (hm:D L ≤ m) (hl:j + m < l)
    {f:A} (hf:f ∈ A.W (m - 1 + (j:ℤ))) (hM:0 ≤ M) (hs:ShortJet α c j f M)
    (i:J A c (m+1)) :
    α (tail c (m+1) j f i - window A c m (p.back (tail c (m+1) j f)) i) ≤ r^6*M:= by
  rw [← p.diff_mul]
  exact h.dual_tail hm hl hf hM hs (fun x hx => p.kill ⟨x,hx⟩ i) (fun k => p.diff k i)
private theorem lift_core (p:Retraction α (window A c m))
    (hm:D L ≤ m) (hl:j + m < l)
    (y:J A c j→ k) (hM:0 ≤ M) (hy:∀ i,α (y i) ≤ M) :
    ∃ x ∈ A.W (m - 1 + (j:ℤ)),A.jets c j x = y ∧ ShortJet α c l x (r^7*M):= by
  obtain ⟨F,hw,_⟩:= h.frame
  obtain ⟨f,he⟩:= F.Wjets_surjective (m:= m - 1 + (j:ℤ)) h.ord
    (by intro i; have:= hw i; omega) y
  rw [Wjets_apply] at he
  have hs:ShortJet α c j (f:A) M:= ShortJet.of_jets (by rwa [he])
  let g:= p.back (tail c (m+1) j (f:A))
  let x:= (f:A) - (A.t - algebraMap k A c)^j * (g:A)
  have hx:x ∈ A.W (m - 1 + (j:ℤ)) :=
    Submodule.sub_mem _ f.property (A.W_mono (by omega)
      (mul_mem_W (A.shift_mem c j) g.property))
  have he':A.jets c j x = y:= by
    simp [x,jets_shift_zero,he]
  refine ⟨x,hx,he',?_⟩
  rw [show r^7*M = r*(r^6*M) by ring]
  refine h.grow hl (A.W_mono (by omega) hx) (by have:= h.nonneg; positivity) ?_
  intro q i hi
  dsimp [x]
  rw [map_sub,jet_shift]
  split
  · have:= h.tail_error p hm hl f.property hM hs (q,⟨i-j,by omega⟩)
    change α (jet q (j + (i-j)) f - jet q (i-j) g) ≤ _ at this
    rwa [show j + (i-j) = i by omega] at this
  · rw [sub_zero]
    exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))
theorem retraction (m:ℕ):Nonempty (Retraction α (window A c m)) :=
  Retraction.exists_of_injective α _ (h.frame.window_injective h.ord m)
theorem lift {n:ℤ} (hl:j + D L < l)
    (hn:L.d.natDegree + (j:ℤ) ≤ n)
    (y:J A c j→ k) (hM:0 ≤ M) (hy:∀ i,α (y i) ≤ M) :
    ∃ x ∈ A.W n,A.jets c j x = y ∧ ShortJet α c l x (r^7*M):= by
  obtain ⟨p⟩:= h.retraction (D L)
  obtain ⟨x,hx,hxx⟩:= h.lift_core p le_rfl hl y hM hy
  exact ⟨x,A.W_mono (by unfold D; omega) hx,hxx⟩
end Local
end OAT.Curves.RCost
end
end
end

-- Curves.RCost.Division
section
section
noncomputable section
namespace OAT.Curves
namespace RCost.Short
open Cover
open scoped TensorProduct
variable {k:Type} [Field k] {L:Line k} {A T:Cover L} {c:k} {b:ℕ}
public def column (A:Cover L) (b:ℕ) (q:Sheet T c) (j:ℕ) :
    TW A T b →ₗ[k] A.W b :=
  (TensorProduct.rid k _).toLinearMap.comp <|
    TensorProduct.map LinearMap.id ((jet q j).comp (T.W b).subtype)
public def bi (p:Sheet A c) (q:Sheet T c) (i j:ℕ) :
    TW A T b →ₗ[k] k :=
  (jet p i).comp ((A.W b).subtype.comp (column A b q j))
section
variable (p:Sheet A c) (q:Sheet T c)
theorem bi_eq_column (i j:ℕ) (z:TW A T b) :
    bi p q i j z = jet p i (column A b q j z):= rfl
theorem bi_tmul (i j:ℕ) (x:A.W b) (y:T.W b) :
    bi p q i j (x ⊗ₜ y) = jet p i x * jet q j y:= by
  simp [bi,column,mul_comm]
public def flip (z:TW A T b):TW T A b :=
  TensorProduct.comm k _ _ z
theorem bi_flip (i j:ℕ) (z:TW A T b) :
    bi q p j i (flip z) = bi p q i j z:= by
  unfold flip
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul => simp [bi_tmul,mul_comm]
  | add _ _ ih ih' => simp [ih,ih']
theorem bi_diff (i j:ℕ) (w:TW A T b) :
    bi p q i j (diff A T c b w) =
      (if 1 ≤ i then bi p q (i-1) j w else 0) -
      (if 1 ≤ j then bi p q i (j-1) w else 0):= by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul =>
    simp only [diff_tmul,map_sub,bi_tmul,up_apply,raise,shift_apply,centered,jet_shift]
    split_ifs <;> simp
  | add _ _ ih ih' =>
    simp only [map_add,ih,ih']
    split_ifs <;> abel
theorem bi_zero_of_diff {w:TW A T b} (hw:diff A T c b w = 0) (i j:ℕ) :
    bi p q i j w = 0:= by
  have h (i j:ℕ):= bi_diff p q (i+1) j w
  simp [hw] at h
  induction j generalizing i with
  | zero => simpa using (h i 0).symm
  | succ j ih => simpa [ih] using (h i (j+1)).symm
public def db (z:TW A T b) (n:ℕ):k :=
  ∑ j ∈ Finset.range (n+1),bi p q (n-j) j z
public def part (z:TW A T b) (i j:ℕ):k :=
  ∑ v ∈ Finset.range (j+1),bi p q (i+j+1-v) v z
theorem db_flip (z:TW A T b) (n:ℕ) :
    db q p (flip z) n = db p q z n:= by
  unfold db
  simp_rw [bi_flip]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [show n+1-1-v = n-v by omega,show n-(n-v)=v by omega]
theorem part_add_flip (z:TW A T b) (i j:ℕ) :
    part p q z i j + part q p (flip z) j i = db p q z (i+j+1):= by
  unfold part db
  rw [show i+j+1+1 = (j+1)+(i+1) by omega,Finset.sum_range_add _ (j+1) (i+1)]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [bi_flip]
  congr 2 <;> omega
theorem part_succ (z:TW A T b) (i j:ℕ) :
    bi p q (i+1) (j+1) z = part p q z i (j+1) - part p q z (i+1) j:= by
  rw [part,Finset.sum_range_succ,part,
    show i+(j+1)+1 - (j+1) = i+1 by omega,
    show i+(j+1) = i+1+j by omega,add_sub_cancel_left]
theorem part_zero (z:TW A T b) (i:ℕ) :
    bi p q (i+1) 0 z = part p q z i 0:= by simp [part]
theorem part_last (z:TW A T b) (j:ℕ) :
    bi p q 0 (j+1) z = db p q z (j+1) - part p q z 0 j:= by
  rw [db,Finset.sum_range_succ,part,zero_add,Nat.sub_self,add_sub_cancel_left]
public def stack (z:TW A T b) (j:ℕ):A :=
  ∑ v ∈ Finset.range (j+1),centered A c ^ v * (column A b q v z:A)
theorem stack_mem (z:TW A T b) (j:ℕ) :
    stack q z j ∈ A.W (b - 1 + ((j+1:ℕ):ℤ)):= by
  refine (A.W _).sum_mem (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  exact A.W_mono (by omega)
    (mul_mem_W (A.shift_mem c v) (column A b q v z).property)
theorem jet_stack_head (z:TW A T b) (j:ℕ) {n:ℕ} (hn:n < j+1) :
    jet p n (stack q z j) = db p q z n:= by
  simp only [stack,map_sum,centered,jet_shift,← bi_eq_column,db]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp; omega
theorem jet_stack_tail (z:TW A T b) (i j:ℕ) :
    jet p (j+1+i) (stack q z j) = part p q z i j:= by
  simp only [stack,map_sum,centered,jet_shift,← bi_eq_column,part]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [if_pos (by omega),show j+1+i=i+j+1 by omega]
end
section Diagonal
variable {I:Type} (f:I→ A →ₐ[L.R] T)
theorem jet_diag (z:TW A T b) (q:Sheet T c) (s:I) (n:ℕ) :
    jet q n (diag f b z s) = db (pullFiber (f s) q) q z n:= by
  induction z using TensorProduct.induction_on with
  | zero => simp [db]
  | add _ _ ih ih' =>
    simp only [map_add,Pi.add_apply,Submodule.coe_add,ih,ih',db,
      Finset.sum_add_distrib]
  | tmul x y =>
    rw [diag_tmul,jet_apply,map_mul,← A.taylor_pull,mul_comm,
      PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [bi_tmul]
    exact mul_comm ..
variable {f} {α:AbsoluteValue k ℝ} {l:ℕ} {M:ℝ}
public def DiagSmall (α:AbsoluteValue k ℝ) (c:k) (l:ℕ) (z:TW A T b) (M:ℝ):Prop :=
  ∀ (p:Sheet A c) (q:Sheet T c) n,n < l→ α (db p q z n) ≤ M
theorem DiagSmall.flip' {z:TW A T b} (h:DiagSmall α c l z M) :
    DiagSmall α c l (flip z) M:= by
  intro q p n hn
  rw [db_flip]
  exact h p q n hn
theorem diagSmall_of_splits [IsAlgClosed k] (hf:Cover.Splits f)
    {z:TW A T b} (h:∀ s,ShortJet α c l (diag f b z s:T) M) :
    DiagSmall α c l z M:= by
  intro p q n hn
  obtain ⟨s,hs⟩:= (hf q).surjective p
  change pullFiber _ _ = _ at hs
  rw [← hs,← jet_diag]
  exact h s q n hn
end Diagonal
public abbrev testLow (A:Cover L) (c:k) (b:ℕ) :=
  A.Wjets b c (b+1+1)
section Estimate
variable {α:AbsoluteValue k ℝ} {l:ℕ} {r M:ℝ}
theorem exists_retLow (hA:Local α A c l r) (b:ℕ) :
    Nonempty (Retraction α (testLow A c b)):= by
  have:= hA.retraction (b+1)
  rwa [window,show ((b+1:ℕ):ℤ) - 1 = b by omega] at this
public def table (z:TW A T b) (p:J A c (b+1)) (q:J T c (b+1)) :=
  part p.1 q.1 z p.2 q.2
theorem column_error (hA:Local α A c l r) (hm:D L ≤ b) (hl:b+b+1 < l)
    {z:TW A T b} (hM:0 ≤ M) (hz:DiagSmall α c l z M)
    (p:Retraction α (window A c b)) (i:J A c (b+1)) (j:J T c (b+1)) :
    α (table z i j - window A c b (p.back (table z · j)) i) ≤ r^6*M:= by
  have et:tail c (b+1) (j.2.val+1) (stack j.1 z j.2) = (table z · j) :=
    funext fun _ => jet_stack_tail ..
  have:= hA.tail_error p hm (by omega) (stack_mem j.1 z j.2) hM
    (fun q n hn => by rw [jet_stack_head _ _ _ _ hn]; exact hz q j.1 n (by omega)) i
  rwa [et] at this
theorem column_error' (hA:Local α A c l r) (hm:D L ≤ b+1)
    (hl:b+1+(b+1)+1 < l)
    {z:TW A T (b+1)} (hM:0 ≤ M) (hz:DiagSmall α c l z M) :
    ∀ (p:Retraction α (testLow A c b)) i j,
    α (table z i j - testLow A c b (p.back (table z · j)) i) ≤ r^6*M:= by
  have:= column_error hA hm hl hM hz
  rwa [window,show ((b+1:ℕ):ℤ) - 1 = b by omega] at this
open scoped Classical
public def byRows (p:Retraction α (testLow A c b)) (x:J A c (b+1+1)→ T.W b):TW A T b :=
  letI:DecidableEq (J A c (b+1+1)):= fun _ _ => Classical.propDecidable _
  ∑ i,p.back (Pi.single i 1) ⊗ₜ x i
theorem bi_byRows (p:Retraction α (testLow A c b)) (x:J A c (b+1+1)→ T.W b)
    (i:J A c (b+1+1)) (j:J T c (b+1+1)) :
    bi i.1 j.1 i.2 j.2 (byRows p x) =
      testLow A c b (p.back (fun u => testLow T c b (x u) j)) i:= by
  rw [byRows,map_sum,← p.mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [bi_tmul]
  rfl
theorem rows_exist (hT:Local α T c l r) (hm:D L ≤ b+1)
    (hl:b+1+(b+1)+1 < l) {z:TW A T (b+1)} (hM:0 ≤ M)
    (hz:DiagSmall α c l z M) (i:J A c (b+1+1)) :
    ∃ x:T.W b,∀ j,α (table z i j - testLow T c b x j) ≤ r^7*M:= by
  obtain ⟨p⟩:= exists_retLow hT b
  refine ⟨-p.back (table (flip z) · i),fun j => ?_⟩
  have hh:= column_error' hT hm hl hM hz.flip' p j i
  have e:table z i j + table (flip z) j i = db i.1 j.1 z (i.2.val+j.2.val+1) :=
    part_add_flip ..
  rw [map_neg,Pi.neg_apply,eq_sub_of_add_eq e,sub_neg_eq_add,
    show ∀ a b c:k,a-b+c = a-(b-c) by intros; abel,show r^7*M = r*(r^6*M) by ring]
  exact hT.carry_l.sub (by omega) ((hz _ _ _ (by omega)).trans
    (le_mul_of_one_le_left hM (one_le_pow₀ hT.one))) hh
theorem close_table (hA:Local α A c l r) (hT:Local α T c l r)
    (hm:D L ≤ b+1)
    (hl:b+1+(b+1)+1 < l) {z:TW A T (b+1)} (hM:0 ≤ M)
    (hz:DiagSmall α c l z M) :
    ∃ w:TW A T b,∀ (i:J A c (b+1+1)) (j:J T c (b+1+1)),
      α (table z i j - bi i.1 j.1 i.2 j.2 w) ≤ r^9*M:= by
  choose x hx using rows_exist hT hm hl hM hz
  obtain ⟨p⟩:= exists_retLow hA b
  refine ⟨byRows p x,fun i j => ?_⟩
  let y:= (table z · j)
  let y':= fun u => testLow T c b (x u) j
  have hr:= hA.nonneg
  have hh:α (testLow A c b (p.back y) i - testLow A c b (p.back y') i) ≤ r^8*M:= by
    rw [show r^8*M = r*(r^7*M) by ring]
    exact p.error_le (hA.carry_j (by omega)) (by positivity) (fun i => hx i j) _
  rw [bi_byRows,← sub_add_sub_cancel (table z i j) (testLow A c b (p.back y) i),
    show r^9*M = r*(r^8*M) by ring]
  exact hA.carry_l.add (by omega) ((column_error' hA hm hl hM hz p i j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.one (by decide)) hM)) hh
theorem division (hA:Local α A c l r) (hT:Local α T c l r)
    (hm:D L ≤ b+1) (hl:b+1+(b+1)+1 < l)
    {z:TW A T (b+1)} (hM:0 ≤ M) (hz:DiagSmall α c l z M) :
    ∃ w:TW A T b,∀ (p:Sheet A c) (q:Sheet T c) i j,
      i ≤ b+1→ j ≤ b+1 →
      α (bi p q i j (z - diff A T c b w)) ≤ r^10*M:= by
  obtain ⟨w,hw⟩:= close_table hA hT hm hl hM hz
  refine ⟨w,fun p q i j hi hj => ?_⟩
  have hp (u v:ℕ) (hu:u ≤ b+1) (hv:v ≤ b+1) :
      α (part p q z u v - bi p q u v w) ≤ r^9*M :=
    hw (p,⟨u,by omega⟩) (q,⟨v,by omega⟩)
  have hd (n:ℕ) (hn:n < l):α (db p q z n) ≤ r^9*M :=
    (hz p q n hn).trans (le_mul_of_one_le_left hM (one_le_pow₀ hA.one))
  have hm':= le_mul_of_one_le_left
    (mul_nonneg (pow_nonneg hA.nonneg 9) hM) hA.one
  rw [map_sub,bi_diff,show r^10*M = r*(r^9*M) by ring]
  cases i <;> cases j <;> simp
  · simpa [db] using (hd 0 (by omega)).trans hm'
  · rw [part_last,show ∀ a b c:k,a-b+c = a-(b-c) by intros; abel]
    exact hA.carry_l.sub (by omega) (hd _ (by omega)) (hp _ _ hi (by omega))
  · rw [part_zero]
    exact (hp _ _ (by omega) hj).trans hm'
  · rw [part_succ,sub_sub_sub_comm]
    exact hA.carry_l.sub (by omega) (hp _ _ (by omega) hj) (hp _ _ hi (by omega))
end Estimate
open Arith.Gauge
variable {P:Type} [System P k]
public abbrev len (L:Line k):= top L + 2
public structure Station (v:P) (A:Cover L) (c:k) (r:ℝ):Prop
    extends Local (abv v) A c (len L) r where
  bdry:Boundary (abv v) L c 1 (len L) r
  size:∀ m:ℕ,m ≤ twistCap L * (A.deg + 1) →
    Real.exp (arch v (Real.log m)) ≤ r
public def jetGauge (A:Cover L) (c:k) (n l:ℕ) (v:P):A.W n→ ℝ :=
  test v (A.Wjets n c l)
public abbrev gw (A:Cover L) (c:k) (n:ℕ) (v:P) :=
  jetGauge A c n (n+1) v
public abbrev gtw (A T:Cover L) (c:k) (n:ℕ) (v:P):TW A T n→ ℝ :=
  tensor v (gw A c n v) (gw T c n v)
public abbrev gh (A:Cover L) (c:k) (v:P):H A→ ℝ :=
  quotient (gw A c (B L) v) (toH A)
variable {I:Type}
public def gi (f:I→ A →ₐ[L.R] T) (c:k) (v:P) (z:Image f):ℝ :=
  copies (gw T c (top L) v) z.val
variable {f:I→ A →ₐ[L.R] T}
public abbrev Contains.ge (hc:Contains f) (c:k) (v:P):hc.Edge→ ℝ :=
  quotient (gi f c v) hc.toEdge
variable {n l:ℕ} {v:P}
theorem gw_semi:IsSeminorm v (gw A c n v):= isSeminorm_test ..
theorem short_jetGauge (c:k) (l:ℕ) (v:P) (x:A.W n) :
    ShortJet (abv v) c l x.val (jetGauge A c n l v x) :=
  ShortJet.of_jets (fun i => le_test v (A.Wjets n c l) x i)
theorem short_gw (c:k) (v:P) (x:A.W n) :
    ShortJet (abv v) c (n+1) x.val (gw A c n v x) :=
  short_jetGauge c _ v x
theorem jetGauge_le {x:A.W n} {M:ℝ} (hM:0 ≤ M)
    (hx:ShortJet (abv v) c l x.val M) :
    jetGauge A c n l v x ≤ M :=
  test_le hM hx.jets
theorem gw_le {x:A.W n} {M:ℝ} (hM:0 ≤ M)
    (hx:ShortJet (abv v) c (n+1) x.val M) :
    gw A c n v x ≤ M:= jetGauge_le hM hx
theorem jets_inj [Frameable A] (hA:Ordinary A c) (hl:n < l) :
    Function.Injective (A.Wjets n c l):= by
  obtain ⟨F,_⟩:= Frameable.exists_good (A:= A)
  exact F.Wjets_injective hA (by omega)
section Good
variable (P) [Laws P]
theorem jetGauge_good [Frameable A] (hA:Ordinary A c) (hl:n < l) :
    Good (P:= P) (jetGauge A c n l) :=
  good_test (jets_inj hA hl)
theorem gw_good [Frameable A] (hA:Ordinary A c) (n:ℕ) :
    Good (P:= P) (gw A c n) :=
  jetGauge_good P hA (by omega)
theorem gh_good [Frameable A] (hA:Ordinary A c) :
    Good (P:= P) (gh A c) :=
  (gw_good P hA _).quotient (toH_surjective _)
theorem gtw_good [Frameable A] [Frameable T] (hA:Ordinary A c)
    (hT:Ordinary T c) (n:ℕ) :
    Good (P:= P) (gtw A T c n) :=
  (gw_good P hA n).tensor (gw_good P hT n)
variable [Frameable T] [Finite I]
theorem gi_good (f:I→ A →ₐ[L.R] T) (hT:Ordinary T c) :
    Good (P:= P) (gi f c) :=
  (gw_good P hT _).copies.submodule (Image f)
theorem Contains.ge_good (hc:Contains f) (hT:Ordinary T c) :
    Good (P:= P) (hc.ge c) :=
  (gi_good P f hT).quotient hc.toEdge_surjective
end Good
theorem gw_shift (v:P) {j m:ℕ} (he:j + m = n) (x:A.W m) :
    gw A c n v (A.Wshift c j (by omega) x) = gw A c m v x:= by
  apply le_antisymm
  · refine gw_le (gw_semi.nonneg _) ?_
    rw [Wshift_val]
    exact (short_gw c v x).shift (gw_semi.nonneg _) _ (by omega)
  · refine gw_le (gw_semi.nonneg _) ?_
    have:= short_gw c v (n:= n) (A.Wshift c j (by omega) x)
    rw [Wshift_val] at this
    exact this.of_shift (by omega)
theorem gw_jets (v:P) {j:ℕ} (hj:j ≤ n+1) (x:A.W n) :
    Arith.Gauge.sup v (A.Wjets n c j x) ≤ gw A c n v x :=
  jetGauge_le (gw_semi.nonneg _) ((short_gw c v x).mono hj le_rfl)
namespace Station
variable {r:ℝ} (hA:Station v A c r)
include hA
theorem expand (hn:n < len L) (x:A.W n) :
    ShortJet (abv v) c (len L) x.val (r*gw A c n v x) :=
  hA.grow hn x.property (gw_semi.nonneg _) (short_gw c v x)
theorem gw_long (hn:n < len L) (hl:l ≤ len L) (x:A.W n) :
    jetGauge A c n l v x ≤ r*gw A c n v x :=
  jetGauge_le (mul_nonneg hA.nonneg (gw_semi.nonneg _)) ((hA.expand hn x).mono hl le_rfl)
theorem jets_lift (hn:n < len L) {j:ℕ} (hj:j + D L ≤ n)
    (y:J A c j→ k) :
    ∃ x:A.W n,A.Wjets n c j x = y ∧
      gw A c n v x ≤ r^7*Arith.Gauge.sup v y:= by
  obtain ⟨x,hx,he,hs⟩:= hA.lift (lt_of_le_of_lt hj hn)
    (n:= n) (by unfold D at hj; omega) y (sup_nonneg v y)
    (Arith.Gauge.le_sup v y)
  exact ⟨⟨x,hx⟩,he,gw_le
    (mul_nonneg (pow_nonneg hA.nonneg _) (sup_nonneg ..)) (hs.mono hn le_rfl)⟩
theorem punct_le {m:ℕ} (h:m + D L ≤ n) (hn:n < len L) (x:A.W m) :
    gw A c n v (mulPunct A h x) ≤ r^3 * gw A c m v x:= by
  have ht:= hA.bdry.forward hA.carry_l le_rfl (hA.expand (by omega) x)
  rw [one_smul,Algebra.smul_def] at ht
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact ht.mono hn (le_of_eq (by ring))
theorem le_punct {m:ℕ} (h:m + D L ≤ n) (hn:n < len L) (x:A.W m) :
    gw A c m v x ≤ r^3 * gw A c n v (mulPunct A h x):= by
  have ht:ShortJet (abv v) c (len L) ((1:k) • L.d • x.val)
      (r*gw A c n v (mulPunct A h x)):= by
    rw [one_smul,Algebra.smul_def]
    exact hA.expand hn (mulPunct A h x)
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact (hA.bdry.backward hA.carry_l le_rfl ht).mono (by omega)
    (le_of_eq (by ring))
omit hA in
theorem bulk_le [Finite I] (hT:Station v T c r) (hc:Contains f)
    (x:I→ T.W (mid L)) :
    gi f c v (hc.bulk x) ≤ r^3 * copies (gw T c (mid L) v) x:= by
  have hr:= pow_nonneg hT.nonneg 3
  refine copies_le (mul_nonneg hr (gw_semi.copies.nonneg x)) (fun i => ?_)
  rw [hc.bulk_apply]
  exact (hT.punct_le _ (show top L < len L by unfold len; omega) _).trans
    (mul_le_mul_of_nonneg_left (le_copies _ _ i) hr)
theorem onto_tmul (hT:Station v T c r) (f:I→ A →ₐ[L.R] T)
    (x:A.W (B L)) (y:T.W (B L)) :
    gi f c v (onto f (x ⊗ₜ y)) ≤
      r^3 * (gw A c (B L) v x * gw T c (B L) v y):= by
  have hr:= mul_nonneg (pow_nonneg hA.nonneg 3)
    (mul_nonneg ((gw_semi (c:= c) (v:= v)).nonneg x)
      ((gw_semi (c:= c) (v:= v)).nonneg y))
  refine copies_le hr (fun i => gw_le hr (fun q n hn => ?_))
  change abv v (jet q n (diag f _ (x ⊗ₜ y) i)) ≤ _
  rw [diag_tmul,jet_apply,map_mul,← taylor_pull]
  have hl:B L < len L:= by unfold len top; omega
  exact (((hA.expand hl x).ps (pullFiber (f i) q)).mul ((hT.expand hl y).ps q)
    hA.carry_l le_rfl n (by unfold len; omega)).trans (le_of_eq (by ring))
theorem descent_le [Finite I] (hT:Station v T c r) (hc:Contains f)
    (e:H A ⊗[k] H T →ₗ[k] hc.Edge)
    (he:∀ x y,e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)))
    (z:H A ⊗[k] H T) :
    hc.ge c v (e z) ≤ r^3 * tensor v (gh A c v) (gh T c v) z:= by
  have hg:IsSeminorm v (gi f c v) :=
    gw_semi.copies.comp (Image f).subtype
  refine map_le_tensor_quotient gw_semi gw_semi (toH_surjective A)
    (toH_surjective T) (hg.quotient hc.toEdge_surjective) e (pow_nonneg hA.nonneg _)
    (fun x y => ?_) z
  rw [he]
  exact (hg.quotient_le _ _).trans (hA.onto_tmul hT f ..)
theorem sub_le {V:Type} [AddCommGroup V] [Module k V] {g:V→ ℝ}
    (hg:IsSeminorm v g) {x y:V} {M:ℝ} (hx:g x ≤ M) (hy:g y ≤ M) :
    g (x-y) ≤ r*M:= by
  have hM:= (hg.nonneg x).trans hx
  have:= hg.sum_bound' (f:= ![x,-y]) hM (by
    intro i
    fin_cases i <;> simpa [hg.map_neg])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA.size 2 ?_) hM)
  · simpa [sub_eq_add_neg]
  · rw [Nat.mul_add,Nat.mul_one]; unfold twistCap D; omega
theorem up_le (hn:n+1 < len L) (x:A.W n) :
    gw A c (n+1) v (up A n x) ≤ r*gw A c n v x :=
  gw_le (mul_nonneg hA.nonneg (gw_semi.nonneg _))
    ((hA.expand (by omega) x).mono hn le_rfl)
omit hA in
theorem raise_eq (c:k) (v:P) (x:A.W n) :
    gw A c (n+1) v (raise A c n x) = gw A c n v x:= by
  have e:raise A c n x = A.Wshift c 1 (by omega) x:= by
    ext; rw [raise,shift_apply,Wshift_val]
  rw [e,gw_shift _ (by omega)]
theorem diff_le (hT:Station v T c r) (hn:n+1 < len L)
    (w:TW A T n) :
    gtw A T c (n+1) v (diff A T c n w) ≤ r^2 * gtw A T c n v w:= by
  have hg:IsSeminorm v (gtw A T c (n+1) v):= isSeminorm_tensor ..
  refine hg.map_le_mul_tensor _ (sq_nonneg r) (fun x y => ?_) w
  rw [diff_tmul,sq,mul_assoc]
  apply hA.sub_le hg
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq,mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hT.up_le hn y) (gw_semi.nonneg x)
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA.up_le hn x) (gw_semi.nonneg y)
theorem gtw_le [Frameable A] (hn:n < twistCap L)
    {z:TW A T n} {M:ℝ} (hM:0 ≤ M)
    (hz:∀ (p:Sheet A c) (q:Sheet T c) i j,i ≤ n→ j ≤ n →
      abv v (bi p q i j z) ≤ M) :
    gtw A T c n v z ≤ r*M:= by
  refine (tensor_test_test_le (jets_inj hA.ord (lt_add_one n)) (T.Wjets n c (n+1))
    (fun i j => bi i.1 j.1 i.2 j.2) (fun i j x y => bi_tmul _ _ _ _ x y)
    v z hM (fun i j => hz _ _ _ _ (by omega) (by omega))).trans ?_
  refine mul_le_mul_of_nonneg_right (hA.size _ ((dim_bound A hn).trans ?_)) hM
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
section Strict
variable [IsAlgClosed k] [Finite I] [Frameable A]
variable (hT:Station v T c r) (hf:Cover.Splits f)
include hT hf
theorem approx (z:TW A T (B L)) :
    ∃ w:TW A T (pred L),
      gtw A T c (B L) v (z - diff A T c (pred L) w)
      ≤ r^12 * gi f c v (onto f z):= by
  have hi:IsSeminorm v (gi f c v):= gw_semi.copies.comp (Image f).subtype
  have hm:= mul_nonneg hA.nonneg (hi.nonneg (onto f z))
  have hz:DiagSmall (abv v) c (len L) z (r * gi f c v (onto f z)):= by
    refine diagSmall_of_splits hf (fun s => ?_)
    have htop:top L < len L:= by unfold len; omega
    exact (hT.expand htop _).mono le_rfl (mul_le_mul_of_nonneg_left
      (le_copies _ (diag f (B L) z) s) hA.nonneg)
  obtain ⟨w,hw⟩:= division (b:= pred L) hA.toLocal hT.toLocal
    (by change D L ≤ B L; unfold B; omega)
    (by change top L + 1 < top L + 2; omega) hm hz
  have hl:B L < twistCap L:= by unfold B twistCap D; omega
  exact ⟨w,(hA.gtw_le hl (mul_nonneg (pow_nonneg hA.nonneg _) hm) hw).trans
    (le_of_eq (by ring))⟩
omit hA hT hf [IsAlgClosed k] [Finite I] [Frameable A] in
theorem onto_diff (w:TW A T (pred L)) :
    onto f (diff A T c (pred L) w) = 0 :=
  Subtype.ext (diag_diff ..)
theorem onto_lift (y:Image f) :
    ∃ x,onto f x = y ∧
      gtw A T c (B L) v x ≤ r^12 * gi f c v y:= by
  have hs:Function.Surjective (onto f):= LinearMap.surjective_rangeRestrict _
  obtain ⟨z,rfl⟩:= hs y
  obtain ⟨w,hw⟩:= hA.approx hT hf z
  exact ⟨_,by rw [map_sub,onto_diff,sub_zero],hw⟩
variable [Laws P] [Frameable T]
omit hf [IsAlgClosed k] [Finite I] in
theorem diff_injective :
    Function.Injective (diff A T c (pred L)):= by
  refine (injective_iff_map_eq_zero _).mpr (fun w hw => ?_)
  have hg:= (gtw_good P hA.ord hT.ord (pred L)).isGauge v
  apply (hg.zero_iff _).mp
  refine le_antisymm ?_ (hg.nonneg _)
  simpa using hA.gtw_le (n:= pred L) (z:= w)
    (by unfold pred twistCap D; omega) (le_refl 0) (by
      intros; rw [bi_zero_of_diff _ _ hw,map_zero])
theorem ker_onto :
    LinearMap.ker (onto f) = LinearMap.range (diff A T c (pred L)):= by
  ext z:1
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨w,hw⟩:= hA.approx hT hf z
    rw [hz,(gi_good P f hT.ord).map_zero,mul_zero] at hw
    have hg:= (gtw_good P hA.ord hT.ord (B L)).isGauge v
    exact ⟨w,(sub_eq_zero.mp ((hg.zero_iff _).mp (le_antisymm hw (hg.nonneg _)))).symm⟩
  · rintro ⟨w,rfl⟩; exact onto_diff w
end Strict
end Station
end RCost.Short
end OAT.Curves
end
end
end

-- Curves.RCost.Lift
section
section
noncomputable section
namespace OAT.Curves
namespace RCost
open Cover
variable {L:Line ℂ} {A:Cover L} {B R:ℝ} {z:ℂ}
public abbrev cw (L:Line ℂ):= L.d.natDegree + 3
public structure ComplexDisk (A:Cover L) (B:ℝ) (z:ℂ):Prop where
  one:1 ≤ B
  large:2 * (cw L:ℝ) * (A.deg + 1) ≤ B
  center:1 + ‖z‖ ≤ B
  good:∀ w,‖w - z‖ < 4*B⁻¹→ L.d.eval w ≠ 0
namespace ComplexDisk
theorem make (A:Cover L) (hR:1 ≤ R) (hz:‖z‖ ≤ R)
    (hd:∀ w,‖w - z‖ < R⁻¹→ L.d.eval w ≠ 0) :
    ComplexDisk A (64 * (L.d.natDegree + 2:ℝ) * (A.deg + 1) * R) z:= by
  have hl:4 ≤ 64 * (L.d.natDegree + 2:ℝ) * (A.deg + 1):= by
    calc
      _ ≤ 64 * (L.d.natDegree + 2:ℝ) * 1:= by linarith
      _ ≤ _:= by gcongr; linarith
  have hp:0 < R:= by linarith
  have hl':= mul_le_mul_of_nonneg_right hl hp.le
  refine ⟨by linarith,?_,by linarith,?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hR)
    unfold cw
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro w hw
    refine hd _ (hw.trans_le ?_)
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),
      ← div_eq_inv_mul,le_div_iff₀ hp]
    exact hl'
variable (h:ComplexDisk A B z)
include h
theorem pos:0 < B:= zero_lt_one.trans_le h.one
theorem good_small (w:ℂ) (hw:‖w-z‖ < B⁻¹):L.d.eval w ≠ 0 :=
  h.good w (hw.trans_le (le_mul_of_one_le_left (inv_nonneg.mpr h.pos.le) (by norm_num)))
theorem carry:Carry (NormedField.toAbsoluteValue ℂ) (cw L*(A.deg+1)) B:= by
  refine ⟨h.one,Or.inr (le_trans ?_ h.large)⟩
  push_cast
  gcongr
  linarith
variable [SpectralKit] {n:ℕ} {f:A} {M:ℝ}
theorem window (hn:n < cw L) (hf:f ∈ A.W n)
    (hM:0 ≤ M) (hs:ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectralAt (.id ℂ) z B⁻¹ f ≤ B*M:= by
  have hp:= h.pos
  have hw:= SpectralKit.diskComplex A (.id ℂ) (by positivity) h.good
  rw [show 4 * B⁻¹ / 4 = B⁻¹ by ring] at hw
  refine (hw.window hf hM (fun p i hi => ?_)).trans ?_
  · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ h.one))).trans (hs p i (by omega))
  · apply mul_le_mul_of_nonneg_right _ hM
    refine le_trans ?_ h.large
    have hi:(n:ℝ) + 1 ≤ cw L:= by exact_mod_cast hn
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left hi (by norm_num:(0:ℝ) ≤ 2))
      (show (1:ℝ) ≤ A.deg + 1 by linarith) zero_le_one (by positivity)
theorem spectral (hn:n < cw L) (hf:f ∈ A.W n)
    (hM:0 ≤ M) (hs:ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectral (.id ℂ) f ≤ B^(cw L ^ 2)*M:= by
  have hp:= h.pos
  refine ((SpectralKit.complex A (.id ℂ)).compare (c:= z) (r:= B⁻¹) (s:= B^2)
    hf (by positivity) (one_le_pow₀ h.one) ?_).trans ?_
  · intro w hw
    rw [sq,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
    exact (norm_sub_le ..).trans ((add_le_add_left (by simpa using hw) _).trans h.center)
  · calc
      _ ≤ (B*M)*(B^2)^n:= mul_le_mul_of_nonneg_right (h.window hn hf hM hs) (by positivity)
      _ = B^(2*n+1)*M:= by ring
      _ ≤ _:= mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.one (by nlinarith)) hM
theorem growth (hn:n < cw L) (hf:f ∈ A.W n)
    (hM:0 ≤ M) (hs:ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    ShortJet (NormedField.toAbsoluteValue ℂ) z (cw L) f (B^(cw L ^ 2)*M):= by
  have hp:= h.pos
  intro p i hi
  have hh:= ((SpectralKit.diskComplex A (.id ℂ) (by positivity)
    h.good_small).coeff_le hf.1 p i).trans (h.window hn hf hM hs)
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    show (B*M)*B^i = B^(i+1)*M by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one (by nlinarith)) hM)
theorem toLocal (hF:Framed A) :
    Local (NormedField.toAbsoluteValue ℂ) A z (cw L) (B^(cw L ^ 2)) where
  ord:= A.isSplitting (h.good_small z (by simpa using h.pos))
  frame:= hF
  carry:= h.carry.mono le_rfl (le_self_pow₀ h.one (by unfold cw; positivity))
  boundary:= ⟨_,(boundary_of_disk
    (h.carry.mono (show cw L ≤ _ by rw [Nat.mul_add,Nat.mul_one]; omega) le_rfl)
    h.good_small).mono le_rfl (pow_le_pow_right₀ h.one (by unfold cw; nlinarith))⟩
  grow hn _ hf _ hM hs:= h.growth hn hf hM hs
end ComplexDisk
end RCost
end OAT.Curves
namespace OAT.Curves.RCost
open Cover
variable {k:Type} [Field k] [IsAlgClosed k] {L:Line k} {A:Cover L}
variable {Ω:Type} [NontriviallyNormedField Ω] {ι:k →+* Ω} {c:k}
public def abv (ι:k →+* Ω):AbsoluteValue k ℝ :=
  (NormedField.toAbsoluteValue Ω).comp ι.injective
variable {l:ℕ} {M:ℝ}
theorem short_abv {f:A} :
    ShortJet (abv ι) c l f M ↔
      ∀ p:A.Fiber ι (ι c),∀ i,i < l →
        ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M:= by
  change _ ↔ ∀ p:A.Fiber (ι.comp (.id k)) (ι c),∀ i,i < l →
    ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M
  rw [← (A.mapFiber ι).forall_congr_right]
  simp only [mapFiber_val,taylor_map,PowerSeries.coeff_map]
  rfl
variable [IsUltrametricDist Ω]
public structure UnitDisk (A:Cover L) (ι:k →+* Ω) (c:k):Prop where
  center:‖ι c‖ ≤ 1
  good:∀ w,‖w - ι c‖ < 1→ L.d.eval₂ ι w ≠ 0
  bounds:A.DiskBounds ι (ι c) 1 1 1 (fun _ => 1)
omit [IsAlgClosed k] in
theorem carry_ultra (ι:k →+* Ω) (l:ℕ) :
    Carry (abv ι) l 1:= by
  refine ⟨le_rfl,Or.inl (fun x y => ?_)⟩
  change ‖ι (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..
namespace UnitDisk
variable (h:UnitDisk A ι c) {n:ℕ} {f:A}
include h
omit [IsAlgClosed k] [IsUltrametricDist Ω] in
theorem ok (a:k) (ha:abv ι (a-c) < 1):L.d.eval a ≠ 0:= by
  have hg:= h.good (ι a) (by rw [← map_sub]; exact ha)
  rwa [Polynomial.eval₂_at_apply,map_ne_zero_iff ι ι.injective] at hg
omit [IsUltrametricDist Ω] in
theorem spectralAt (hf:f ∈ A.W n) (hM:0 ≤ M)
    (hs:ShortJet (abv ι) c (n+1) f M) :
    A.spectralAt ι (ι c) 1 f ≤ M:= by
  simpa only [one_mul] using h.bounds.window hf hM
    (fun p i hi => by simpa using short_abv.mp hs p i (by omega))
theorem spectral (hf:f ∈ A.W n) (hM:0 ≤ M)
    (hs:ShortJet (abv ι) c (n+1) f M) :
    A.spectral ι f ≤ M:= by
  refine spectral_le hM (fun p hp => le_trans (le_spectralAt hf.1 p ?_) (h.spectralAt hf hM hs))
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp (by simpa using h.center))
theorem toLocal (hF:Framed A) (l:ℕ) :
    Local (abv ι) A c l 1 where
  ord:= A.isSplitting (h.ok c (by simp))
  frame:= hF
  carry:= carry_ultra ..
  boundary:= ⟨_,(boundary_of_disk (carry_ultra ι l)
    (by simpa only [inv_one] using h.ok)).mono le_rfl (by simp)⟩
  grow:= by
    intro n _ f hf M hM hs
    refine short_abv.mpr (fun p i _ => ?_)
    simpa using (h.bounds.coeff_le hf.1 p i).trans (h.spectralAt hf hM hs)
end UnitDisk
end OAT.Curves.RCost
namespace OAT.Curves.RCost
open Cover
theorem liftKit [SpectralKit] (framed:∀ {k:Type} [Field k] [CharZero k]
    {L:Line k} (A:Cover L),Framed A) :
    LiftKit where
  complex {L} A {R} hR {z} hz hd y hy:= by
    let B:= 64 * (L.d.natDegree + 2:ℝ) * (A.deg + 1) * R
    have h:ComplexDisk A B z:= .make A hR hz hd
    obtain ⟨x,hx,he,hs⟩:= (h.toLocal (framed A)).lift (j:= 1)
      (by unfold cw D; omega) le_rfl (fun i => y i.1) zero_le_one (fun i => hy _)
    simp only [Nat.cast_one] at hx
    refine ⟨x,hx,fun p => ?_,?_⟩
    · exact (A.coeff_zero_taylor p.1 x).symm.trans (congrFun he (p,0))
    · have hx':x ∈ A.W (D L):= by simpa [D]
      have hn:D L < cw L:= by unfold D cw; omega
      have hp:= h.pos
      refine (h.spectral hn hx' ?_ (hs.mono hn le_rfl)).trans ?_
      · positivity
      · change _ ≤ B^(64 * cw L ^ 2)
        rw [mul_one,← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h.one (by omega)
  finite {k} _ _ _ {Ω} _ _ _ {L} A ι {g} hg hu {c} hc hd j y hy:= by
    have h:UnitDisk A ι c :=
      ⟨hc,hd,by simpa [hu] using SpectralKit.diskFinite A ι hg zero_lt_one hd⟩
    obtain ⟨x,hx,he,hs⟩:= (h.toLocal (framed A) (j + D L + 1)).lift
      (Nat.lt_succ_self (j + D L)) le_rfl y zero_le_one hy
    refine ⟨x,hx,he,?_⟩
    apply h.spectral (n:= L.d.natDegree + j) (by simpa) zero_le_one
    exact hs.mono (by unfold D; omega) (by simp)
end OAT.Curves.RCost
end
end
end

-- Curves.Taylor.Echelon
section
noncomputable section
namespace OAT.Arith.Echelon
open Function Module Real
open scoped Classical
variable {K V J S T:Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]
section
variable (key:J→ S) (f:V →ₗ[K] J→ K)
public def poles:Set J :=
  {j | ∃ x:V,f x j ≠ 0 ∧ ∀ i,key i < key j→ f x i = 0}
public def select:V →ₗ[K] poles key f→ K where
  toFun x j:= f x j
  map_add' _ _:= by ext; simp
  map_smul' _ _:= by ext; simp
variable {key f} [Fintype J]
theorem vanishes {x:V} {Z:Set J}
    (h:∀ j ∈ Z,∀ i,key i < key j→ i ∈ Z)
    (hp:∀ j ∈ poles key f,j ∈ Z→ f x j = 0) :
    ∀ j ∈ Z,f x j = 0:= by
  by_contra! hn
  let bad:= Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩:= bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩:= Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))
theorem bijective (hk:Injective key) (hf:Injective f) :
    Bijective (select key f):= by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key:= key) (Z:= Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z:Finset (poles key f),∃ x,∀ i ∈ Z,f x i = v i by
    obtain ⟨x,hx⟩:= this Finset.univ
    exact ⟨x,funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j:poles key f) => key j.val) with
  | empty => exact ⟨0,by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩:= ih
    obtain ⟨y,hy,hy'⟩:= j.property
    refine ⟨x + ((v j - f x j) / f y j) • y,fun i hi => ?_⟩
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy,add_sub_cancel]
    · have ne:key i ≠ key j:= fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne),mul_zero,add_zero,hx i hi]
variable (hk:Injective key) (hf:Injective f)
public def eqv:V ≃ₗ[K] poles key f→ K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)
public def interpolate:(J→ K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)
theorem interp_at (w:J→ K) (i:poles key f) :
    f (interpolate hk hf w) i = w i :=
  congrFun ((eqv hk hf).apply_symm_apply (fun j => w j)) i
theorem interp_eq (x:V):interpolate hk hf (f x) = x :=
  (eqv hk hf).symm_apply_apply x
include hk hf in
theorem card:Fintype.card (poles key f) = finrank K V :=
  (finrank_eq_card_basis (Basis.ofEquivFun (eqv hk hf))).symm
theorem compatible {key':J→ S} (hk':Injective key')
    (e:Equiv.Perm J) (he:∀ j,key' (e j) = key j)
    (σ:K →+* K) (hσ:∀ x,∃ y,∀ j,σ (f x j) = f y (e j))
    (w:J→ K) (hw:∀ j,σ (w j) = w (e j)) (j:J) :
    σ (f (interpolate hk hf w) j) = f (interpolate hk' hf w) (e j):= by
  have hm:Set.MapsTo e (poles key f) (poles key' f):= by
    rintro i ⟨x,ne,hx⟩
    obtain ⟨y,hy⟩:= hσ x
    refine ⟨y,by simpa [← hy],fun j hj => ?_⟩
    obtain ⟨j,rfl⟩:= e.surjective j
    rw [← hy,hx j (by simpa [he] using hj),map_zero]
  have hb:= (Fintype.bijective_iff_injective_and_card (Set.MapsTo.restrict _ _ _ hm)).mpr
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      (card hk hf).trans (card hk' hf).symm⟩
  obtain ⟨y,hy⟩:= hσ (interpolate hk hf w)
  suffices y = interpolate hk' hf w from this ▸ hy j
  apply (eqv hk' hf).injective
  funext i
  change f y i = f _ i
  rw [interp_at]
  obtain ⟨i,rfl⟩:= hb.2 i
  change f y (e i) = w (e i)
  rw [← hy,interp_at,hw]
theorem bounds [CharZero K] [Algebra.IsAlgebraic ℚ K] {N:ℝ}
    (hc:Gauge.cost (fun v:Emb K => Gauge.test v f) ≤ N)
    (hd:(finrank K V:ℝ) ≤ N) :
    ∃ l,Emb.Budget l (N + (N + N*N)) ∧
      ∀ (v:Emb K) (w:J→ K) (b:ℝ),
        (∀ j,v.abv (w j) ≤ exp b) →
        ∀ j,v.abv (f (interpolate hk hf w) j) ≤ exp (l v + b):= by
  let a:= Basis.ofEquivFun (eqv hk hf)
  have hr (i) (x):a.repr x i = f x i:= Basis.ofEquivFun_repr_apply ..
  have p:Gauge.Pivot f a:= fun i => ⟨i,fun x => (hr i x).symm⟩
  obtain ⟨u,m,nn,hu⟩:= p.exists_height_bound (P:= Emb K)
  have hn:= (Nat.cast_nonneg _).trans hd
  have bu:Emb.Budget u (N + N*N) :=
    ⟨m.1,nn,m.2.le.trans (add_le_add hc (mul_le_mul_of_nonneg
      hd ((log_le_self (by positivity)).trans hd) (by positivity) hn))⟩
  refine ⟨_,(Emb.budget_arch hn).add bu,fun v w b hw j => ?_⟩
  rw [← a.sum_repr (interpolate hk hf w),map_sum,Finset.sum_apply,add_assoc]
  refine v.abv_sum_le_of_card ?_ fun i _ => ?_
  · rw [Finset.card_univ,card hk hf]; linarith [add_one_le_exp N]
  rw [map_smul,Pi.smul_apply,hr,interp_at,smul_eq_mul,mul_comm]
  exact v.abv_mul_le (hu v i j) (hw i)
end
public def expense (N:ℝ):= N + (N + N * (N + (N + N*N)))
theorem exists_projection [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] [Fintype T] [Nonempty T]
    (key:T→ J→ S) (hk:∀ t,Injective (key t))
    (f:V →ₗ[K] J→ K) (hf:Injective f) {N:ℝ}
    (hc:Gauge.cost (fun v:Emb K => Gauge.test v f) ≤ N)
    (hd:(finrank K V:ℝ) ≤ N)
    (ht:(Fintype.card T:ℝ) ≤ N) :
    ∃ P:(J→ K) →ₗ[K] (J→ K),
      (∀ w,∃ x,f x = P w) ∧
      (∀ x,P (f x) = f x) ∧
      (∀ Z:Set J,(∀ t,∀ j ∈ Z,∀ i,key t i < key t j→ i ∈ Z) →
        ∀ w:J→ K,(∀ j ∈ Z,w j = 0)→ ∀ j ∈ Z,P w j = 0) ∧
      (∀ (e:Equiv.Perm J) (s:Equiv.Perm T),(∀ t j,key (s t) (e j) = key t j) →
        ∀ σ:K →+* K,(∀ x,∃ y,∀ j,σ (f x j) = f y (e j)) →
          ∀ w:J→ K,(∀ j,σ (w j) = w (e j))→ ∀ j,σ (P w j) = P w (e j)) ∧
      ∃ l,Emb.Budget l (expense N) ∧
        ∀ (v:Emb K) (w:J→ K) (b:ℝ),
          (∀ j,v.abv (w j) ≤ exp b)→ ∀ j,v.abv (P w j) ≤ exp (l v + b):= by
  let g:= (Fintype.card T:K)
  have hg:g ≠ 0:= Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let F:= g⁻¹ • (∑ t,interpolate (hk t) hf)
  let P:= f ∘ₗ F
  have app (w j) :
      P w j = g⁻¹ * ∑ t,f (interpolate (hk t) hf w) j:= by
    simp [P,F,Finset.sum_apply]
  refine ⟨P,fun w => ⟨F w,rfl⟩,?_,?_,?_,?_⟩
  · intro x
    funext j
    simp_rw [app,interp_eq]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hg _
  · intro Z hz w hw j hj
    rw [app,Finset.sum_eq_zero,mul_zero]
    intro t _
    exact vanishes (hz t) (fun i hi hi' =>
      (interp_at _ _ w ⟨i,hi⟩).trans (hw i hi')) j hj
  · intro e s he σ hσ w hw j
    rw [app,app,map_mul,map_inv₀,map_sum,show σ g = g by simp [g]]
    congr 1
    exact Fintype.sum_equiv s _ _ fun t =>
      compatible (hk t) hf (hk (s t)) e (he t) σ hσ w hw j
  choose u bu hu using (fun t => bounds (hk t) hf hc hd)
  have hone:(1:ℝ) ≤ Fintype.card T:= by exact_mod_cast Fintype.card_pos (α:= T)
  have hn:0 ≤ N:= zero_le_one.trans (hone.trans ht)
  let y (_:Unit):= g⁻¹
  have hy:affineHeight y ≤ N:= by
    change height _ ≤ _
    rw [height_inv]
    have h:= height_intCast K (Fintype.card T:ℤ)
    rw [Int.cast_natCast,Int.norm_natCast,max_eq_right hone] at h
    exact h.le.trans ((log_le_self (by positivity)).trans ht)
  have fin:= Set.finite_range y
  have bs:= Emb.Budget.sum (s:= Finset.univ) (fun t _ => bu t)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bs
  refine ⟨_,((Emb.budget_logsAff fin).mono hy).add ((Emb.budget_arch hn).add
    (bs.mono (mul_le_mul_of_nonneg_right ht (by positivity)))),fun v w b hw j => ?_⟩
  rw [app,add_assoc]
  refine v.abv_mul_le (v.abv_le_exp_logsAff fin ()) ?_
  rw [add_assoc]
  refine v.abv_sum_le_of_card (by rw [Finset.card_univ]; linarith [add_one_le_exp N])
    fun t h => (hu t v w b hw j).trans ?_
  exact exp_le_exp.mpr (add_le_add_left
    (Finset.single_le_sum (f:= fun t => u t v) (fun a _ => (bu a).nonneg v) h) b)
end OAT.Arith.Echelon
end
end

-- Curves.RCost.Height
section
section
noncomputable section
namespace OAT.Curves
namespace RCost
open Cover
section
variable {k:Type} [Field k] [CharZero k] {L:Line k} (A:Cover L)
theorem framed:Framed A:= by
  refine ⟨A.frame,fun i => (A.frame.wt_le i).trans (Nat.le_succ _),fun i => ?_⟩
  simpa [D] using A.frame.d_traceDual_W i
namespace Short
scoped instance:Frameable A:= by
  obtain ⟨F,hw,hd⟩:= framed A
  exact ⟨F,hw,fun i => by simpa only [Algebra.smul_def] using hd i⟩
end Short
end
theorem assemblyStepLift [SpectralKit]:LiftKit:= liftKit framed
namespace Short
open LaurentSeries Arith Arith.Gauge
variable {L:Line qbar} {A:Cover L} {c:qbar}
public def threshold (L:Line qbar) (e:ℕ+):Option qbar→ ℤ
  | none => -(pred L:ℤ) * e
  | some z => Polynomial.rootMultiplicity z L.d * (e:ℤ)
variable {z:Option qbar} {e:ℕ+} {j:ℤ}
theorem order_mulLow (x:A.W (D L)) (p:A.Branch (.id _) z e) :
    HasOrder (p.val (mulLow A x)) (threshold L e z):= by
  rw [mulLow,mulPunct_apply]
  cases z with
  | none =>
    apply p.hasOrder_none
    refine A.W_mono (show (L.d.natDegree:ℤ) + D L ≤ pred L by unfold pred; omega)
      (mul_mem_W (A.polynomial_mem_W fun _ => le_rfl) x.property)
  | some z =>
    rw [map_mul,punct,IsScalarTower.algebraMap_apply (Polynomial qbar) L.R A,
      p.algebraMap_apply]
    simpa [threshold,Line.order_subst_some] using
      (hasOrder_order (L.subst (.id _) (some z) e (algebraMap _ L.R L.d))).mul
        (p.hasOrder_some x.property.1)
theorem zero_H {x:A.W (B L)}
    (h:∀ z:Option qbar,(∀ w ∈ z,L.d.eval w = 0) →
      ∀ e,A.Unwinds (.id _) z e→ ∀ p:A.Branch (.id _) z e,
        HasOrder (p.val x) (threshold L e z)) :
    toH A x = 0:= by
  obtain ⟨e,he⟩:= A.exists_unwinds (.id _) none
  obtain ⟨y,hy,hx⟩:= divide_d (n:= pred L) (a:= x.val) (IsAlgClosed.splits _)
    (fun z hz => by
      obtain ⟨e,he⟩:= A.exists_unwinds (.id _) (some z)
      exact ⟨e,he,by simpa [threshold] using h (some z) (by simpa using hz) e he⟩)
    he (h none (by simp) e he)
  rw [toH,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨⟨y,by simpa [pred] using hy⟩,Subtype.ext ((Algebra.smul_def ..).symm.trans hx)⟩
public def testH (hj:j < threshold L e z) (p:A.Branch (.id _) z e) :
    H A →ₗ[qbar] qbar :=
  Submodule.liftQ _
    { toFun:= fun x => (p.val x).coeff j
      map_add':= by intro x y; rw [Submodule.coe_add,map_add,HahnSeries.coeff_add]
      map_smul':= by
        intro r x
        rw [Submodule.coe_smul_of_tower,Algebra.smul_def,map_mul,p.val.commutes]
        change (algebraMap _ _ r * p.val x).coeff j = _
        rw [← Algebra.smul_def,HahnSeries.coeff_smul,RingHom.id_apply] }
    (by
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (hasOrder_iff.mp (order_mulLow x p) j hj))
public abbrev Place:= Emb qbar
open Real
theorem detect {loss E:Place→ ℝ} (h:∀ v,A.Window c v (loss v))
    (hl:∀ v,(2 * B L + 2:ℝ) * loss v ≤ E v) :
    Detect (gh A c) E:= by
  intro S hS
  obtain ⟨x0,hx0,hne⟩:= Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨x,rfl⟩:= toH_surjective A x0
  have:= mt (zero_H (x:= x)) hne
  simp only [hasOrder_iff] at this
  push Not at this
  obtain ⟨z,hz,e,he,p0,j0,hj0,hc⟩:= this
  let P (j:ℤ):= ∃ p:A.Branch (.id _) z e,
    ∃ x,toH A x ∈ S ∧ (p.val x).coeff j ≠ 0
  have hb:∃ b,∀ j,P j→ b ≤ j:= by
    cases z with
    | none =>
      exact ⟨- (B L:ℤ) * e,fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_none y.property) j hj)⟩
    | some z =>
      exact ⟨0,fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_some y.property.1) j hj)⟩
  have hp0:P j0:= ⟨p0,x,hx0,hc⟩
  obtain ⟨j,⟨p,y,hy,hc'⟩,min⟩:= Int.exists_least_of_bdd hb ⟨j0,hp0⟩
  refine ⟨testH ((min j0 hp0).trans_lt hj0) p,⟨_,hy,hc'⟩,fun v a ha => ?_⟩
  apply le_mul_quotient (toH_surjective A) (exp_nonneg _)
  rintro b rfl
  have hm:= (gw_semi (c:= c) (v:= v)).nonneg b
  refine ((h v).leading (j:= j) b.property hm (short_gw c v b).jets hz he ?_ p).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl v)) hm)
  exact fun q => hasOrder_iff.mpr fun i hi => by
    by_contra hn
    exact hi.not_ge (min i ⟨q,b,ha,hn⟩)
public abbrev wide (A:Cover L):= twistCap L * (A.deg+1)
theorem cap_lt_wide (A:Cover L):cap A < wide A:= by
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by unfold twistCap D; omega)
public structure Book (E:Place→ ℝ) (n:ℕ):Prop where
  light:Light E
  arch_le (v):arch v (log (n+1)) ≤ E v
variable {E:Place→ ℝ} {n:ℕ}
namespace Book
variable (h:Book E n)
include h
theorem nonneg (v):0 ≤ E v :=
  (arch_nonneg v (log_nonneg (show 1 ≤ (n:ℝ)+1 by simp))).trans (h.arch_le v)
theorem mono {m:ℕ} (hm:m ≤ n):Book E m :=
  ⟨h.light,fun v => le_trans (arch_mono _ (log_le_log (by positivity) (by gcongr))) (h.arch_le v)⟩
theorem arch_lt (v) {m:ℕ} (hm:m ≤ n+1):arch v (log m) ≤ E v:= by
  rcases m.eq_zero_or_pos with rfl|hp
  · simpa using h.nonneg v
  exact le_trans (arch_mono _ (log_le_log (by positivity) (by exact_mod_cast hm))) (h.arch_le v)
theorem mean_nonneg:0 ≤ mean E:= Gauge.mean_nonneg h.light h.nonneg
theorem log_le:log (n+1) ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) h.light h.arch_le
end Book
public structure Deck (A:Cover L) (c:qbar) (E:Place→ ℝ):Prop
    extends Book E (cap A) where
  ord:Ordinary A c
  station (v):Station v A c (exp (E v))
  detect:Detect (gh A c) E
theorem fixed (hc:L.d.eval c ≠ 0) :
    ∃ F:Place→ ℝ,Light F ∧ (∀ v,0 ≤ F v) ∧
      ∀ v,Boundary (Gauge.abv v) L c 1 (len L) (exp (F v)):= by
  let d:= boundary L c 1
  let x (i:Bool × Fin (len L)):= PowerSeries.coeff i.2.val (if i.1 then d else d⁻¹)
  have hx:= Emb.budget_logsAff (Set.finite_range x)
  refine ⟨_,hx.light,hx.nonneg,fun v => ⟨?_,fun i hi => ?_,fun i hi => ?_⟩⟩
  · simpa [boundary,PowerSeries.isUnit_iff_constantCoeff,Polynomial.taylor_coeff_zero] using hc
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (true,⟨i,hi⟩)
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (false,⟨i,hi⟩)
theorem makeDeck (hc:L.d.eval c ≠ 0) (b:Book E (wide A))
    (hf:∀ v,Boundary (Gauge.abv v) L c 1 (len L) (exp (E v)))
    {loss:Place→ ℝ} (h:∀ v,A.Window c v (loss v))
    (hl:∀ v,(3 * len L) * loss v ≤ E v) :
    Deck A c E:= by
  have ord:= A.isSplitting (τ:= .id _) hc
  refine ⟨b.mono (cap_lt_wide A).le,ord,fun v => {
    ord
    frame:= framed A
    carry:= ?_
    boundary:= ⟨_,hf v⟩
    grow:= ?_
    bdry:= hf v
    size:= fun m hm => exp_le_exp.mpr (b.arch_lt v (Nat.le_succ_of_le hm))
  },detect h ?_⟩
  · refine ⟨one_le_exp (b.nonneg v),?_⟩
    by_cases hv:IsArch v
    · right
      have hv':= b.arch_le v
      rw [arch_eq hv] at hv'
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp hv')
      norm_cast
      apply Nat.le_succ_of_le
      exact Nat.mul_le_mul_right _ (by unfold len top B twistCap D; omega)
    · exact Or.inl (System.nonarch v hv)
  · intro n hn x hx M hm hs
    refine ShortJet.of_jets (fun i => ((h v).extend hx hm hs.jets _ i).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_trans
        (mul_le_mul_of_nonneg_right ?_ (h v).nonneg) (hl v))) hm))
    exact_mod_cast show 2*n+len L+1 ≤ 3*len L by omega
  · exact fun v => le_trans (mul_le_mul_of_nonneg_right (by unfold len top; push_cast; linarith)
      (h v).nonneg) (hl v)
public structure Joint (A T:Cover L) (c:qbar) (E:Place→ ℝ):Prop
    extends Book E (cap A * cap T) where
  lhs:Deck A c E
  rhs:Deck T c E
theorem log_wide (A T:Cover L) :
    log (↑(wide A * wide T) + 1) ≤
      2 * log (twistCap L + 1) + 2 * log (A.deg + T.deg + 2):= by
  let s:= (twistCap L:ℝ) + 1
  let r:= (A.deg:ℝ) + T.deg + 2
  have ha:(wide A:ℝ) + 1 ≤ s*r:= by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ht:(wide T:ℝ) + 1 ≤ s*r:= by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs:0 < s:= by unfold s; positivity
  have hr:0 < r:= by unfold r; positivity
  rw [← mul_add,← log_mul hs.ne' hr.ne',two_mul,← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) (le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity)))
  push_cast; nlinarith
theorem exists_joint [WindowKit] (hc:L.d.eval c ≠ 0) :
    ∃ C:ℝ,1 ≤ C ∧ ∀ A T:Cover L,A.SplitBy T→ T.Regular →
      ∃ E,Joint A T c E ∧ mean E ≤ C * log (A.deg + T.deg + 2):= by
  obtain ⟨F,hF,hF0,hFv⟩:= fixed hc
  obtain ⟨C,hC,win⟩:= WindowKit.bound L c hc
  let K:= (3:ℝ) * len L
  have hK:0 ≤ K:= by unfold K; positivity
  let a:= mean F + 2 * log (twistCap L + 1)
  have ha:0 ≤ a:= add_nonneg (mean_nonneg hF hF0)
    (mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_left (by positivity))))
  have h2:0 < log 2:= log_pos (by norm_num)
  refine ⟨2 + a / log 2 + K*C,by
    have:= div_nonneg ha h2.le
    have:= mul_nonneg hK (zero_le_one.trans hC)
    linarith,fun A T hA hT => ?_⟩
  obtain ⟨loss,b,_,hw⟩:= win T.deg
  let W:= wide A * wide T
  let s:= log (W+1)
  have hs (v:Place):0 ≤ arch v s:= arch_nonneg v (log_nonneg (by simp))
  let E (v:Place):= F v + K * loss v + arch v s
  have hkl:= Light.const_mul K (show Light loss from b.light)
  have boo:Book E W :=
    ⟨(hF.add hkl).add (light_arch s),fun v => le_add_of_nonneg_left
      (add_nonneg (hF0 v) (mul_nonneg hK (b.nonneg v)))⟩
  have deck (S:Cover L) (hS:S.SplitBy T) (hle:wide S ≤ W) :
      Deck S c E:= by
    refine makeDeck hc (boo.mono hle) (fun v => (hFv v).mono le_rfl
      (exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hK (b.nonneg v))).trans
        (le_add_of_nonneg_right (hs v))))) (hw (hS.budget hT))
      (fun v => (le_add_of_nonneg_left (hF0 v)).trans (le_add_of_nonneg_right (hs v)))
  have pos (S:Cover L):1 ≤ wide S:= (cap_lt_wide S).trans_le' (Nat.zero_le _)
  refine ⟨E,⟨boo.mono (Nat.mul_le_mul (cap_lt_wide A).le (cap_lt_wide T).le),
    deck A hA (Nat.le_mul_of_pos_right _ (pos T)),
    deck T hT.left (Nat.le_mul_of_pos_left _ (pos A))⟩,?_⟩
  let z:= log (A.deg + T.deg + 2)
  have hz:a ≤ a / log 2 * z:= by
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))) ha
  have hl:mean loss ≤ C*z :=
    b.cost.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by simp)) (zero_le_one.trans hC))
  unfold E
  rw [mean_add (hF.add hkl) (light_arch s),mean_arch,mean_add hF hkl,mean_mul _ (show Light loss from b.light)]
  unfold s W
  unfold a z at *
  linear_combination hz + K * hl + log_wide A T
open Module Function
open scoped TensorProduct
public abbrev rankOf (V:Type) [AddCommGroup V] [Module qbar V]:= finrank qbar V
public def err (E:Place→ ℝ) (n:ℕ):= n * mean E
public abbrev costOf {V:Type} [AddCommGroup V] [Module qbar V]
    (v:Place→ V→ ℝ):= cost v
namespace Book
variable (b:Book E n)
include b
theorem err_nonneg:0 ≤ err E n:= mul_nonneg (by positivity) b.mean_nonneg
theorem scaled {m:ℕ} (hm:m ≤ n) {p x:ℝ} (hp:0 ≤ p) (hx:x ≤ p * mean E) :
    m * x ≤ p * err E n:= by
  unfold err
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hp b.mean_nonneg))
theorem scale_exp {m:ℕ} (hm:m ≤ n) (p:ℕ) :
    m * mean (fun v => (p:ℝ)*E v) ≤ p * err E n:= by
  rw [mean_mul _ b.light]
  exact b.scaled hm (by positivity) le_rfl
theorem log_small {m:ℕ} (hm:m ≤ n):log m ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) b.light
    (fun v => b.arch_lt v (Nat.le_succ_of_le hm))
theorem sized {m:ℕ} (hm:m ≤ n) {x:ℝ} (hx:x ≤ mean E) :
    m*x ≤ err E n:= by simpa using b.scaled hm zero_le_one (by simpa using hx)
variable {U V W:Type} [AddCommGroup U] [Module qbar U]
  [AddCommGroup V] [Module qbar V] [FiniteDimensional qbar V]
  [AddCommGroup W] [Module qbar W]
  {i:U →ₗ[qbar] V} {j:V →ₗ[qbar] W}
  {f:Place→ U→ ℝ} {g:Place→ V→ ℝ} {h:Place→ W→ ℝ}
section
variable (d:rankOf V ≤ n) (hf:Good f) (hg:Good g) (hh:Good h)
  (hi:Function.Injective i) (hj:Surjective j) (he:LinearMap.ker j = LinearMap.range i)
  (p q:ℕ)
include d hf hg hh hi hj he
theorem middle_le
    (hp:∀ v x,g v (i x) ≤ exp (E v)^p * f v x)
    (hq:∀ v y,quotient (g v) j y ≤ exp (E v)^q * h v y) :
    cost g ≤ cost f + cost h + (p+q:ℝ)*err E n:= by
  refine (hg.cost_exact_le_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p:ℝ)) (b.light.const_mul (q:ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  linear_combination
    b.scale_exp ((LinearMap.finrank_le_finrank_of_injective hi).trans d) p +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
theorem le_middle
    (hp:∀ v x,f v x ≤ exp (E v)^p * g v (i x))
    (hq:∀ v y,h v (j y) ≤ exp (E v)^q * g v y) :
    cost f + cost h ≤ cost g + (p+q+1:ℝ)*err E n:= by
  refine (hg.le_cost_exact_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p:ℝ)) (b.light.const_mul (q:ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  have di:= (LinearMap.finrank_le_finrank_of_injective hi).trans d
  linear_combination
    b.scale_exp di p + b.sized di (b.log_small d) +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
end
theorem detected (d:rankOf V ≤ n) (hg:Good g) (hh:Good h)
    (hj:Surjective j)
    (hq:∀ v y,h v (j y) ≤ exp (E v)^3 * g v y)
    {D:Place→ ℝ} (det:Detect g D) (bd:Light D) (hd:mean D ≤ 3 * mean E) :
    cost h ≤ cost g + 8 * err E n:= by
  let S:= LinearMap.ker j
  have hs:= hg.submodule S
  have h1:= b.le_middle d hs hg hh S.subtype_injective hj
    (Submodule.range_subtype _).symm 0 3 (by simp) hq
  have ds:= S.finrank_le.trans d
  push_cast at h1
  linear_combination h1 + (det.submodule S).le_cost hs bd +
    b.scaled ds (by norm_num) hd + b.sized ds (b.log_small ds)
end Book
theorem swap_err {d m n:ℕ} (hd:d ≤ m) (h:0 ≤ mean E) {x p:ℝ}
    (hp:0 ≤ p) (hx:x ≤ p * err E n) :
    d*x ≤ p*err E (m*n):= by
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold err
  rw [Nat.cast_mul,mul_left_comm,← mul_assoc (d:ℝ)]
  gcongr
theorem swap_err' {d m n:ℕ} (hd:d ≤ n) (h:0 ≤ mean E) {x p:ℝ}
    (hp:0 ≤ p) (hx:x ≤ p * err E m) :
    d*x ≤ p*err E (m*n) :=
  Nat.mul_comm n m ▸ swap_err hd h hp hx
theorem len_twist (L:Line qbar):len L ≤ twistCap L:= by
  unfold len top B twistCap D
  omega
public abbrev wc (A:Cover L) (c:qbar) (n:ℕ):= costOf (gw A c n)
public abbrev base (A:Cover L) (c:qbar):= wc A c (D L)
namespace Deck
variable (a:Deck A c E)
include a
theorem good (n):Good (P:= Place) (gw A c n):= gw_good Place a.ord n
theorem hgood:Good (P:= Place) (gh A c):= gh_good Place a.ord
theorem transport (hn:D L ≤ n) (hl:n < len L) :
    wc A c n - base A c ≤ 7 * err E (cap A) ∧
    base A c - wc A c n ≤ 2 * err E (cap A):= by
  let j:= n - D L
  have e:j + D L = n:= Nat.sub_add_cancel hn
  have ez:(j:ℤ) + D L = n:= by omega
  have hi:= A.Wshift_injective c j ez.le
  have he:= A.frame.ker_Wjets a.ord ez
  have hj:Surjective (A.Wjets n c j):= A.frame.Wjets_surjective a.ord fun i => by
    have:= A.frame.wt_le i
    unfold D at e; omega
  have dn:= dim_bound A (hl.trans_le (len_twist L))
  have dj:= (LinearMap.finrank_le_finrank_of_surjective hj).trans dn
  rw [finrank_fintype_fun_eq_card] at dj
  unfold base wc costOf
  constructor
  · have h:= a.middle_le dn (a.good _) (a.good _) good_sup hi hj he 0 7
      (fun v x => by rw [pow_zero,one_mul,gw_shift v e])
      (fun v y => by
        obtain ⟨x,rfl,hx⟩:= (a.station v).jets_lift hl e.le y
        exact (gw_semi.quotient_le _ _).trans hx)
    simp only [Nat.cast_zero,Nat.cast_ofNat] at h
    linear_combination h + cost_sup_le_zero (P:= Place) (ι:= J A c j)
  · have h:= a.le_middle dn (a.good _) (a.good _) good_sup hi hj he 0 0
      (fun v x => by rw [pow_zero,one_mul,gw_shift v e])
      (fun v x => by rw [pow_zero,one_mul]; exact gw_jets v (by omega) x)
    simp only [Nat.cast_zero] at h
    linear_combination h + le_cost_sup (P:= Place) (ι:= J A c j) + a.sized dj (a.log_small dj)
theorem longer (hn:D L ≤ n) (hl:n < len L) {l:ℕ}
    (hl₁:n < l) (hl₂:l ≤ len L) :
    jetCost A c n l ≤ base A c + 8 * err E (cap A):= by
  refine ((jetGauge_good Place a.ord hl₁).cost_le_add (a.good _) a.light
    (fun v => (a.station v).gw_long hl hl₂)).trans ?_
  linear_combination (a.transport hn hl).1 +
    a.sized (dim_bound A (hl.trans_le (len_twist L))) le_rfl
end Deck
theorem b_len (L:Line qbar):B L < len L:= by unfold len top; omega
theorem d_b (L:Line qbar):D L ≤ B L:= Nat.le_add_right ..
theorem b_cap (L:Line qbar):B L < twistCap L:= (b_len L).trans_le (len_twist L)
theorem Deck.boundary_cost (a:Deck A c E) :
    costOf (gh A c) ≤ 11 * err E (cap A):= by
  have h:= a.le_middle (dim_bound A (b_cap L)) (a.good (D L)) (a.good _) a.hgood
    (mulPunct_injective A le_rfl) (toH_surjective A) (Submodule.ker_mkQ _) 3 0
    (fun v => (a.station v).le_punct _ (b_len L))
    (fun v x => by rw [pow_zero,one_mul]; exact gw_semi.quotient_le _ _)
  simp only [Nat.cast_ofNat,Nat.cast_zero] at h
  linear_combination h + (a.transport (d_b L) (b_len L)).1
namespace Joint
variable {T:Cover L} {f:Fin A.deg→ A →ₐ[L.R] T}
variable (b:Joint A T c E)
include b
theorem igood (f:Fin A.deg→ A →ₐ[L.R] T):Good (P:= Place) (gi f c) :=
  gi_good Place f b.rhs.ord
theorem egood (hc:Contains f):Good (P:= Place) (hc.ge c) :=
  hc.ge_good Place b.rhs.ord
theorem edge_cost (hc:Contains f) :
    costOf (hc.ge c) ≤ 30 * err E (cap A * cap T):= by
  obtain ⟨e,s,he⟩:= hc.edge_descent
  have ha:= b.lhs.hgood
  have ht:= b.rhs.hgood
  have d:= b.lhs.detect.tensor b.rhs.detect ha ht
  refine (b.detected (dim_H_tensor A T) (ha.tensor ht) (b.egood hc) s
    (fun v => (b.lhs.station v).descent_le (b.rhs.station v) hc e he)
    d ((b.light.add b.light).add (light_arch _)) ?_).trans ?_
  · rw [mean_add (b.light.add b.light) (light_arch _),mean_add b.light b.light,mean_arch]
    linear_combination b.rhs.log_small (dim_H T)
  · linear_combination (ha.cost_tensor ht).1 +
      swap_err' (dim_H T) b.mean_nonneg (by norm_num) b.lhs.boundary_cost +
      swap_err (dim_H A) b.mean_nonneg (by norm_num) b.rhs.boundary_cost
theorem image_cost (hc:Contains f) :
    costOf (gi f c) ≤ A.deg * base T c + 40 * err E (cap A * cap T):= by
  have gm:= b.rhs.good (mid L)
  have h:= b.middle_le (dim_image f) gm.copies (b.igood f) (b.egood hc)
    hc.bulk_injective hc.toEdge_surjective (Submodule.ker_mkQ _) 3 0
    (fun v => Station.bulk_le (b.rhs.station v) hc)
    (fun v z => by rw [pow_zero,one_mul])
  simp only [Nat.cast_ofNat,Nat.cast_zero] at h
  have hh:= (gm.cost_copies (κ:= Fin A.deg)).1
  rw [Fintype.card_fin] at hh
  have t:= (b.rhs.transport (n:= mid L) (Nat.le_add_left ..)
    (by unfold mid len top B; omega)).1
  have hd:A.deg ≤ cap A:= Nat.le_mul_of_pos_left _ (by unfold twistCap D; omega)
  linear_combination h + hh + b.edge_cost hc + swap_err hd b.mean_nonneg (by norm_num) t
theorem tw_good (n:ℕ):Good (P:= Place) (gtw A T c n) :=
  gtw_good Place b.lhs.ord b.rhs.ord n
theorem along (hf:Splits f) :
    costOf (gtw A T c (B L)) ≤
      costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T):= by
  let u:= Classical.ofNonempty (α:= Place)
  have h:= b.middle_le (dim_TW A T (b_cap L)) (b.tw_good (pred L)) (b.tw_good (B L)) (b.igood f)
    ((b.lhs.station u).diff_injective (b.rhs.station u))
    (show Surjective (onto f) from LinearMap.surjective_rangeRestrict _)
    ((b.lhs.station u).ker_onto (b.rhs.station u) hf) 2 12
    (fun v => (b.lhs.station v).diff_le (b.rhs.station v) (b_len L))
    (fun v y => by
      obtain ⟨x,rfl,hx⟩:= (b.lhs.station v).onto_lift (b.rhs.station v) hf y
      exact (((b.tw_good (B L)).seminorm v).quotient_le _ _).trans hx)
  simp only [Nat.cast_ofNat] at h
  linear_combination h + b.image_cost (contains f hf)
public def term (A T:Cover L) (c:qbar) (n:ℕ) :=
  rankOf (T.W n) * base A c + rankOf (A.W n) * base T c
theorem approx_term (hn:D L ≤ n) (hl:n < len L) :
    costOf (gtw A T c n) - term A T c n ≤ 14 * err E (cap A * cap T) ∧
    term A T c n - costOf (gtw A T c n) ≤ 5 * err E (cap A * cap T):= by
  have a:= b.lhs.transport hn hl
  have t:= b.rhs.transport hn hl
  have l:= hl.trans_le (len_twist L)
  have d:= dim_TW A T l
  have h:= (b.lhs.good n).cost_tensor (b.rhs.good n)
  unfold term
  constructor
  · linear_combination h.1 +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.1 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.1
  · linear_combination h.2 + b.sized d (b.log_small d) +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.2 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.2
theorem diagonal (hf:Splits f) :
    T.deg * base A c ≤ 73 * err E (cap A * cap T):= by
  have hp:D L ≤ pred L:= Nat.le_add_right ..
  have jump (A:Cover L):rankOf (A.W (B L)) = rankOf (A.W (pred L)) + A.deg:= by
    have:= dim_jump A (pred L) 1 hp
    rw [one_mul] at this
    exact this
  have e:term A T c (B L) - term A T c (pred L) =
      T.deg * base A c + A.deg * base T c:= by
    rw [term,term,jump,jump]
    simp only [Nat.cast_add]
    ring
  linear_combination b.along hf + (b.approx_term (d_b L) (b_len L)).2 +
    (b.approx_term hp ((Nat.lt_succ_self _).trans (b_len L))).1 - e
end Joint
theorem joint_bound {T:Cover L} (b:Joint A T c E) (hf:A.SplitBy T) (hT:T.Regular)
    (hn:D L ≤ n) (hl:n < len L) {l:ℕ} (hl₁:n < l) (hl₂:l ≤ len L) :
    jetCost A c n l ≤ ((73 * twistCap L + 8) * twistCap L) * A.deg * mean E:= by
  obtain ⟨f,hf⟩:= hf
  have d:= b.diagonal hf
  have t:= b.lhs.longer hn hl hl₁ hl₂
  have ht:0 < (T.deg:ℝ):= by exact_mod_cast Nat.pos_of_ne_zero hT.right
  unfold err cap at d t
  simp only [Nat.cast_mul] at d t ⊢
  apply le_of_mul_le_mul_left _ ht
  linear_combination d + (T.deg:ℝ) * t
theorem assemblyStepHeight [WindowKit]:DetCost where
  spec L c hc:= by
    obtain ⟨C,hC,h⟩:= exists_joint hc
    let K:= ((73:ℝ) * twistCap L + 8) * twistCap L
    have ht:1 ≤ (twistCap L:ℝ):= by
      exact_mod_cast show 1 ≤ twistCap L by unfold twistCap D; omega
    have hk:1 ≤ K:= one_le_mul_of_one_le_of_one_le (by linarith) ht
    refine ⟨K*C,one_le_mul_of_one_le_of_one_le hk hC,?_⟩
    intro A T hf hT n hn hn' l hl hl'
    obtain ⟨E,b,hE⟩:= h A T hf hT
    have e:len L = 4 * (L.d.natDegree + 1) + 2:= by unfold len top B D; omega
    refine (joint_bound b hf hT hn (by omega) hl (by omega)).trans ?_
    have hk':0 ≤ K:= zero_le_one.trans hk
    change K * _ * _ ≤ _
    linear_combination (K * A.deg) * hE
end Short
end RCost
end OAT.Curves
end
end
end

-- Curves.Taylor.Economy
section
noncomputable section
namespace OAT.Curves.Cover.Economy
open Arith Real
variable {M:Line qbar} {B:Cover M} {c:qbar} {D:ℕ}
public abbrev Slot (B:Cover M) (c:qbar):= B.Fiber (.id qbar) c
public abbrev Vec (B:Cover M) (c:qbar):= Slot B c→ qbar
public abbrev Idx (B:Cover M) (c:qbar) (D:ℕ):= Slot B c × Fin (D+1)
public abbrev Jet (B:Cover M) (c:qbar) (D:ℕ):= Idx B c D→ qbar
public def val (c:qbar):B →ₗ[qbar] Vec B c where
  toFun x p:= p.val x
  map_add' _ _:= by ext; simp
  map_smul' _ _:= by ext; simp [Sol.map_smul]
public abbrev j (c:qbar) (D:ℕ):B →ₗ[qbar] Jet B c D:= B.jets c (D+1)
public def head:Jet B c D →ₗ[qbar] Vec B c:= LinearMap.pi fun p => LinearMap.proj (p,0)
theorem head_j (x:B):head (j c D x) = val c x:= by
  funext p
  change B.jets c _ x (p,0) = p.val x
  simp [jets_apply]
public structure Symm (B:Cover M) (c:qbar) where
  σ:qbar →+* qbar
  e:Equiv.Perm (Slot B c)
namespace Symm
variable (s:Symm B c)
public def idx (D:ℕ):Equiv.Perm (Idx B c D):= s.e.prodCongr (Equiv.refl _)
public def fixed (x:Vec B c):= ∀ p,s.σ (x p) = x (s.e p)
public def preserved (x:Jet B c D):= ∀ i,s.σ (x i) = x (s.idx D i)
public def preserves (P:Jet B c D →ₗ[qbar] Jet B c D) :=
  ∀ w,s.preserved w→ s.preserved (P w)
end Symm
public def cheap (v:Emb qbar) (b:ℝ) {I:Type} (x:I→ qbar) :=
  ∀ i,v.abv (x i) ≤ exp b
theorem cheap.mono {v:Emb qbar} {a b:ℝ} {I:Type} {x:I→ qbar}
    (h:cheap v a x) (hab:a ≤ b):cheap v b x :=
  fun i => (h i).trans (exp_le_exp.mpr hab)
section Combining
public abbrev Proj (B:Cover M) (c:qbar) (D:ℕ) :=
  Jet B c (2*D) →ₗ[qbar] Jet B c (2*D)
public structure Good (P:Proj B c D) (l:Emb qbar→ ℝ):Prop where
  ok:M.d.eval c ≠ 0
  nonneg:∀ v,0 ≤ l v
  image w:∃ x ∈ B.W D,j c (2*D) x = P w
  id {x}:x ∈ B.W D→ P (j c (2*D) x) = j c (2*D) x
  tri (k:ℕ) (u w:Jet B c (2*D)) :
    (∀ i:Idx B c (2*D),i.2.val < k→ u i = w i) →
    ∀ i:Idx B c (2*D),i.2.val < k→ P u i = P w i
  cost v b w:cheap v b w→ cheap v (l v + b) (P w)
public abbrev Lift (B:Cover M) (c:qbar) (D:ℕ) :=
  Vec B c →ₗ[qbar] Jet B c D
public structure Partial (P:Proj B c D) (m:ℕ) (l:Emb qbar→ ℝ)
    (H:Lift B c D):Prop where
  image w:∃ x ∈ B.W m,j c D x = H w
  lead {x}:x ∈ B.W m→ head (H (val c x)) = val c x
  fixed (s:Symm B c):s.preserves P→ ∀ w,s.fixed w→ s.preserved (H w)
  cost v b w:cheap v b w→ cheap v (l v + b) (H w)
public def inject (k:ℕ):Vec B c →ₗ[qbar] Jet B c D where
  toFun w i:= if i.2.val = k then w i.1 else 0
  map_add' _ _:= by funext i; by_cases h:i.2.val = k <;> simp [h]
  map_smul' _ _:= by ext; simp
variable {P:Proj B c D} {l:Emb qbar→ ℝ} (h:Good P l)
include h
theorem partial_lift {m:ℕ} (hm:m ≤ D) :
    ∃ H,Partial P m l H:= by
  let k:= D-m
  let e (i:Idx B c D):Idx B c (2*D):= (i.1,⟨k+i.2,by omega⟩)
  refine ⟨LinearMap.pi (fun i => (LinearMap.proj (e i)).comp (P.comp (inject k))),
    ?_,?_,?_,?_⟩
  · intro w
    obtain ⟨y,hy,eq⟩:= h.image (inject k w)
    have hz:B.jets c k y = 0:= by
      funext i
      change j c (2*D) y (i.1,⟨i.2,by omega⟩) = 0
      rw [eq,h.tri k (inject k w) 0 (fun u hu => if_neg hu.ne),map_zero]
      rfl
      exact i.2.2
    obtain ⟨x,hx,rfl⟩:= (B.frame.jets_zero_iff (B.isSplitting h.ok) hy).mp hz
    rw [show (D:ℤ)-k = m by omega] at hx
    refine ⟨x,hx,funext fun i => ?_⟩
    change _ = P (inject k w) (e i)
    rw [← eq]
    dsimp only [j]
    rw [jets_shift]
    simp [e,jets_apply]
  · intro x hx
    let y:= (B.t-algebraMap qbar B c)^k * x
    have hy:y ∈ B.W D :=
      B.W_mono (by omega:(k:ℤ)+m ≤ D) (mul_mem_W (B.shift_mem c k) hx)
    have hs:∀ i:Idx B c (2*D),i.2.val < k+1 →
        inject k (val c x) i = j c (2*D) y i:= by
      rintro ⟨p,n⟩ hn
      dsimp only [j,y]
      rw [jets_shift]
      change (if n.val = k then p.val x else 0) = if k ≤ n.val then _ else _
      change n.val < k+1 at hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | hi
      · rw [if_neg hl.ne,if_neg (not_le.mpr hl)]
      · rw [if_pos hi,if_pos hi.ge]
        simp [jets_apply,hi]
    funext p
    change P (inject k (val c x)) (e (p,0)) = _
    have hi:(e (p,0)).2.val < k+1:= by simp [e]
    rw [h.tri _ _ _ hs _ hi,h.id hy,← hs _ hi]
    exact if_pos (by simp [e])
  · intro s hp w hw i
    refine hp (inject k w) ?_ (e i)
    intro u
    change s.σ (if u.2.val = k then w u.1 else 0) =
      if u.2.val = k then w (s.e u.1) else 0
    split
    · exact hw _
    · exact map_zero _
  · intro v b w hw i
    refine h.cost _ _ (inject k w) ?_ (e i)
    intro u
    change v.abv (if u.2.val = k then w u.1 else 0) ≤ _
    split
    · exact hw _
    · rw [map_zero]; exact exp_nonneg _
public def running (l:Emb qbar→ ℝ) (m:ℕ) (v:Emb qbar) :=
  m * (l v + 2*v.arch (log 2))
public structure Fit (P:Proj B c D) (m:ℕ) (l:Emb qbar→ ℝ) (J:Lift B c D):Prop where
  image w:∃ x ∈ B.W ((m:ℤ) - 1),j c D x = J w
  filtered (i:ℕ) (hi:i < m) (x:B) (hx:x ∈ B.W i) :
    head (J (val c x)) = val c x ∧ ∃ y ∈ B.W i,j c D y = J (val c x)
  fixed (s:Symm B c):s.preserves P→ ∀ w,s.fixed w→ s.preserved (J w)
  cost v w:cheap v 0 w→ cheap v (running l m v) (J w)
theorem fit (m:ℕ) (hm:m ≤ D+1):∃ J,Fit P m l J:= by
  induction m with
  | zero =>
    refine ⟨0,fun w => ⟨0,Submodule.zero_mem _,by simp⟩,fun i hi => by omega,?_,?_⟩
    · exact fun s _ w _ i => map_zero _
    · intro v w _ i; simp; exact (exp_pos _).le
  | succ m ih =>
    obtain ⟨J,hJ⟩:= ih (by omega)
    obtain ⟨H,hH⟩:= partial_lift h (by omega:m ≤ D)
    let F:= J + H.comp (LinearMap.id - head.comp J)
    have app (w):F w = J w + H (w - head (J w)):= rfl
    have step (w):∃ x ∈ B.W m,j c D x = J w:= by
      obtain ⟨x,hx,e⟩:= hJ.image w
      exact ⟨x,B.W_mono (by omega) hx,e⟩
    have img (w):∃ x ∈ B.W m,j c D x = F w:= by
      obtain ⟨x,hx,e⟩:= step w
      obtain ⟨y,hy,e'⟩:= hH.image (w - head (J w))
      exact ⟨x+y,(B.W _).add_mem hx hy,by rw [map_add,e,e',app]⟩
    refine ⟨F,by simpa using img,?_,?_,?_⟩
    · intro i hi x hx
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
      · have hs:= hJ.filtered _ hi' x hx
        rw [app,hs.1,sub_self,map_zero,add_zero]
        exact hs
      · refine ⟨?_,img _⟩
        obtain ⟨y,hy,e⟩:= step (val c x)
        rw [app,← e,map_add,head_j,← map_sub,hH.lead ((B.W _).sub_mem hx hy),
          map_sub,add_sub_cancel]
    · intro s hp w hw i
      have u:= hJ.fixed s hp w hw
      rw [app,Pi.add_apply,Pi.add_apply,map_add,u i]
      congr 1
      refine hH.fixed s hp _ ?_ i
      intro p
      rw [Pi.sub_apply,Pi.sub_apply,map_sub,hw p]
      exact congrArg (_ - ·) (u (p,0))
    · intro v w hw i
      have u:= hJ.cost v w hw
      have t:= v.arch_nonneg (log_nonneg (by norm_num:(1:ℝ) ≤ 2))
      have:= h.nonneg v
      have hw':= hw.mono (by unfold running; positivity:0 ≤ running l m v)
      have diff:cheap v (v.arch (log 2) + running l m v) (w - head (J w)) :=
        fun p => v.abv_sub_le (hw' p) (u (p,0))
      rw [app,Pi.add_apply,show running l (m+1) v =
        v.arch (log 2) + (l v + (v.arch (log 2) + running l m v)) by
          unfold running; push_cast; ring]
      exact v.abv_add_le (u.mono (by linarith) i) (hH.cost _ _ _ diff i)
end Combining
variable {k:Type} [Field k] {L:Line k} {A T:Cover L}
  {ρ:k →+* qbar} (u:Change ρ A B)
public abbrev Fix (ρ:k →+* qbar) :=
  {σ:qbar →+* qbar // σ.comp ρ = ρ}
section Galois
theorem rational [CharZero k] {x:qbar} (h:∀ σ:Fix ρ,σ.val x = x) :
    ∃ a,ρ a = x:= by
  let:= ρ.toAlgebra
  have:Algebra.IsAlgebraic k qbar:= .tower_top (K:= ℚ) k
  have:Normal k qbar:= ⟨fun _ => IsAlgClosed.splits _⟩
  have:IsGalois k qbar:= ⟨⟩
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:= k) x).mpr fun σ =>
    h ⟨σ.toAlgHom.toRingHom,RingHom.ext (fun a => σ.commutes a)⟩
variable (a:k) (σ:Fix ρ)
public def labels:Slot B (ρ a) ≃ A.Fiber ρ (ρ a):= u.fiber (.id _) (ρ a)
public def act (A:Cover L):Equiv.Perm (A.Fiber ρ (ρ a)) :=
  A.mapFiberOf σ.val σ.property (RingHom.congr_fun σ.property a)
theorem act_apply (p:A.Fiber ρ (ρ a)) (x:A) :
    (act a σ A p).val x = σ.val (p.val x):= mapFiberOf_apply ..
public def action:Symm B (ρ a) where
  σ:= σ.val
  e:= labels u a |>.trans (act a σ A) |>.trans (labels u a).symm
theorem action_e (p:Slot B (ρ a)) :
    labels u a ((action u a σ).e p) = act a σ A (labels u a p) :=
  Equiv.apply_symm_apply ..
theorem fixed_val (x:A):(action u a σ).fixed (val (ρ a) (u x)):= by
  intro p
  change σ.val ((labels u a p).val x) = (labels u a _).val x
  rw [action_e,act_apply]
variable [CharZero k] (m:ℕ)
public def basis:Module.Basis (A.frame.WIdx m) qbar (B.W m) :=
  (u.frame A.frame).WBasis m
theorem basis_image (i):basis u m i = u.WMap m (A.frame.WBasis m i) :=
  u.WBasis_frame ..
public abbrev wj (c:qbar) (m D:ℕ):B.W m →ₗ[qbar] Jet B c D :=
  B.Wjets m c (D+1)
theorem preserved_basis (i):(action u a σ).preserved
    (wj (ρ a) m D (basis u m i)):= by
  intro z
  rw [basis_image]
  change σ.val (B.jets _ _ (u _) z) = B.jets _ _ (u _) ((action u a σ).idx D z)
  simp only [jets_apply,coeff_taylor,Change.hasse_map]
  exact fixed_val u a σ _ z.1
theorem moved (x:B.W m) :
    ∃ y:B.W m,
      (∀ z,σ.val (wj (ρ a) m D x z) = wj (ρ a) m D y ((action u a σ).idx D z)) ∧
      ∀ i,σ.val ((basis u m).repr x i) = (basis u m).repr y i:= by
  let b:= basis u m
  let y:= b.equivFun.symm (fun i => σ.val (b.repr x i))
  have yc (i):σ.val (b.repr x i) = b.repr y i :=
    congrFun (b.equivFun.apply_symm_apply (fun i => σ.val (b.repr x i))).symm i
  refine ⟨y,fun z => ?_,yc⟩
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr y]
  rw [map_sum,Finset.sum_apply,map_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    map_mul,yc,show σ.val (wj _ _ _ (b i) z) = _ from preserved_basis u a σ m i z]
theorem wj_inj (hc:M.d.eval c ≠ 0) (hm:m ≤ D) :
    Function.Injective (wj (B:= B) c m D) :=
  B.frame.Wjets_injective (B.isSplitting hc) (by omega)
theorem descend (hc:M.d.eval (ρ a) ≠ 0) (hm:m ≤ D)
    (x:B.W m)
    (h:∀ σ,(action u a σ).preserved (wj (ρ a) m D x)) :
    ∃ x' ∈ A.W m,u x' = x:= by
  have fixed (i) (σ:Fix ρ) :
      σ.val ((basis u m).repr x i) = (basis u m).repr x i:= by
    obtain ⟨y,hy,yc⟩:= moved (D:= D) u a σ m x
    have e:x = y:= (wj_inj m hc hm) (by
      funext z
      obtain ⟨z,rfl⟩:= ((action u a σ).idx D).surjective z
      exact (h σ z).symm.trans (hy z))
    rw [yc,← e]
  choose s hs using (fun i => rational (fixed i))
  let x':= ∑ i,s i • A.frame.WBasis m i
  have e:u.WMap m x' = x:= by
    simp only [x',map_sum,LinearMap.map_smulₛₗ,hs,← basis_image]
    exact (basis u m).sum_repr x
  exact ⟨_,x'.property,congrArg Subtype.val e⟩
end Galois
variable (a:k)
section Extract
variable [CharZero k]
theorem choose_frame {P:Proj B (ρ a) D} {l:Emb qbar→ ℝ} {J:Lift B (ρ a) D}
    (hc:M.d.eval (ρ a) ≠ 0) (hD:M.d.natDegree ≤ D)
    (hp:∀ σ,(action u a σ).preserves P) (hj:Fit P (D+1) l J) :
    ∃ F:A.Frame (Fin A.deg),∀ i,j (ρ a) D (u (F i)) = J (val (ρ a) (u (F i))):= by
  let S (n:ℕ):= {x:A | x ∈ A.W n ∧ (n ≤ D→ val (ρ a) (u x) ≠ 0 →
    j (ρ a) D (u x) = J (val (ρ a) (u x)))}
  have span (n):Submodule.span k (S n) = A.W n:= by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) fun x hx => ?_
    by_cases hn:n ≤ D
    swap
    · exact Submodule.subset_span ⟨hx,fun h => (hn h).elim⟩
    obtain ⟨lead,y,hy,eq⟩:= hj.filtered n (by omega) (u x) (u.W_iff.mpr hx)
    have inv (σ):(action u a σ).preserved (j (ρ a) D y):= by
      rw [eq]
      exact hj.fixed _ (hp σ) _ (fixed_val u a σ x)
    obtain ⟨z,hz,hzy⟩:= descend u a n hc hn ⟨y,hy⟩ inv
    change u z = y at hzy
    subst y
    rw [← eq,head_j] at lead
    have h1:z ∈ S n:= ⟨hz,fun _ _ => by rw [eq,lead]⟩
    have h2:x-z ∈ S n:= ⟨(A.W _).sub_mem hx hz,fun _ h =>
      (h (by rw [map_sub,map_sub,lead,sub_self])).elim⟩
    rw [← sub_add_cancel x z]
    exact Submodule.add_mem _ (Submodule.subset_span h2) (Submodule.subset_span h1)
  obtain ⟨F,hF⟩:= A.exists_frame_mem S span
  refine ⟨F,fun i => (hF i).2 (((u.frame F).wt_le i).trans hD) ?_⟩
  let b:= (B.isSplitting hc).basis (u.frame F).toBasis
  have e:b i = val (ρ a) (u (F i)):= by
    funext p
    change b i p = p.val _
    simp only [b,IsSplitting.basis_apply]
    rw [Change.frame_apply]
  rw [← e]
  exact b.ne_zero i
end Extract
variable [CharZero k]
theorem project (hs:A.SplitBy T) (hT:T.Regular)
    (hc:M.d.eval (ρ a) ≠ 0)
    {N:ℝ} (cost:RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim:(Module.finrank qbar (B.W D):ℝ) ≤ N)
    (deg:(T.deg:ℝ) ≤ N) :
    ∃ (P:Proj B (ρ a) D),∃ l,
      Good P l ∧ (∀ σ,(action u a σ).preserves P) ∧ Emb.Budget l (Echelon.expense N):= by
  obtain ⟨f,hf⟩:= hs
  have ha:L.d.eval₂ ρ (ρ a) ≠ 0 :=
    (u.line.eval₂_d (.id _) _).symm.trans_ne hc
  have:Nonempty (T.Fiber ρ (ρ a)) :=
    Fintype.card_pos_iff.mp (by rw [T.card_fiber ha]; exact Nat.pos_of_ne_zero hT.2)
  let enum (t:T.Fiber ρ (ρ a)):Fin A.deg ≃ A.Fiber ρ (ρ a) :=
    Equiv.ofBijective _ (hf t)
  let label t:= (labels u a).trans (enum t).symm
  let key t (z:Idx B (ρ a) (2*D)):= toLex (z.2.val,label t z.1)
  have hk (t):Function.Injective (key t):= by
    intro i j e
    obtain ⟨a,b⟩:= Prod.mk.inj (toLex.injective e)
    exact Prod.ext ((label t).injective b) (Fin.ext a)
  obtain ⟨P,img,retr,tri,fixed,l,b,cheap⟩:= Echelon.exists_projection key hk
    (wj (ρ a) D (2*D)) (wj_inj D hc (by omega)) cost dim
    (by rwa [T.card_fiber ha])
  refine ⟨P,l,⟨hc,b.nonneg,fun w => ?_,fun hx => retr ⟨_,hx⟩,?_,fun v b w => cheap v w b⟩,?_,b⟩
  · obtain ⟨x,hx⟩:= img w
    exact ⟨x,x.property,hx⟩
  · intro m v w h i hi
    rw [← sub_eq_zero,← Pi.sub_apply,← map_sub]
    refine tri {i | i.2.val < m} ?_ _ (fun j hj => sub_eq_zero.mpr (h j hj)) i hi
    intro t j hj i hij
    rcases Prod.Lex.toLex_lt_toLex.mp hij with hij | ⟨hij,_⟩
    · exact lt_trans hij hj
    · exact lt_of_eq_of_lt hij hj
  · intro σ
    refine fixed ((action u a σ).idx _) (act a σ T) ?_ σ.val ?_
    · have h (t p):label (act a σ T t) ((action u a σ).e p) = label t p:= by
        dsimp only [label]
        rw [Equiv.trans_apply,action_e,Equiv.trans_apply]
        obtain ⟨i,he⟩:= (enum t).surjective (labels u a p)
        rw [← he,Equiv.symm_apply_apply,Equiv.symm_apply_eq]
        apply Subtype.ext
        refine Sol.ext fun x => ?_
        rw [act_apply]
        exact (act_apply a σ t (f i x)).symm
      intro t i
      exact congrArg (fun x => toLex (i.2.val,x)) (h t i.1)
    · intro x
      obtain ⟨y,hy,_⟩:= moved (D:=2*D) u a σ D x
      exact ⟨y,hy⟩
theorem economical (hs:A.SplitBy T) (hT:T.Regular)
    (hc:M.d.eval (ρ a) ≠ 0) (hD:M.d.natDegree ≤ D)
    {N:ℝ} (cost:RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim:(Module.finrank qbar (B.W D):ℝ) ≤ N)
    (deg:(T.deg:ℝ) ≤ N) :
    ∃ F:A.Frame (Fin A.deg),∃ l,
      Emb.Budget l ((D+1) * (Echelon.expense N + 2 * log 2)) ∧
      ∀ (v:Emb qbar) (b:Fin A.deg→ qbar),
        let x:= ∑ i,b i • u (F i)
        (∀ p:B.Fiber (.id _) (ρ a),v.abv (p.val x) ≤ 1) →
        ∀ j,v.abv (B.jets (ρ a) (D+1) x j) ≤ exp (l v):= by
  obtain ⟨P,l,h,p,b⟩:= project u a hs hT hc cost dim deg
  obtain ⟨J,hj⟩:= fit h _ le_rfl
  obtain ⟨F,hF⟩:= choose_frame u a hc hD p hj
  refine ⟨F,running l (D+1),?_,?_⟩
  · rw [← Nat.cast_add_one]
    exact (b.add ((Emb.budget_arch (log_nonneg (by norm_num))).mul
      (by norm_num))).mul (Nat.cast_nonneg _)
  · intro v b x hx
    change cheap _ _ (j (ρ a) D x)
    have e:j (ρ a) D x = J (val (ρ a) x):= by
      simp only [x,map_sum,map_smul,hF]
    rw [e]
    exact hj.cost v _ (fun p => (hx p).trans (exp_zero).ge)
end OAT.Curves.Cover.Economy
end
end

-- Curves.Taylor.TransferProof
section
noncomputable section
namespace OAT.Curves.Cover.TransferProof
open Arith Real PowerSeries
open scoped Classical
variable {k:Type} [Field k] {L:Line k} {A:Cover L}
public abbrev Frames (A:Cover L):= A.Frame (Fin A.deg)
public def mk (F:Frames A):A.Transfer where
  u b i:= if b then A.traceDual F.toBasis i else F i
  dual ι _ hx b i j:= by
    cases b
    · exact (A.isSplitting hx).coord F.toBasis i j
    · simpa [mul_comm,eq_comm] using (A.isSplitting hx).coord F.toBasis j i
variable {ρ:k →+* qbar} {c:qbar}
public abbrev degree (M:Line qbar):= M.d.natDegree + 1
public def factor (M:Line qbar) (c:qbar):PowerSeries qbar:= Polynomial.taylor c M.d
public def core (T:A.Transfer) (b:Bool) (p q:A.Fiber ρ c):PowerSeries qbar :=
  factor (L.map ρ) c ^ b.toNat * T.series b p.val q.val
public def seed (T:A.Transfer) (ρ:k →+* qbar) (c:qbar) :
    Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1)→ qbar :=
  fun (b,p,q,i) => coeff i (core T b p q)
theorem inverse (F:Frames A) (hc:L.d.eval₂ ρ c ≠ 0) (p r:A.Fiber ρ c) :
    (∑ q,core (mk F) false p q * core (mk F) true r q) =
      if p = r then factor (L.map ρ) c else 0:= by
  simp only [core,Bool.toNat_false,pow_zero,one_mul,Bool.toNat_true,pow_one,
    show ∀ x y,x * (factor (L.map ρ) c * y) = _ from fun x y => mul_left_comm ..,← Finset.mul_sum]
  let X (b):= Matrix.of fun (s:A.Fiber ρ c) i => A.taylor s.val ((mk F).u b i)
  let E (b):= (mk F).evalMat b ρ c
  let Y b:= (E b).map C
  have e:(E true).transpose * E false = 1:= (mk F).transpose_mul_evalMat true hc
  have y:(Y true).transpose * Y false = 1:= by
    change (E true).transpose.map C * (E false).map C = 1
    rw [← Matrix.map_mul,e,Matrix.map_one _ (map_zero _) (map_one _)]
  have x:X false * (X true).transpose = 1 :=
    (A.isSplitting hc).taylor.matrix_mul F.toBasis
  change _ * ((X false * (Y true).transpose) *
    (X true * (Y false).transpose).transpose) p r = _
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Y false),y,Matrix.one_mul,x,Matrix.one_apply]
  simp
theorem recurrence (F:Frames A) (hc:L.d.eval₂ ρ c ≠ 0)
    (v:Emb qbar) {a:ℝ} (ha:0 ≤ a) (D:ℕ)
    (hf:∀ i,i ≤ D→ v.abv (coeff i (factor (L.map ρ) c)) ≤ exp a)
    (h:∀ p q:A.Fiber ρ c,∀ i,i ≤ D →
      v.abv (coeff i (core (mk F) false p q)) ≤ exp a)
    (b:Bool) (r p:A.Fiber ρ c) (i:ℕ) (hi:i ≤ D) :
    v.abv (coeff i (core (mk F) b r p)) ≤
      Real.exp ((D+1) * (v.arch (log 2 + ((D+1) + A.deg)) + a)):= by
  let s:= v.arch (log 2 + ((D+1) + A.deg)) + a
  have has:a ≤ s :=
    le_add_of_nonneg_left (v.arch_nonneg (add_nonneg (log_nonneg (by norm_num)) (by positivity)))
  have hs:= ha.trans has
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hi) 1) hs))
  cases b
  · exact (h r p i hi).trans (exp_le_exp.mpr
      (has.trans (le_mul_of_one_le_left hs (by simp))))
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    have e:= congrArg (coeff i) (inverse F hc p r)
    simp_rw [map_sum,coeff_mul] at e
    rw [Finset.sum_comm,← Finset.add_sum_erase _ _ (a:= (0,i)) (by simp)] at e
    have lead (q:A.Fiber ρ c) :
        coeff 0 (core (mk F) false p q) = if p=q then 1 else 0:= by
      simp [core,Transfer.K_same]
    simp only [lead,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at e
    rw [eq_sub_of_add_eq e,show (i+1:ℝ)*s =
      v.arch (log 2) + (v.arch (D+1) + (v.arch A.deg + (a + i * s))) by
        rw [add_mul,one_mul]; dsimp only [s]; rw [Emb.arch_add,Emb.arch_add]; ring]
    refine v.abv_sub_le ?_ (v.abv_sum_le_of_card ?_ ?_)
    · split
      · refine (hf i hi).trans (exp_le_exp.mpr ?_)
        linarith only [v.arch_nonneg (show 0 ≤ (D:ℝ)+1 by positivity),
          v.arch_nonneg (Nat.cast_nonneg A.deg),
          mul_nonneg (Nat.cast_nonneg i) hs]
      · rw [map_zero,map_zero]; positivity
    · simp; linarith only [show (i:ℝ) ≤ D by exact_mod_cast hi,add_one_le_exp ((D:ℝ)+1)]
    · rintro ⟨j,k⟩ hjk
      obtain ⟨ne,sum⟩:= Finset.mem_erase.mp hjk
      simp at sum ne
      have hk:k < i:= by omega
      refine v.abv_sum_le_of_card (by rw [Finset.card_univ,A.card_fiber hc]
                                      linarith [add_one_le_exp A.deg]) fun q _ =>
        v.abv_mul_le (h _ _ _ (by omega)) ((ih k hk q (by omega)).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs)))
public def col (T:A.Transfer) (b:Bool) (q:A.Pt ρ):A.map ρ :=
  ∑ i,q (T.u (!b) i) • A.change ρ (T.u b i)
public def cleared (T:A.Transfer) (b:Bool) (q:A.Pt ρ):A.map ρ :=
  (L.map ρ).d ^ b.toNat • col T b q
theorem series_eq (T:A.Transfer) (b:Bool) (q:A.Pt ρ)
    (p:(A.map ρ).Pt (.id qbar)) :
    (A.map ρ).taylor p (col T b q) =
      T.series b ((A.change ρ).pt (.id _) p) q:= by
  simp [col,Transfer.series,taylor_smul,smul_eq_C_mul,mul_comm]
theorem core_eq (T:A.Transfer) (b:Bool) (q:A.Fiber ρ c)
    (p:(A.map ρ).Fiber (.id qbar) c) :
    (A.map ρ).taylor p.val (cleared T b q.val) =
      core T b ((A.change ρ).fiber (.id _) c p) q:= by
  rw [cleared,Algebra.smul_def,map_pow,map_mul,map_pow,
    fiber_taylor_poly,series_eq]; rfl
theorem membership [CharZero k] (F:Frames A) (b:Bool) (q:A.Pt ρ) :
    cleared (mk F) b q ∈ (A.map ρ).W (degree (L.map ρ)):= by
  let u:= A.change ρ
  rw [cleared,col,Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  cases b
  · simp only [Bool.toNat_false,pow_zero,one_smul]
    change u (F i) ∈ _
    rw [← u.frame_apply]
    refine (A.map ρ).W_mono ?_ ((u.frame F).mem_W i)
    have:= (u.frame F).wt_le i
    unfold degree; omega
  · have h:= (u.frame F).d_traceDual_W i
    rw [u.frame_toBasis,u.traceDual,u.basis_apply] at h
    rw [Bool.toNat_true,pow_one]
    exact (A.map ρ).W_mono (by unfold degree; omega) h
public def fk (M:Line qbar) (c:qbar) (i:Fin (degree M+1)) :=
  coeff i.val (factor M c)
public def primary (M:Line qbar) (c:qbar) (N:ℝ):ℝ :=
  let d:ℝ:= degree M + 1
  d * (log 2 + (d + N) +
    (d * (Echelon.expense N + 2 * log 2) + affineHeight (fk M c)))
theorem cheap_seed [CharZero k] {T:Cover L} (hs:A.SplitBy T) (hT:T.Regular)
    (a:k) (ha:L.d.eval₂ ρ (ρ a) ≠ 0)
    {N:ℝ}
    (cost:RCost.jetCost (A.map ρ) (ρ a) (degree (L.map ρ)) (2*degree (L.map ρ)+1) ≤ N)
    (dim:(Module.finrank qbar ((A.map ρ).W (degree (L.map ρ))):ℝ) ≤ N)
    (da:(A.deg:ℝ) ≤ N) (dt:(T.deg:ℝ) ≤ N) :
    ∃ F:Frames A,affineHeight (seed (mk F) ρ (ρ a)) ≤ primary (L.map ρ) (ρ a) N:= by
  let M:= L.map ρ
  let c:= ρ a
  let d:= degree M
  have hc:M.d.eval c ≠ 0:= (Polynomial.eval_map _ _).trans_ne ha
  obtain ⟨F,l,bl,hl⟩:= Economy.economical (A.change ρ) a hs hT hc (Nat.le_succ _) cost dim dt
  have fin:= Set.finite_range (fk M c)
  have arch:= Emb.budget_arch (K:= qbar)
    (show 0 ≤ log 2 + (((d:ℝ)+1) + A.deg) from
      add_nonneg (log_nonneg (by norm_num)) (by positivity))
  refine ⟨F,((arch.add (bl.add (Emb.budget_logsAff fin))).mul
    (by positivity:0 ≤ (d:ℝ)+1)).mono ?_ |>.aff ?_⟩
  · dsimp [primary]; gcongr
  rintro v ⟨b,r,p,i⟩
  have nl:= bl.nonneg v
  have na:= v.logsAff_nonneg fin
  refine recurrence F ha v (add_nonneg nl na) d ?_ ?_ b r p _ (Nat.le_of_lt_succ i.isLt)
  · exact fun n hn => (v.abv_le_exp_logsAff fin ⟨n,Nat.lt_succ_of_le hn⟩).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left nl))
  · intro p q n hn
    obtain ⟨p,rfl⟩:= ((A.change ρ).fiber (.id _) c).surjective p
    rw [← core_eq,cleared,Bool.toNat_false,pow_zero,one_smul]
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right na))
    refine hl v _ ?_ (p,⟨n,Nat.lt_succ_of_le hn⟩)
    intro s
    change v.abv (s.val (col (mk F) false q.val)) ≤ 1
    rw [← (A.map ρ).constantCoeff_taylor,series_eq,Transfer.constantCoeff_series]
    change v.abv ((mk F).K false ((A.change ρ).fiber (.id _) c s).val q.val) ≤ _
    rw [Transfer.K_same]
    split <;> simp
variable [NumberField k]
public def bill (F:Frames A) (ρ:k →+* qbar) (a:k) :=
  affineHeight (seed (mk F) ρ (ρ a))
theorem orbit (F:Frames A) (a:k) (v:Emb qbar) (i) :
    v.abv (seed (mk F) ρ (ρ a) i) ≤ exp ((Module.finrank ℚ k:ℝ) * bill F ρ a):= by
  let E:= ρ.toRatAlgHom.fieldRange
  have he:Module.finrank ℚ k = E.fixingSubgroup.index :=
    ρ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq.trans
      E.finrank_eq_fixingSubgroup_index
  have:E.fixingSubgroup.FiniteIndex:= ⟨by rw [← he]; exact Module.finrank_pos.ne'⟩
  rw [he]
  refine v.abv_le_index (Set.finite_range _) _ ?_ i
  rintro g hg ⟨b,p,q,j⟩
  let σ:= g.toAlgHom.toRingHom
  have fix (x):σ (ρ x) = ρ x :=
    (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ ⟨x,rfl⟩
  have comp:σ.comp ρ = ρ:= RingHom.ext fix
  let e:= A.mapFiberOf σ comp (fix a)
  refine ⟨⟨b,e p,e q,j⟩,?_⟩
  dsimp only [seed]
  change _ = σ _
  have fm:PowerSeries.map σ (factor (L.map ρ) (ρ a)) = factor (L.map ρ) (ρ a):= by
    ext n:1
    simp only [factor,coeff_map,Polynomial.coeff_coe]
    change σ ((Polynomial.taylor _ (L.d.map ρ)).coeff _) = _
    rw [← Polynomial.coeff_map,Polynomial.map_taylor,fix,Polynomial.map_map,comp]
    rfl
  rw [← coeff_map]
  unfold core
  rw [map_mul (PowerSeries.map σ),map_pow (PowerSeries.map σ),fm,
    Transfer.map_series_of _ σ b _ _ (e p).val (e q).val]
    <;> exact fun _ => (mapFiberOf_apply ..).symm
variable (F:Frames A) (ρ) (a:k)
theorem norm_bound {v:Emb qbar} {l:ℝ} (wa:(A.map ρ).Window (ρ a) v l)
    {m:ℝ} (h:∀ i,v.abv (seed (mk F) ρ (ρ a) i) ≤ exp m)
    (b:Bool) (q:A.Fiber ρ (ρ a)) :
    (A.map ρ).spectral v.hom (cleared (mk F) b q.val) ≤
      Real.exp ((degree (L.map ρ)+1) * l + m):= by
  rw [exp_add]
  refine wa.bound (membership F b _) (exp_nonneg _) ?_
  rintro ⟨p,j⟩
  rw [jets_apply,core_eq]
  exact h ⟨b,_,q,j⟩
theorem height_bound (Z:Finset qbar) {l:Emb qbar→ ℝ} {H:ℝ}
    (bud:Emb.Budget l H)
    (wa:∀ v,(A.map ρ).Window (ρ a) v (l v))
    (w:∀ x ∈ Z,(L.map ρ).d.eval x ≠ 0→ ∀ v,(A.map ρ).Window x v (l v))
    (m:ℕ) :
    affineHeight ((mk F).coeffs ρ a Z m) ≤
      (2*degree (L.map ρ)+3+m)*H + bill F ρ a:= by
  have fin:= Set.finite_range (seed (mk F) ρ (ρ a))
  refine ((bud.mul (by positivity:0 ≤ 2*(degree (L.map ρ):ℝ)+3+m)).add
    (Emb.budget_logsAff fin)).aff ?_
  rintro v ⟨⟨x,p⟩,q,b,i⟩
  obtain ⟨p,rfl⟩:= ((A.change ρ).fiber (.id _) x.val).surjective p
  have ord:= ((A.map ρ).eval_isUnit p.val).ne_zero
  rw [p.property] at ord
  change v.abv (coeff _ ((mk F).series b ((A.change ρ).pt _ p.val) q.val)) ≤ _
  rw [← series_eq]
  refine ((w _ x.property ord v).clearing (membership F b q.val) p i).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_bound ρ F a (wa v)
    (v.abv_le_exp_logsAff fin) b q) (exp_nonneg _)).trans ?_
  rw [← exp_add,exp_le_exp,← add_assoc,← add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (bud.nonneg v)) le_rfl
  have hi:(i.val:ℝ) ≤ m:= by exact_mod_cast Nat.le_of_lt_succ i.isLt
  cases b <;> simp <;> linarith
public def front (L:Line k):ℝ :=
  let x:= L.d.leadingCoeff⁻¹
  (minpoly ℚ x).natDegree * height x
lemma front_nonneg:0 ≤ front L :=
  mul_nonneg (Nat.cast_nonneg _) (height_nonneg _)
theorem arch_bound {l:Emb qbar→ ℝ} {C:ℝ}
    (wa:∀ v,(A.map ρ).Window (ρ a) v (l v))
    (wl:∀ v,v.base = none→ l v ≤ C)
    (ι:k →+* ℂ) (b:Bool) (p:A.Pt ι) (q:A.Fiber ι (ι a))
    {R:ℝ} (hR:0 ≤ R)
    (hp:‖A.z p‖ ≤ exp R)
    (hd:∀ z ∈ L.poles ι,exp (-R) ≤ ‖A.z p - z‖) :
    ‖(mk F).K b p q.val‖ ≤
      exp (front L + (degree (L.map ρ)+1)*C + Module.finrank ℚ k * bill F ρ a +
        (degree (L.map ρ)+(L.d.natDegree:ℝ)) * R):= by
  have den:(‖L.d.eval₂ ι (A.z p)‖^b.toNat)⁻¹ ≤ exp (front L + L.d.natDegree * R):= by
    cases b
    · simp only [Bool.toNat_false,pow_zero,inv_one]
      exact one_le_exp (add_nonneg front_nonneg (by positivity))
    · rw [Bool.toNat_true,pow_one,exp_add,exp_nat_mul]
      refine (L.inv_norm_eval_d_le ι (exp_pos R) _
        (by simpa [dist_eq_norm,exp_neg] using hd)).trans ?_
      rw [← norm_inv,← map_inv₀]
      exact mul_le_mul_of_nonneg_right (norm_map_le ..) (by positivity)
  have ne:= norm_ne_zero_iff.mpr (A.eval_isUnit p).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero b.toNat ne) ‖(mk F).K b p q.val‖]
  obtain ⟨σ,rfl⟩:= Emb.exists_comp_eq ρ ι
  obtain ⟨q,rfl⟩:= (A.mapFiber (ι:= ρ) (x:= ρ a) σ).surjective q
  obtain ⟨p,rfl⟩:= ((A.change ρ).pt σ).surjective p
  have eq:(mk F).K b ((A.change ρ).pt σ p) (A.mapFiber σ q).val =
      p (col (mk F) b q.val):= by
    simp [Transfer.K,col,Sol.map_smul,mul_comm]
  refine (mul_le_mul_of_nonneg_right den (by positivity)).trans ?_
  rw [eq,Change.z_pt,← (A.change ρ).line.eval₂_d,← norm_pow_poly_smul]
  let v:Emb qbar:= ⟨none,σ⟩
  have y:= ((A.map ρ).spectralBounds_complex σ).growth (membership F b q.val) p
  rw [Change.z_pt] at hp
  have z:= y.trans (mul_le_mul (norm_bound ρ F a (wa v) (orbit F a v) b q)
    (pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hR) hp) _) (by positivity)
    (exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left z (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (wl v rfl)
    (show 0 ≤ (degree (L.map ρ):ℝ) + 1 by positivity)]
public def Poly (f:ℝ→ ℝ):= ∃ n:ℕ,∀ x,2 ≤ x→ |f x| ≤ x^n
namespace Poly
variable {f g:ℝ→ ℝ}
theorem const (a:ℝ):Poly (fun _ => a):= by
  obtain ⟨n,hn⟩:= pow_unbounded_of_one_lt |a| (by norm_num:(1:ℝ) < 2)
  exact ⟨n,fun _ h => hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩
theorem id:Poly (fun x => x) :=
  ⟨1,fun x hx => by rw [pow_one,abs_of_pos (by linarith)]⟩
theorem add (hf:Poly f) (hg:Poly g):Poly (fun x => f x + g x):= by
  obtain ⟨m,hm⟩:= hf
  obtain ⟨n,hn⟩:= hg
  refine ⟨m+n+1,fun x hx => ?_⟩
  have h:1 ≤ x:= by linarith
  rw [pow_succ']
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (pow_nonneg (zero_le_one.trans h) (m+n))))
  rw [two_mul]
  exact add_le_add ((hm x hx).trans (pow_le_pow_right₀ h (by omega)))
    ((hn x hx).trans (pow_le_pow_right₀ h (by omega)))
theorem mul (hf:Poly f) (hg:Poly g):Poly (fun x => f x * g x):= by
  obtain ⟨m,hm⟩:= hf
  obtain ⟨n,hn⟩:= hg
  refine ⟨m+n,fun x hx => ?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul (hm x hx) (hn x hx) (abs_nonneg _) (pow_nonneg (by linarith) _)
end Poly
public def size (A T:Cover L):= A.deg + (T.deg:ℝ) + 2
lemma seed_poly [RCost.DetCost] (ha:L.d.eval₂ ρ (ρ a) ≠ 0) :
    ∃ f,Poly f ∧ ∀ A T:Cover L,A.SplitBy T→ T.Regular →
      ∃ F:Frames A,bill F ρ a ≤ f (size A T):= by
  obtain ⟨C,hC,h⟩:= RCost.DetCost.spec (L.map ρ) (ρ a)
    ((Polynomial.eval_map _ _).trans_ne ha)
  let D:= degree (L.map ρ)
  let N (x:ℝ):= C * x * x + x * (D+1)
  have pn:Poly N:= ((Poly.const C).mul Poly.id |>.mul Poly.id).add
    (Poly.id.mul (Poly.const _))
  refine ⟨fun x => primary (L.map ρ) (ρ a) (N x),?_,?_⟩
  · dsimp only [primary,Echelon.expense]
    repeat' first | exact pn | exact Poly.const _ | apply Poly.add | apply Poly.mul
  intro A T hs hT
  specialize h _ _ (hs.map ρ) (hT.map ρ) D le_rfl (by unfold D degree; omega)
    (2*D+1) (by omega) (by unfold D degree; omega)
  rw [(A.change ρ).deg,(T.change ρ).deg] at h
  have hd:= (A.map ρ).frame.finrank_W_le D
  rw [(A.change ρ).deg,show ((D:ℤ)+1).toNat = D+1 by omega] at hd
  let x:= size A T
  have da:(A.deg:ℝ) ≤ x:= by unfold x size; linarith
  have dt:(T.deg:ℝ) ≤ x:= by unfold x size; linarith
  have hx:1 ≤ x:= by unfold x size; linarith
  have x0:= zero_le_one.trans hx
  have C0:= zero_le_one.trans hC
  have dim:x * (D+1) ≤ N x:= le_add_of_nonneg_left (by positivity)
  have xn:x ≤ N x:= (le_mul_of_one_le_right x0 (by simp:(1:ℝ) ≤ D+1)).trans dim
  refine cheap_seed hs hT a ha ?_ ?_ (da.trans xn) (dt.trans xn)
  · exact h.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left da C0) (log_le_self x0) (log_nonneg hx)
      (mul_nonneg C0 x0)).trans (le_add_of_nonneg_right (by positivity)))
  · exact le_trans (by exact_mod_cast hd)
      ((mul_le_mul_of_nonneg_right da (by positivity:(0:ℝ) ≤ D+1)).trans dim)
end OAT.Curves.Cover.TransferProof
namespace OAT.Curves.Cover
open TransferProof Arith Real
theorem HasTransferQuant.assemblyStep [WindowKit] [RCost.DetCost] :
    HasTransferQuant:= by
  classical
  intro k _ _ L ρ a ha Z
  have ha':L.d.eval₂ ρ (ρ a) ≠ 0:= by simpa using ha
  obtain ⟨f,pf,cheap⟩:= seed_poly ρ a ha'
  obtain ⟨C,hC,w⟩:= WindowKit.family (L.map ρ) (insert (ρ a) Z)
  let D:ℝ:= degree (L.map ρ)
  let arch (x):= front L + (D+1)*C + Module.finrank ℚ k * f x
  let fee (x):= (2*D+3) * (C*x) + f x
  let H x:= 1 + arch x + fee x
  have poly:TransferProof.Poly H :=
    TransferProof.Poly.add (TransferProof.Poly.add (TransferProof.Poly.const 1) (TransferProof.Poly.add (TransferProof.Poly.const (front L + (D+1)*C)) (TransferProof.Poly.mul (TransferProof.Poly.const (Module.finrank ℚ k:ℝ)) pf))) (TransferProof.Poly.add (TransferProof.Poly.mul (TransferProof.Poly.const (2*D+3)) (TransferProof.Poly.mul (TransferProof.Poly.const C) TransferProof.Poly.id)) pf)
  obtain ⟨n,p⟩:= poly
  obtain ⟨t,ht⟩:= exists_nat_gt (max C (D+L.d.natDegree))
  let b:= n+t
  have hb:max C (D+L.d.natDegree) ≤ b:= ht.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  obtain ⟨cb,db⟩:= max_le_iff.mp hb
  refine ⟨b,by exact_mod_cast hC.trans cb,?_⟩
  intro A T hs hT
  let x:= size A T
  have x2:2 ≤ x:= by unfold x size; linarith
  have x1:1 ≤ x:= by linarith
  have x0:= zero_le_one.trans x1
  obtain ⟨F,hF⟩:= cheap _ _ hs hT
  have f0:0 ≤ f x:= (affineHeight_nonneg _).trans hF
  have budget:= (hs.map ρ).budget (hT.map ρ)
  rw [(T.change ρ).deg] at budget
  obtain ⟨l,cost,loss,win⟩:= w T.deg
  have C0:= zero_le_one.trans hC
  have cost':= cost.mono (mul_le_mul_of_nonneg_left (show log (T.deg+2) ≤ log x by
    apply log_le_log (by positivity); unfold x size; linarith) C0)
  have wa:= win (ρ a) (Finset.mem_insert_self ..)
    ((Polynomial.eval_map _ _).trans_ne ha') budget
  have D0:0 ≤ D:= Nat.cast_nonneg _
  have fL:0 ≤ front L:= front_nonneg
  have h1:0 ≤ arch x:= by unfold arch; positivity
  have h2:0 ≤ fee x:= by unfold fee; positivity
  refine ⟨H x,by unfold H; linarith,
    fun _ => (le_abs_self _).trans ((p _ x2).trans (pow_le_pow_right₀ x1 (Nat.le_add_right ..))),
    TransferProof.mk F,?_,?_⟩
  · intro m
    refine (height_bound ρ F a Z cost' wa (fun y hy hz =>
      win y (Finset.mem_insert_of_mem hy) hz budget) m).trans ?_
    rw [add_mul,add_right_comm]
    refine add_le_add ?_ ?_
    · refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (log_le_self x0) C0) (by positivity)) hF).trans ?_
      exact le_add_of_nonneg_left (add_nonneg zero_le_one h1)
    · rw [← mul_assoc,mul_comm _ C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _))
        (log_nonneg x1)
  · intro ι side p q R hR hp hd
    refine (arch_bound ρ F a wa loss ι side p q hR hp hd).trans (exp_le_exp.mpr
      (add_le_add ?_ (mul_le_mul_of_nonneg_right db hR)))
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans ?_
    change arch x ≤ 1 + arch x + fee x
    linarith only [h2]
theorem HasTransferQual.assemblyStep (h:HasTransferQuant):HasTransferQual :=
  HasTransfer.mono h (fun _ => trivial)
end OAT.Curves.Cover
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hWindowKit
  have hDetCost : OAT.Curves.RCost.DetCost :=
    @OAT.Curves.RCost.Short.assemblyStepHeight
      hWindowKit
  have hHasTransferQuant : OAT.Curves.Cover.HasTransferQuant :=
    @OAT.Curves.Cover.HasTransferQuant.assemblyStep
      hWindowKit hDetCost
  have hHasTransferQual : OAT.Curves.Cover.HasTransferQual :=
    @OAT.Curves.Cover.HasTransferQual.assemblyStep
      hHasTransferQuant
  exact @hHasTransferQual
