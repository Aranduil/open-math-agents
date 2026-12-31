import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Arith.Gauge.Operations
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v:P}
open Function (Surjective)
section
variable {p:V →ₗ[K] W} {g:V→ ℝ}
theorem le_quotient (hp:Surjective p) {y:W} {c:ℝ}
    (h:∀ x,p x = y→ c ≤ g x):c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
theorem le_mul_quotient (hp:Surjective p) {y:W} {c t:ℝ} (hc:0 ≤ c)
    (h:∀ x,p x = y→ t ≤ c * g x):t ≤ c * quotient g p y:= by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x,hx⟩:= hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
theorem exists_lift_lt (hp:Surjective p) {y:W} {c:ℝ}
    (h:quotient g p y < c):∃ x,p x = y ∧ g x < c:= by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)
namespace IsSeminorm
variable (hg:IsSeminorm v g)
include hg
theorem quotient_le (p:V →ₗ[K] W) (x):quotient g p (p x) ≤ g x :=
  csInf_le ⟨0,by rintro _ ⟨z,-,rfl⟩; exact hg.nonneg _⟩ ⟨x,rfl,rfl⟩
theorem quotient (hp:Surjective p):IsSeminorm v (quotient g p):= by
  let q:= Gauge.quotient g p
  have h0 (y):0 ≤ q y:= le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0,fun y z => ?_,fun a y => ?_,fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add',← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a:K) (y:W):q (a • y) ≤ abv v a * q y:= by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul,← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha:a = 0
    · rw [ha,_root_.map_zero,zero_mul]; exact h0 _
    have h:= H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha,map_inv₀,← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁,h₂⟩:= max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x,rfl,hx⟩:= exists_lift_lt hp h₁
    obtain ⟨w,rfl,hw⟩:= exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))
end IsSeminorm
theorem IsGauge.quotient (hg:IsGauge v g) (hp:Surjective p) :
    IsGauge v (quotient g p):= by
  refine ⟨hg.toIsSeminorm.quotient hp,fun f => ?_⟩
  obtain ⟨c,hc⟩:= hg.bound_exp (f.comp p)
  refine ⟨exp c,fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x
theorem IsGauge.exists_lift (hg:IsGauge v g) (hp:Surjective p)
    (y) {ε:ℝ} (hε:0 < ε) :
    ∃ x,p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y:= by
  by_cases hy:y = 0
  · exact ⟨0,by rw [map_zero,hy],by rw [hy,hg.map_zero,(hg.quotient hp).map_zero,mul_zero]⟩
  obtain ⟨x,hpx,hx⟩:= exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x,hpx,hx.le⟩
theorem Good.quotient {g:P→ V→ ℝ} (hg:Good g) (hp:Surjective p) :
    Good (fun v => quotient (g v) p):= by
  refine ⟨fun v => (hg.seminorm v).quotient hp,fun y => ?_,fun f => ?_⟩
  · obtain ⟨x,rfl⟩:= hp y
    obtain ⟨E,hE,h⟩:= hg.upper x
    exact ⟨E,hE,fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E,hE,h⟩:= hg.lower (f.comp p)
    refine ⟨E,hE,fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x
end
namespace IsGauge
variable {g:V→ ℝ} (hg:IsGauge v g)
include hg
private theorem ratio_le {f:V →ₗ[K] K} {C:ℝ} (hC:0 ≤ C)
    (h:∀ x,abv v (f x) ≤ C * g x) (x):abv v (f x) / g x ≤ C:= by
  by_cases hx:x = 0
  · simp [hx,hC]
  exact (div_le_iff₀ (hg.pos hx)).mpr (h x)
private theorem ratio_bdd (f:V →ₗ[K] K) :
    BddAbove (Set.range fun x => abv v (f x) / g x):= by
  obtain ⟨c,hc⟩:= hg.bound_exp f
  exact ⟨exp c,by rintro _ ⟨x,rfl⟩; exact hg.ratio_le (exp_pos _).le hc x⟩
theorem dual_le {f:V →ₗ[K] K} {C:ℝ} (hC:0 ≤ C)
    (h:∀ x,abv v (f x) ≤ C * g x):dual v g f ≤ C :=
  ciSup_le (hg.ratio_le hC h)
theorem apply_le_dual (f:V →ₗ[K] K) (x) :
    abv v (f x) ≤ dual v g f * g x:= by
  by_cases hx:x = 0
  · simp [hx,hg.map_zero]
  exact (div_le_iff₀ (hg.pos hx)).mp (le_ciSup (hg.ratio_bdd f) x)
theorem dual_seminorm:IsSeminorm v (dual v g):= by
  refine isSeminorm_iSup (fun x => ?_) hg.ratio_bdd
  simp_rw [div_eq_inv_mul]
  exact ((isSeminorm_abv v).comp (Module.Dual.eval K V x)).scale
    (inv_nonneg.mpr (hg.nonneg _))
theorem dual_nonneg (f):0 ≤ dual v g f:= hg.dual_seminorm.nonneg f
theorem dual [FiniteDimensional K V]:IsGauge v (dual v g):= by
  refine ⟨hg.dual_seminorm,fun f => ?_⟩
  obtain ⟨x,rfl⟩:= (Module.evalEquiv K V).surjective f
  exact ⟨g x,fun l => (hg.apply_le_dual l x).trans_eq (mul_comm ..)⟩
end IsGauge
theorem Good.dual [FiniteDimensional K V] {g:P→ V→ ℝ} (hg:Good g) :
    Good (fun v => dual v (g v)):= by
  refine ⟨fun v => (hg.isGauge v).dual_seminorm,fun l => ?_,fun f => ?_⟩
  · obtain ⟨E,hE,h⟩:= hg.lower l
    exact ⟨E,hE,fun v => (hg.isGauge v).dual_le (exp_pos _).le (h v)⟩
  · obtain ⟨x,rfl⟩:= (Module.evalEquiv K V).surjective f
    obtain ⟨E,hE,h⟩:= hg.upper x
    refine ⟨E,hE,fun v l => ((hg.isGauge v).apply_le_dual l x).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h v) ((hg.isGauge v).dual_nonneg _)
section
variable {g:V→ ℝ} {h:W→ ℝ}
private abbrev Candidates (v:P) (g:V→ ℝ) (h:W→ ℝ) :=
  {r:V ⊗[K] W→ ℝ // IsSeminorm v r ∧ ∀ x y,r (x ⊗ₜ y) ≤ g x * h y}
private lemma tensor_eq:tensor v g h = fun z => ⨆ r:Candidates v g h,r.val z:= by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r,h₁,h₂,ha⟩; exact ⟨⟨r,h₁,h₂⟩,ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩,ha⟩; exact ⟨r,h₁,h₂,ha⟩
private lemma tensor_bdd (z:V ⊗[K] W) :
    BddAbove (Set.range (fun r:Candidates v g h => r.val z)):= by
  induction z with
  | zero => exact ⟨0,by rintro _ ⟨r,rfl⟩; exact r.2.1.map_zero.le⟩
  | tmul x y => exact ⟨g x * h y,by rintro _ ⟨r,rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩:= hx
    obtain ⟨b,hb⟩:= hy
    refine ⟨a + b,?_⟩
    rintro _ ⟨r,rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
theorem isSeminorm_tensor (v:P) (g:V→ ℝ) (h:W→ ℝ):IsSeminorm v (tensor v g h):= by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd
theorem tensor_nonneg (v:P) (g:V→ ℝ) (h:W→ ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _
namespace IsSeminorm
theorem tensor_tmul_le (hg:IsSeminorm v g) (hh:IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y:= by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
theorem le_tensor {r:V ⊗[K] W→ ℝ} (hr:IsSeminorm v r)
    (hb:∀ x y,r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z:= by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩
theorem le_mul_tensor {r:V ⊗[K] W→ ℝ} (hr:IsSeminorm v r)
    {C:ℝ} (hC:0 ≤ C) (hb:∀ x y,r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z:= by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z with
    | zero => simp [hr.map_zero]
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
theorem map_le_mul_tensor
    {U:Type*} [AddCommGroup U] [Module K U]
    {r:U→ ℝ} (hr:IsSeminorm v r) (f:V ⊗[K] W →ₗ[K] U)
    {C:ℝ} (hC:0 ≤ C) (hf:∀ x y,r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z
variable {V' W':Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
theorem tensor_map_le {g':V'→ ℝ} {h':W'→ ℝ}
    (hg':IsSeminorm v g') (hh':IsSeminorm v h')
    {f:V →ₗ[K] V'} {l:W →ₗ[K] W'} {C D:ℝ} (hC:0 ≤ C) (hD:0 ≤ D)
    (hf:∀ x,g' (f x) ≤ C * g x)
    (hl:∀ y,h' (l y) ≤ D * h y) (z) :
    tensor v g' h' (TensorProduct.map f l z) ≤ (C * D) * tensor v g h z:= by
  refine (isSeminorm_tensor ..).map_le_mul_tensor _ (mul_nonneg hC hD) (fun x y => ?_) z
  rw [TensorProduct.map_tmul,mul_mul_mul_comm C D]
  exact (hg'.tensor_tmul_le hh' ..).trans
    (mul_le_mul (hf _) (hl _) (hh'.nonneg _) ((hg'.nonneg _).trans (hf _)))
end IsSeminorm
variable {ι κ:Type*}
theorem tensor_repr_le (b:Basis ι K V) (c:Basis κ K W)
    {i:ι} {j:κ} {C D:ℝ} (hC:0 ≤ C) (hD:0 ≤ D)
    (hb:∀ x,abv v (b.repr x i) ≤ C * g x)
    (hc:∀ y,abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z:= by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,
    mul_comm (c.repr y j),map_mul,mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
theorem IsGauge.tensor [FiniteDimensional K V] [FiniteDimensional K W]
    (hg:IsGauge v g) (hh:IsGauge v h):IsGauge v (tensor v g h):= by
  let b:= Module.finBasis K V
  let c:= Module.finBasis K W
  obtain ⟨d,hd⟩:= hg.lower_basis b
  obtain ⟨e,he⟩:= hh.lower_basis c
  apply isGauge_of_basis (isSeminorm_tensor ..) (b.tensorProduct c) (d + e)
  rintro z ⟨i,j⟩
  rw [exp_add]
  exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
    (fun x => hd x i) (fun y => he y j) z
end
theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g:P→ V→ ℝ} {h:P→ W→ ℝ} (hg:Good g) (hh:Good h) :
    Good (fun v => tensor v (g v) (h v)):= by
  let b:= Module.finBasis K V
  let c:= Module.finBasis K W
  obtain ⟨D,hD,hd⟩:= hg.lower_basis b
  obtain ⟨E,hE,he⟩:= hh.lower_basis c
  obtain ⟨B,hB,hb⟩:= hg.upper_finite b
  obtain ⟨F,hF,hf⟩:= hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i,j⟩
    rw [exp_add,Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i,j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z
public def evalLeft (f:V →ₗ[K] K):V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
public def evalRight (f:W →ₗ[K] K):V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
theorem evalLeft_tmul (f:V →ₗ[K] K) (x:V) (y:W) :
    evalLeft f (x ⊗ₜ y) = f x • y:= by simp [evalLeft]
@[simp]
theorem evalRight_tmul (f:W →ₗ[K] K) (x:V) (y:W) :
    evalRight f (x ⊗ₜ y) = f y • x:= by simp [evalRight]
theorem evalLeft_right (f:V →ₗ[K] K) (l:W →ₗ[K] K) (z:V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z):= by
  induction z with
  | zero => simp
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add,hx,hy]
theorem sum_evalLeft {ι:Type*} [Fintype ι] (b:Basis ι K V) (z:V ⊗[K] W) :
    ∑ i,(b i ⊗ₜ evalLeft (b.coord i) z) = z:= by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalLeft_tmul,Basis.coord_apply,← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul,Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,hx,hy]
theorem sum_evalRight {ι:Type*} [Fintype ι] (b:Basis ι K W) (z:V ⊗[K] W) :
    ∑ i,(evalRight (b.coord i) z ⊗ₜ b i) = z:= by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalRight_tmul,Basis.coord_apply,TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum,Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hx,hy]
variable {g:V→ ℝ} {h:W→ ℝ}
theorem IsSeminorm.evalLeft_le (hh:IsSeminorm v h) (f:V →ₗ[K] K)
    {C:ℝ} (hC:0 ≤ C) (hf:∀ x,abv v (f x) ≤ C * g x) (z) :
    h (evalLeft f z) ≤ C * tensor v g h z:= by
  refine hh.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalLeft_tmul,hh.smul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) (hh.nonneg _)
theorem IsSeminorm.evalRight_le (hg:IsSeminorm v g) (f:W →ₗ[K] K)
    {C:ℝ} (hC:0 ≤ C) (hf:∀ y,abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z:= by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul,hg.smul,mul_comm (g x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
theorem map_le_tensor_quotient
    (hg:IsSeminorm v g) (hh:IsSeminorm v h)
    {V' W':Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p:V →ₗ[K] V'} {q:W →ₗ[K] W'}
    (hp:Surjective p) (hq:Surjective q)
    {U:Type*} [AddCommGroup U] [Module K U]
    {r:U→ ℝ} (hr:IsSeminorm v r) (f:V' ⊗[K] W' →ₗ[K] U)
    {C:ℝ} (hC:0 ≤ C) (hf:∀ x y,r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z:= by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'),← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y
end OAT.Arith.Gauge
end
end
end

-- Arith.Place.Padic
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAT.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p:ℕ) [Fact p.Prime]
variable {F:Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ:K →+* F) :
    ∃ v:PPlace K p,v.val.abv = NumberField.place σ:= by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast,← map_natCast (algebraMap ℚ_[p] F),norm_algebraMap',Padic.norm_p]
public def ofHom (σ:K →+* F):PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ:K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖:= by
  change _ = NumberField.place σ x
  rw [ofHom,(exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ:K →+* F) (v:PPlace K p) :
    ofHom p σ = v ↔ ∀ x,‖σ x‖ = v.val.abv x:= by
  refine ⟨?_,fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ:L →+* F) (f:K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
public abbrev ofEmb (σ:K →+* PadicAlgCl p):= ofHom p σ
public instance:Nonempty (PPlace K p):= ⟨ofEmb (Classical.arbitrary _)⟩
variable (v:PPlace K p)
lemma abv_ratCast (x:ℚ):v.val.abv x = ‖(x:ℚ_[p])‖:= by
  have h:v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]):= Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f:ℚ_[p] →+* v.place.Completion,∀ x,‖f x‖ = ‖x‖:= by
  let w:= v.comap (Rat.castHom K)
  let f:= Rat.castHom ℚ_[p]
  let g:= (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x:ℚ):‖f x‖ = w.place.abv x:= (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x:ℚ):‖g x‖ = w.place.abv x:= by simp only [w,g,RingHom.comp_apply,
    Place.norm_algebraMap,abv_place,abv_comap]
  have surj:Function.Surjective (w.place.extend f hf):= by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q,rfl⟩
    exact ⟨_,w.place.extend_apply f hf q⟩
  let e:= RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective,surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom,?_⟩
  intro x
  obtain ⟨y,rfl⟩:= e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply,Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
public instance:NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra:= v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y:= by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul,v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ:K →+* F) :
    ∃ E:IntermediateField ℚ_[p] F,FiniteDimensional ℚ_[p] E ∧ ∀ x,σ x ∈ E:= by
  have:CharZero F:= (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α,hα⟩:= Field.exists_primitive_element ℚ K
  have h:IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R:= ℚ) α).map σ.toRatAlgHom).tower_top
  let E:= ℚ_[p]⟮σ α⟯
  refine ⟨E,adjoin.finiteDimensional h,fun x => ?_⟩
  have he:⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom:= by
    rw [← hα,adjoin_le_iff,Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤:IntermediateField ℚ K) from mem_top)
public instance:FiniteDimensional ℚ_[p] v.place.Completion:= by
  obtain ⟨E,fd,h⟩:= exists_intermediate p (algebraMap K v.place.Completion)
  let ι:= E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p:= fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_,h y⟩,rfl⟩
public instance proper:ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ:v.place.Completion →ₐ[ℚ_[p]] F):Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ:K →+* F) (h:ofHom p σ = v) :
    ∃ τ:v.place.Completion →ₐ[ℚ_[p]] F,∀ x,τ (algebraMap K _ x) = σ x:= by
  obtain ⟨E,fd,hE⟩:= exists_intermediate p σ
  have:CompleteSpace E:= FiniteDimensional.complete ℚ_[p] _
  let f:= σ.codRestrict E hE
  have hf (x):‖f x‖ = v.place.abv x:= ((ofHom_eq_iff σ v).mp h x)
  let g:= E.val.toRingHom.comp (v.place.extend f hf)
  have hg:Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have:CharZero F:= (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r:ℚ_[p]):g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r:= by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes':= comm },fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ:v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v:= by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy:‖algebraMap K v.place.Completion x‖ < 1:= by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom,← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ:v.place.Completion →ₐ[ℚ_[p]] F) (y):‖τ y‖ = ‖y‖:= by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂:v.place.Completion →ₐ[ℚ_[p]] F}
    (h:∀ x:K,τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
public def extension (σ:K →+* F) (h:ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ:K →+* F) (h:ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ:K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ:= v.extension σ.val σ.property
  invFun τ:= ⟨_,v.ofHom_restrict τ⟩
  left_inv _:= Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _:= v.algHom_ext (v.extension_apply _ _)
public def embedding:K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding:ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding:ofEmb v.embedding = v:= v.ofHom_embedding
@[simp] lemma norm_embedding (x:K):‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F':Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ:K →+* F) (f:F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ:= by
  let u:= ofHom p σ
  let τ:= f.comp (u.extension σ rfl)
  have:f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _):= by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ:K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g:Gal(F/ℚ_[p]),∀ x,g (σ x) = τ x:= by
  refine ⟨fun h => ?_,?_⟩
  · let u:= ofHom p τ
    let a:= u.extension σ h
    let b:= u.extension τ rfl
    let:Algebra u.place.Completion F:= a.toRingHom.toAlgebra
    let:IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f:= b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _),fun x => ?_⟩
    have e:= b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply ..,show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K:Type*) [Field K] [NumberField K] :
    ∃ n:ℕ,0 < n ∧ ∀ w:FinPlace K,∃ x:𝓞 K,Ideal.span {x} = w.asIdeal ^ n:= by
  let:Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n:= Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n,Fintype.card_pos,fun w => ?_⟩
  let I:(Ideal (𝓞 K))⁰:= ⟨w.asIdeal,mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have:Submodule.IsPrincipal (w.asIdeal ^ n):= by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩:= Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v:FinPlace K) {x:𝓞 K} {n:ℕ}
    (h:Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹:= by
  have hx:x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast,← zpow_neg,abv_eq_step_zpow_iff,RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity hx,
    h,multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w:FinPlace K} {x:𝓞 K} {n:ℕ}
    (h:Ideal.span {x} = v.asIdeal ^ n) (hw:w ≠ v) :
    w.abv x = 1:= by
  rw [abv_eq_one_iff,← Ideal.span_singleton_le_iff_mem,h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p:ℕ} [Fact p.Prime] (v:PPlace K p)
lemma card_fiber (F:Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ:K →+* F // ofHom p σ = v} = v.val.deg:= by
  have:CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n,hn,h⟩:= FinPlace.exists_common_principal_pow K
  obtain ⟨x,hx⟩:= h v.val
  have hp:‖(p:F)‖ = (p:ℝ)⁻¹:= by
    rw [← map_natCast (algebraMap ℚ_[p] F),norm_algebraMap',Padic.norm_p]
  have hq:‖(v.val.asIdeal.absNorm:F)‖ = (v.val.asIdeal.absNorm:ℝ)⁻¹:= by
    rw [v.val.absNorm_eq,v.property,Nat.cast_pow,Nat.cast_pow,norm_pow,hp,inv_pow]
  have hz (z:ℤ):‖(z:F)‖ = ‖(z.natAbs:F)‖:= by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h,Int.cast_natCast])
    · calc ‖(z:F)‖ = ‖-(z.natAbs:F)‖:= congrArg norm (by
              conv => lhs; rw [h,Int.cast_neg,Int.cast_natCast])
           _ = _:= norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a:= v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _:{σ:K →+* F // ofHom p σ = v},v.val.abv x:= by simp
    _ = ∏ σ:K →+* F,‖σ x‖:= by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ:{σ:K →+* F // ofHom p σ = v}):‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ:{σ:K →+* F // ¬ofHom p σ = v}):‖σ.val x‖ = 1:= by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1,h2,Finset.prod_const_one,mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖:= by
      rw [Algebra.norm_eq_prod_embeddings,norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _:= by
      rw [← Algebra.coe_norm_int,map_intCast,hz,← Ideal.absNorm_span_singleton,hx,map_pow,
        Nat.cast_pow,norm_pow,hq,v.val.abv_of_span_eq_pow hx,inv_pow,inv_pow,
        ← v.val.step_pow_deg,← pow_mul,← pow_mul,mul_comm]
lemma finrank:Module.finrank ℚ_[p] v.place.Completion = v.val.deg:= by
  rw [← v.card_fiber (PadicAlgCl p),Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card,AlgHom.card]
end PPlace
end OAT.Arith
end
end
end

-- MatrixApprox.Factor
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K:Type*} {A:Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
public def basisMap (f:n→ m):Matrix m n K:= (1:Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f:n→ m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0:= by
  simp only [basisMap,submatrix_apply,one_apply,id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id:m→ m) = 1:= by
  ext; rw [basisMap_apply,one_apply]; rfl
theorem basisMap_transpose (e:m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm:= by
  classical
  ext i j
  rw [transpose_apply,basisMap_apply,basisMap_apply]
  simp only [eq_comm (a:= j),e.eq_symm_apply]
theorem basisMap_map {L:Type*} [Zero L] [One L]
    {F:Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f:n→ m) (σ:F) :
    (basisMap K f).map σ = basisMap L f:= by
  classical
  ext
  rw [map_apply,basisMap_apply,basisMap_apply,apply_ite σ,map_one,map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A:Matrix m n K) (f:p→ n) :
    A * basisMap K f = A.submatrix id f:= by
  classical
  ext
  simp [mul_apply,basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f:p→ m) (A:Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id:= by
  classical
  ext
  simp [mul_apply,basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A:Matrix m n K) (f:p→ m) (g:q→ n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g:= by
  rw [mul_basisMap,basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e:m ≃ p) (A:Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id:= by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K:Type*) [Semiring K] [Fintype n] (f:n→ m) (g:p→ n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g:= by
  rw [mul_basisMap]
  rfl
variable {f:m→ p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf:Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1:= by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply,id_eq,basisMap_apply,one_apply,hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf:Function.Injective f) (A:Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j:= by
  classical
  simp [mul_apply,basisMap_apply,hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi:i ∉ Set.range f)
    (A:Matrix m n K) (j) :
    (basisMap K f * A) i j = 0:= by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply,if_neg (fun e => hi ⟨k,e.symm⟩),zero_mul]
theorem mul_basisMap_transpose_apply (hf:Function.Injective f) (A:Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j:= by
  classical
  simp [mul_apply,basisMap_apply,hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj:j ∉ Set.range f)
    (A:Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0:= by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply,basisMap_apply,if_neg (fun e => hj ⟨k,e.symm⟩),mul_zero]
theorem extend_mul_extend [Fintype p] (hf:Function.Injective f)
    (X:Matrix n m K) (Y:Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y:= by
  classical
  rw [Matrix.mul_assoc,← Matrix.mul_assoc _ _ Y,basisMap_left_inv hf,Matrix.one_mul]
end
section
variable [NormedField K] {a r:ℝ}
theorem basisMap_small (f:n→ m):MatSmall 0 (basisMap K f):= by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f:m→ p} (h:MatSmall a A)
    (hf:Function.Injective f) :
    MatSmall a (basisMap K f * A):= by
  intro i j
  by_cases hi:i ∈ Set.range f
  · obtain ⟨i,rfl⟩:= hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi,norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f:n→ p} (h:MatSmall a A)
    (hf:Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ):= by
  simpa only [transpose_mul,transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A':Matrix m n K}
theorem Near.extend_rows [Fintype m] {f:m→ p} (h:Near r a A A')
    (hf:Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A'):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.mul_left (basisMap K f),by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f:n→ p} (h:Near r a A A')
    (hf:Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.mul_right (basisMap K f)ᵀ,by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A:Matrix m n K) (B:Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X:Matrix p n K,B * X = A:= by
  constructor
  · intro h
    rw [range_mulVecLin,Submodule.span_le,Set.range_subset_iff] at h
    change ∀ i,∃ x,B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ,Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X,rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g:p→ n) (h:A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y:Matrix p n K,A.submatrix id g * Y = A:= by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_,mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr:A.rank ≤ Fintype.card p) {f:p→ m} {g:p→ n}
    (h:(A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A:= by
  obtain ⟨Y,hY⟩:= exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f:= f) (g:= id) h))
  have e:A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e,Matrix.mul_assoc,← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul,hY]
variable [Fintype m]
theorem le_rank_iff_op (A:Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L:Matrix p m K,∃ R:Matrix n p K,L * A * R = 1:= by
  constructor
  · intro h
    obtain ⟨f,g,hfg⟩:= A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ,basisMap K g,?_⟩
    rw [Matrix.mul_assoc _ _ A,Matrix.mul_assoc,← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L,R,e⟩
    simpa only [e,rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A:Matrix m n K) :
    ∃ L:Matrix (Fin A.rank) m K,∃ R:Matrix n (Fin A.rank) K,L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A:Matrix m n K) :
    ∃ X:Matrix m (Fin A.rank) K,∃ Y:Matrix (Fin A.rank) n K,X * Y = A:= by
  obtain ⟨f,g,h⟩:= (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_,_,skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A:Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X:Matrix m p K,∃ Y:Matrix p n K,X * Y = A:= by
  constructor
  · intro h
    obtain ⟨X,Y,e⟩:= factor_rank A
    obtain ⟨f⟩:= Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_,_,(extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X,Y,rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r:ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h:LowRank r A):A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h:LowRank r A) (hp:⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X:Matrix m p K,∃ Y:Matrix p n K,X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h:LowRank r A) :
    ∃ X:Matrix m (Fin ⌊r⌋₊) K,∃ Y:Matrix (Fin ⌊r⌋₊) n K,X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h:LowRank r A) {L:Type*} [Field L] (σ:K →+* L) :
    LowRank r (A.map σ):= by
  simpa only [LowRank,rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f:p→ m} {g:p→ n}
    (h:(A.submatrix f g).det ≠ 0) (j:p) (k:n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det:= by
  let M:= A.submatrix f g
  let Y:= M⁻¹ * A.submatrix f id
  have e:M * Y = A.submatrix f id:= by
    unfold Y
    rw [← Matrix.mul_assoc,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply,Function.update_self]
    simpa only [mul_apply,mul_comm,smul_eq_mul,submatrix_apply,id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply,Function.update_of_ne hy]; rfl
variable [NormedField K]
public structure MaxMinor (A:Matrix m n K) (f:p→ m) (g:p→ n):Prop where
  ne_zero:(A.submatrix f g).det ≠ 0
  le (u:p→ m) (v:p→ n):‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f:p→ m} {g:p→ n}
namespace MaxMinor
theorem transpose (h:MaxMinor A f g):MaxMinor Aᵀ g f:= by
  constructor
  · rw [← transpose_submatrix,det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix,← transpose_submatrix,det_transpose,det_transpose]
    exact h.le u v
theorem inj_rows (h:MaxMinor A f g):Function.Injective f:= by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply,e]))
theorem inj_cols (h:MaxMinor A f g):Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h:MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id):= by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero,one_mul,← norm_mul,← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h:MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹):= by
  have:= h.transpose.small_right.transpose
  rwa [transpose_mul,transpose_nonsing_inv,transpose_submatrix,transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp:Fintype.card p ≤ A.rank) :
    ∃ f:p ↪ m,∃ g:p ↪ n,MaxMinor A f g:= by
  obtain ⟨u,v,h⟩:= A.exists_submatrix_det_ne_zero hp
  have:Nonempty ((p→ m) × (p→ n)):= ⟨(u,v)⟩
  obtain ⟨⟨f,g⟩,hfg⟩:= Finite.exists_max
    (fun t:(p→ m) × (p→ n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm:MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u,v))),fun a b => hfg (a,b)⟩
  exact ⟨⟨f,mm.inj_rows⟩,⟨g,mm.inj_cols⟩,mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r:ℝ}
theorem exists_interpolation [DecidableEq p] (hp:Fintype.card p = A.rank) :
    ∃ g:p ↪ n,∃ Y:Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1:= by
  obtain ⟨f,g,mm⟩:= exists_maxMinor hp.le
  refine ⟨g,_,?_,mm.small_right,?_⟩
  · rw [← Matrix.mul_assoc,skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs:MatSmall a A) (hp:A.rank ≤ Fintype.card p) :
    ∃ X:Matrix m p K,∃ Y:Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y:= by
  obtain ⟨g,Y,e,hY,_⟩:= exists_interpolation (A:= A) (Fintype.card_fin _)
  obtain ⟨f⟩:= Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_,_,(extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective,hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h:LowRank r A) (hs:MatSmall a A)
    (hp:⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X:Matrix m p K,∃ Y:Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h:LowRank r A) (hs:MatSmall a A) :
    ∃ X:Matrix m (Fin ⌊r⌋₊) K,∃ Y:Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι:Type*} [DecidableEq ι]
variable {μ ν:ι→ Type*} {M N:∀ i,Matrix (μ i) (ν i) K}
variable {P Q:ι→ Matrix m n K} {r:ι→ ℝ} {a:ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h:∀ i,MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M):= by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e:i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e,norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h:∀ i,MatSmall a (P i)) :
    MatSmall a (blockDiagonal P):= by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i,Fintype (μ i)] [∀ i,Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M:∀ i,Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i,(M i).rank:= by
  calc
    _ = Fintype.card (Σ i,Fin (M i).rank):= ?_
    _ = _:= by simp only [Fintype.card_sigma,Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_,_,(blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L,blockDiagonal' R,?_⟩
    rw [← blockDiagonal'_mul,← blockDiagonal'_mul,← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P:ι→ Matrix m n K) :
    (blockDiagonal P).rank = ∑ i,(P i).rank:= by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal,← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h:∀ i,LowRank (r i) (M i)) :
    LowRank (∑ i,r i) (blockDiagonal' M):= by
  rw [LowRank,rank_blockDiagonal',Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h:∀ i,LowRank (r i) (P i)) :
    LowRank (∑ i,r i) (blockDiagonal P):= by
  rw [LowRank,rank_blockDiagonal,Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h:∀ i,Near (r i) a (M i) (N i)) :
    Near (∑ i,r i) a (blockDiagonal' M) (blockDiagonal' N):= by
  unfold Near at h
  choose X hX e using h
  refine ⟨_,LowRank.blockDiagonal' hX,?_⟩
  rw [← blockDiagonal'_sub,← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h:∀ i,Near (r i) a (P i) (Q i)) :
    Near (∑ i,r i) a (blockDiagonal P) (blockDiagonal Q):= by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal,← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAT.MatrixApprox
end
end
end

-- Shared.PolyAction.Coords
section
section
noncomputable section
namespace OAT.PolyAction
variable {σ:Type*} {d:ℕ}
private lemma degree_opt (m:Option σ →₀ ℕ):m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)
public def Mon.homogEquiv:Mon σ d ≃ {m:Option σ →₀ ℕ // m.degree = d} where
  toFun m:= ⟨m.val.optionElim (d - m.val.degree),by
    rw [degree_opt,Finsupp.some_optionElim,Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m:= ⟨m.val.some,by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m:= Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m:= Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have:= (degree_opt m.val).symm.trans m.property
          omega,Finsupp.optionElim_some]
@[simp] lemma Mon.homogEquiv_apply (m:Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl
theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ):= by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose,Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega,Nat.choose_symm_add]
variable {R S:Type*}
section
variable [CommMonoid R] [CommMonoid S]
lemma map_evalVec {F:Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f:F) (x:σ→ R) (m:Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m:= by
  simp only [evalVec,map_finsuppProd,map_pow]
lemma evalVec_prod [Fintype σ] (x:σ→ R) (m:Mon σ d) :
    evalVec d x m = ∏ i,x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] lemma evalVec_apply_zero (x:σ→ R):evalVec d x 0 = 1:= by
  simp [evalVec]
lemma evalVec_smul (a:R) (x:σ→ R) (m:Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m:= by
  simp only [evalVec,Finsupp.prod,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]
end
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
public def coeffVec (d:ℕ):MvPolynomial σ R →ₗ[R] (Mon σ d→ R) where
  toFun p m:= coeff m.val p
  map_add' p q:= by funext m; simp [coeff_add_apply]
  map_smul' a p:= by funext m; simp
lemma coeffVec_apply (m:Mon σ d) (p:MvPolynomial σ R):coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q:MvPolynomial σ R} (hp:p.totalDegree ≤ d) (hq:q.totalDegree ≤ d)
    (h:coeffVec d p = coeffVec d q):p = q:= by
  ext m
  by_cases hm:m.degree ≤ d
  · exact congrFun h ⟨m,hm⟩
  · have H (r:MvPolynomial σ R) (hr:r.totalDegree ≤ d):coeff m r = 0:= by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
lemma coeffVec_map (f:R →+* S) (p:MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m):= by
  funext m
  exact coeff_map_apply f p m.val
variable [Finite σ]
public def fromCoeffs:(Mon σ d→ R) →ₗ[R] MvPolynomial σ R where
  toFun c:= ∑ m,monomial m.val (c m)
  map_add' c b:= by simp [Finset.sum_add_distrib]
  map_smul' a c:= by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
lemma fromCoeffs_apply (c:Mon σ d→ R) :
    fromCoeffs c = ∑ m,monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c:Mon σ d→ R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le
@[simp] lemma coeffVec_fromCoeffs (c:Mon σ d→ R):coeffVec d (fromCoeffs c) = c:= by
  classical
  funext m
  simp [coeffVec_apply,fromCoeffs_apply,coeff_sum_apply,Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
lemma map_fromCoeffs (f:R →+* S) (c:Mon σ d→ R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)):= by
  simp only [fromCoeffs_apply,map_sum,map_monomial]
lemma eval₂Hom_fromCoeffs (f:R →+* S) (x:σ→ S) (c:Mon σ d→ R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x:= by
  simp only [fromCoeffs_apply,map_sum,eval₂Hom_monomial,dotProduct,evalVec]
lemma eval_fromCoeffs (x:σ→ R) (c:Mon σ d→ R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c
lemma aeval_fromCoeffs [Algebra R S] (x:σ→ S) (c:Mon σ d→ R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c
lemma coeffVec_dotProduct (x:σ→ R) {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p:= by
  rw [← eval_fromCoeffs,fromCoeffs_coeffVec hp]
lemma map_coeffVec_dotProduct (f:R →+* S) (x:σ→ S)
    {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p:= by
  rw [← eval₂Hom_fromCoeffs,fromCoeffs_coeffVec hp]
end OAT.PolyAction
end
end
end

-- Arith.Gauge.Exact
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U:Type*} [AddCommGroup U] [Module K U] {ι κ:Type*} {v:P}
section
variable {i:U →ₗ[K] V} {p:V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
public def CompatibleDet (i:U →ₗ[K] V) (p:V →ₗ[K] W) (b:Basis ι K U) (c:Basis κ K W)
    (d:Basis (ι ⊕ κ) K V):Prop :=
  ∀ (x:ι→ U) (y:κ→ V),d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)
theorem exists_compatibleDet (hi:Injective i) (hp:Surjective p) (hip:Exact i p)
    (b:Basis ι K U) (c:Basis κ K W):∃ d,CompatibleDet i p b c d:= by
  obtain ⟨s,hs⟩:= i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e,rfl,rfl⟩:= hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm,fun x y => ?_⟩
  rw [Basis.det_apply,Basis.det_apply,Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply,Basis.map_repr]
lemma le_of_small_loss (C:ℝ) {x y:ℝ}
    (h:∀ ε:ℝ,0 < ε→ x ≤ y + C * ε):x ≤ y:= by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b:Basis ι K U} {c:Basis κ K W} {d:Basis (ι ⊕ κ) K V} {g:V→ ℝ}
theorem IsGauge.logDet_exact_le (hg:IsGauge v g)
    (h:CompatibleDet i p b c d) (hp:Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c:= by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q:= Gauge.quotient g p
  obtain ⟨a,ha⟩:= exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a',ha'⟩:= exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd:= h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A,hA⟩:= exists_basis_det (x:= Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost,hA,hd,map_mul,log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  have hpos j:y j ≠ 0:= by
    have:= A.ne_zero (.inr j)
    rwa [hA,Sum.elim_inr] at this
  have hs:= Finset.sum_le_sum (s:= Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'
private theorem IsGauge.adapt (hg:IsGauge v g) (hi:Injective i) (b:Basis ι K U)
    (d e:Basis (ι ⊕ κ) K V) (s:Finset ι) :
    ∃ A:Basis (ι ⊕ κ) K V,(∀ j ∈ s,A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)):= by
  induction s using Finset.induction_on with
  | empty => exact ⟨e,by simp,by simp⟩
  | insert j s hj ih =>
    obtain ⟨A,hA,hc⟩:= ih
    let f:U →ₗ[K] (s→ K):= LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have:= b.equivFun.symm.finiteDimensional
    have hf:LinearMap.ker f ≠ ⊥:= by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi,Fintype.card_coe,Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x,hx,hx0⟩:= Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l,hl,a,ha,hca⟩:= hg.exists_exchange d A (x:= i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l),?_,?_⟩
    · intro k hk
      rw [Basis.reindex_apply,Equiv.symm_swap,ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left,Function.update_self]
        exact Set.mem_range_self _
      · have hkl:Sum.inl k ≠ l:= by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k,hk⟩)
        have hkj:k ≠ j:= fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl,Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
      linear_combination hc + hca
theorem IsGauge.le_logDet_exact (hg:IsGauge v g)
    (h:CompatibleDet i p b c d) (hi:Injective i) (hp:Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)):= by
  rw [← sub_le_iff_le_add,Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A,hA,he⟩:= hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y:= fun j => A (.inr j)
  have hd:= h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx,fun _ => rfl⟩] at hd
  have hn:= (d.isUnit_det A).ne_zero
  rw [hd,mul_ne_zero_iff] at hn
  obtain ⟨a,rfl⟩:= exists_basis_det b hn.1
  obtain ⟨a',ha⟩:= exists_basis_det c hn.2
  have hq:= hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs:= Finset.sum_le_sum (s:= Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd,← ha,map_mul,log_mul (det_pos ..).ne' (det_pos ..).ne',Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i:U →ₗ[K] V} {p:V →ₗ[K] W}
variable {g:P→ V→ ℝ} (hg:Good g)
include hg
theorem cost_exact_le (hi:Injective i) (hp:Surjective p) (hip:Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p):= by
  have:= FiniteDimensional.of_injective i hi
  have:= FiniteDimensional.of_surjective p hp
  obtain ⟨d,hd⟩:= exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)
theorem le_cost_exact (hi:Injective i) (hp:Surjective p) (hip:Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V):= by
  have:= FiniteDimensional.of_injective i hi
  have:= FiniteDimensional.of_surjective p hp
  obtain ⟨d,hd⟩:= exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)
theorem cost_submodule_quotient_le (S:Submodule K V) :
    cost g ≤ cost (fun v (x:S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ) :=
  hg.cost_exact_le (i:= S.subtype) (p:= S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
theorem le_cost_submodule_quotient (S:Submodule K V) :
    cost (fun v (x:S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i:= S.subtype) (p:= S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
variable {h:P→ W→ ℝ} {r:P→ U→ ℝ} {E F:P→ ℝ}
theorem le_cost_exact_of_bound
    (hr:Good r) (hh:Good h) (hi:Injective i) (hp:Surjective p) (hip:Exact i p)
    (hE:Light E) (hF:Light F)
    (he:∀ v x,r v x ≤ exp (E v) * g v (i x))
    (hf:∀ v y,h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F:= by
  have:= FiniteDimensional.of_injective i hi
  have:= FiniteDimensional.of_surjective p hp
  have hf' (v) (z):h v z ≤ exp (F v) * Gauge.quotient (g v) p z:= by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip
theorem cost_exact_le_of_bound
    (hr:Good r) (hh:Good h) (hi:Injective i) (hp:Surjective p) (hip:Exact i p)
    (hE:Light E) (hF:Light F)
    (he:∀ v x,g v (i x) ≤ exp (E v) * r v x)
    (hf:∀ v z,Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F:= by
  have:= FiniteDimensional.of_injective i hi
  have:= FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip
theorem le_cost_of_surjective
    (hh:Good h) (hp:Surjective p) (hF:Light F)
    (hf:∀ v y,h v (p y) ≤ exp (F v) * g v y) :
    cost (fun v (x:LinearMap.ker p) => g v x) + cost h
      ≤ cost g + finrank K (LinearMap.ker p) * log (finrank K V) + finrank K W * mean F:= by
  simpa only [mean_zero,zero_add] using hg.le_cost_exact_of_bound
    (hg.submodule (LinearMap.ker p)) hh (LinearMap.ker p).subtype_injective hp
    (LinearMap.exact_subtype_ker_map p) light_zero hF (by simp) hf
end Good
variable {g:P→ V→ ℝ} {h:P→ W→ ℝ} {E F:P→ ℝ}
private lemma nonbot_map {p:W →ₗ[K] V} (hp:Injective p)
    {S:Submodule K W} (hS:S ≠ ⊥):S.map p ≠ ⊥:= by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace Detect
variable (d:Detect g E)
include d
theorem comp {p:W →ₗ[K] V} (hp:Injective p):Detect (fun v x => g v (p x)) E:= by
  intro S hS
  obtain ⟨f,⟨_,⟨x,hx,rfl⟩,hf⟩,hb⟩:= d _ (nonbot_map hp hS)
  exact ⟨f.comp p,⟨x,hx,hf⟩,fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
theorem submodule (S:Submodule K V):Detect (fun v (x:S) => g v x) E :=
  d.comp S.subtype_injective
theorem of_bound {h:P→ V→ ℝ}
    (hb:∀ v x,g v x ≤ exp (F v) * h v x):Detect h (fun v => E v + F v):= by
  intro S hS
  obtain ⟨f,hf,hb'⟩:= d S hS
  refine ⟨f,hf,fun v x hx => (hb' v x hx).trans ?_⟩
  rw [exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ..) (exp_pos _).le
theorem neg_le_height [Laws P] (hg:Good g) (hE:Light E) {x:V} (hx:x ≠ 0) :
    - mean E ≤ height g x:= by
  obtain ⟨f,⟨y,hy,hyf⟩,hf⟩:= d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne:f x ≠ 0:= by
    obtain ⟨a,rfl⟩:= Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul,h,smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end Detect
theorem detect_test [Finite ι] {f:V →ₗ[K] (ι→ K)} (hf:Injective f) :
    Detect (fun v => test v f) (fun _:P => 0):= by
  intro S hS
  obtain ⟨x,hx,hx0⟩:= Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨i,hi⟩:∃ i,f x i ≠ 0:= by simpa [funext_iff] using ((map_ne_zero_iff f hf).mpr hx0)
  exact ⟨(LinearMap.proj i).comp f,⟨x,hx,hi⟩,fun v y _ => by
    rw [exp_zero,one_mul]; exact le_test v f y i⟩
namespace Detect
variable [FiniteDimensional K V]
theorem exists_line [Nontrivial V] (d:Detect g E) :
    ∃ S:Submodule K V,finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E:= by
  let P' (S:Submodule K V):= ∀ T:Submodule K V,¬ T ≤ S →
    ∃ f:V →ₗ[K] K,S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v,∀ x ∈ T,abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S,⟨hS,hP⟩,hmin⟩:= (measure (fun S:Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤,top_ne_bot,fun _ h => (h le_top).elim⟩
  refine ⟨S,le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS),?_⟩
  · obtain ⟨f,⟨x,hx,hxf⟩,hf⟩:= d S hS
    let R:= S ⊓ LinearMap.ker f
    have hRS:R < S:= lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot:R = ⊥:= by
      by_contra hn
      refine hmin R ⟨hn,?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht:T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h),fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩:= hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin:Injective (f.comp S.subtype):= by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy':y.val ∈ R:= ⟨y.prop,hy⟩
      rw [hbot,Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn:¬ T.comap S.mkQ ≤ S:= by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩:= S.mkQ_surjective y
      have hx:x ∈ LinearMap.ker S.mkQ:= by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩:= hP _ hn
    refine ⟨S.liftQ f hS,?_,?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy
open scoped QuotientGroup
private theorem bound_aux [Laws P] (d:Detect g E) (hg:Good g) (hE:Light E)
    (N:ℕ) (hN:finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g:= by
  induction n:finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton,← n,Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩:= d.exists_line
    have hr:= S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq:= ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have:= Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x,hx⟩:= exists_ne (0:S)
    have hx':= (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he:= hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx,hS,Nat.cast_one,one_mul] at he
    have hl:= Real.log_le_log (by exact_mod_cast Module.finrank_pos (R:= K) (M:= V))
      (Nat.cast_le (α:= ℝ) |>.mpr hN)
    rw [← n,← hr,Nat.cast_add,Nat.cast_one]
    linear_combination hq + hx' + he + hl
theorem le_cost [Laws P] (d:Detect g E) (hg:Good g) (hE:Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl
end Detect
lemma le_of_le_all_exp_mul {x y:ℝ} (hy:0 ≤ y)
    (h:∀ ε,0 < ε→ x ≤ exp ε * y):x ≤ y:= by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h':= h 1 one_pos
    rw [← e,mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl:= le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g:V→ ℝ} {h:W→ ℝ} (hg:IsSeminorm v g) (hh:IsGauge v h)
    (f:V →ₗ[K] K) {C:ℝ} (hC:0 ≤ C)
    (z:V ⊗[K] W) (hf:∀ l:W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z):= by
  have h0:= mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩:= hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply,evalLeft_right]
  have hi:= hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi,mul_left_comm,mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb:= hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub,exp_log hi,div_mul_eq_mul_div] at hb
theorem Detect.tensor [FiniteDimensional K W] (d:Detect g E) (d':Detect h F)
    (hg:Good g) (hh:Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))):= by
  intro S hS
  let T:= ⨆ l:W →ₗ[K] K,S.map (evalRight l)
  have hT' (l:W →ₗ[K] K) (z) (hz:z ∈ S):evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT:T ≠ ⊥:= by
    obtain ⟨z,hz,hz0⟩:= Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l:W →ₗ[K] K):evalRight l z = 0:= by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩:= d _ hT
  have hn:S.map (evalLeft f) ≠ ⊥:= by
    intro he
    have ht:T ≤ LinearMap.ker f:= by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0:evalLeft f z = 0:= by
        have:evalLeft f z ∈ S.map (evalLeft f):= ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker,← evalLeft_right,h0,map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩:= d' _ hn
  refine ⟨l.comp (evalLeft f),⟨z,hz,hzl⟩,fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy':= evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add,exp_add]
  ring
variable [Fintype ι] [DecidableEq ι]
public def Framed (v:P) (g:V→ ℝ) (b:Basis ι K V) (t:ℝ):Prop :=
  ∀ ε:ℝ,0 < ε→ ∃ a:Basis ι K V,∃ w:ι→ ℝ,
    (∀ i,g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i,abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i,w i) - log (abv v (b.det a)) = t
theorem IsGauge.framed {g:V→ ℝ} (hg:IsGauge v g) (b:Basis ι K V) :
    Framed v g b (logDet v g b):= by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have:Nonempty (Basis ι K V):= ⟨b⟩
    exact ⟨b,0,isEmptyElim,fun _ => isEmptyElim,by simp [logDet,frameCost]⟩
  obtain ⟨a,ha⟩:= exists_frame v g b hε
  let c:= (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn:(1:ℝ) ≤ Fintype.card ι:= by exact_mod_cast (Fintype.card_pos (α:= ι))
  have hn':= zero_lt_one.trans_le hn
  have hc0:= sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc:0 ≤ c:= div_nonneg hc0 hn'.le
  have hc':c ≤ ε:= (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a,fun i => log (g (a i)) - c,fun i => ?_,fun x i => ?_,?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne',frameCost]
    ring
theorem IsGauge.logDet_of_framed {g:V→ ℝ} (hg:IsGauge v g)
    {b:Basis ι K V} {t} (h:Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)):= by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩:= h ε hε
    have h':= hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩:= h ε hε
    have h':= le_logDet_of_repr (g:= g) (v:= v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he
theorem Good.cost_of_framed [Laws P] (hg:Good g) {b:Basis ι K V}
    {T:P→ ℝ} {t} (hm:HasMean T t)
    (h:∀ v,Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V):= by
  have h' v:= (hg.isGauge v).logDet_of_framed (h v)
  have hc:= hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
theorem det_tensorProduct (b a:Basis ι K V) (c d:Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι:= by
  rw [Basis.det_apply,Basis.det_apply,Basis.det_apply,← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply,Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm]
  rfl
theorem Framed.tensor {g:V→ ℝ} {h:W→ ℝ}
    {b:Basis ι K V} {c:Basis κ K W}
    {s t} (hs:Framed v g b s) (ht:Framed v h c t)
    (hg:IsSeminorm v g) (hh:IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t):= by
  intro ε hε
  obtain ⟨a,u,ha,hr,rfl⟩:= hs _ (half_pos hε)
  obtain ⟨d,w,hd,hd',rfl⟩:= ht _ (half_pos hε)
  refine ⟨a.tensorProduct d,fun i => u i.1 + w i.2,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring,exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring,exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct,map_mul,map_pow,map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow,log_pow,Module.finrank_eq_card_basis b,Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg:Good g) (hh:Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)):= by
  let b:= Module.finBasis K V
  let c:= Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))
theorem det_dualBasis (b a:Basis ι K V) :
    b.dualBasis.det a.dualBasis = (b.det a)⁻¹:= by
  have hi:= Basis.det_mul_det b a b
  rw [Basis.det_self] at hi
  rw [← eq_inv_of_mul_eq_one_right hi,Basis.det_apply,Basis.det_apply,
    ← Matrix.det_transpose (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply,Basis.dualBasis_repr]
theorem Framed.dual {g:V→ ℝ} {b:Basis ι K V} {t}
    (ht:Framed v g b t) (hg:IsGauge v g) :
    Framed v (dual v g) b.dualBasis (-t):= by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩:= ht ε hε
  refine ⟨a.dualBasis,fun i => - w i,fun i => ?_,fun f i => ?_,?_⟩
  · rw [← sub_eq_add_neg]
    exact hg.dual_le (exp_pos _).le (fun x => by simpa using hr x i)
  · rw [Basis.dualBasis_repr,sub_neg_eq_add,mul_comm]
    exact (hg.apply_le_dual f (a i)).trans
      (mul_le_mul_of_nonneg_left (ha i) (hg.dual_nonneg _))
  · rw [Finset.sum_neg_distrib,det_dualBasis,map_inv₀,log_inv]
    ring
theorem Good.cost_dual [Laws P] [FiniteDimensional K V] (hg:Good g) :
    cost (fun v => Gauge.dual v (g v)) ≤ - cost g ∧
    - cost g ≤ cost (fun v => Gauge.dual v (g v)) + finrank K V * log (finrank K V):= by
  let b:= Module.finBasis K V
  have h:= hg.dual.cost_of_framed (hg.hasMean_logDet b).neg
    (fun v => ((hg.isGauge v).framed b).dual (hg.isGauge v))
  rwa [show finrank K (V →ₗ[K] K) = _ from Subspace.dual_finrank_eq] at h
theorem det_pi_basis (b a:Basis ι K V) :
    (Pi.basis (fun _:κ => b)).det (Pi.basis (fun _:κ => a)) =
      b.det a ^ Fintype.card κ:= by
  let e:= (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he:(Pi.basis (fun _:κ => b)).toMatrix (Pi.basis (fun _:κ => a)) =
      (Matrix.blockDiagonal (fun _:κ => b.toMatrix a)).submatrix e e:= by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply,Pi.basis_repr,Pi.basis_apply,Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l):κ→ V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h:i = j
    · rw [h,Pi.single_eq_same,Matrix.blockDiagonal_apply_eq,Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h,map_zero,Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply,he,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal,
    Finset.prod_const,Finset.card_univ,Basis.det_apply]
theorem Framed.copies {g:V→ ℝ} {b:Basis ι K V} {t}
    (ht:Framed v g b t) (hg:IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _:κ => b)) (Fintype.card κ * t):= by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩:= ht ε hε
  refine ⟨Pi.basis (fun _:κ => a),fun i => w i.2,fun i => ?_,fun x i => ?_,?_⟩
  · rw [Pi.basis_apply,hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis,map_pow,log_pow,Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_sub]
omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg:Good g) :
    cost (fun v => Gauge.copies (ι:= κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι:= κ) (g v)) +
      finrank K (κ→ V) * log (finrank K (κ→ V)):= by
  let b:= Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))
end OAT.Arith.Gauge
end
end
end

-- Arith.Place.Product
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAT.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective:Function.Injective (inf (K:= K)):= fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective:Function.Injective (fin (K:= K)):= fun _ _ => fin.inj
lemma finprod_split {M:Type*} [CommMonoid M] {f:Place K→ M}
    (hf:Function.HasFiniteMulSupport f) :
    ∏ᶠ v,f v = (∏ w:InfinitePlace K,f (inf w)) * ∏ᶠ w:FinPlace K,f (fin w):= by
  have he:Set.range (inf (K:= K)) ∪ Set.range fin = Set.univ:= by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd:Disjoint (Set.range (inf (K:= K))) (Set.range fin):= by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f,← he,finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _),finprod_mem_range inf_injective,finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M:Type*} [AddCommMonoid M] {f:Place K→ M}
    (hf:Function.HasFiniteSupport f) :
    ∑ᶠ v,f v = (∑ w:InfinitePlace K,f (inf w)) + ∑ᶠ w:FinPlace K,f (fin w):= by
  have he:Set.range (inf (K:= K)) ∪ Set.range fin = Set.univ:= by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd:Disjoint (Set.range (inf (K:= K))) (Set.range fin):= by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finsum_mem_univ f,← he,finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _),finsum_mem_range inf_injective,finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x:K} (hx:x ≠ 0) :
    ∏ᶠ v:Place K,v.abv x ^ v.deg = 1:= by
  have h:Function.HasFiniteMulSupport (fun v:Place K => v.abv x ^ v.deg):= by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e:v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e,one_pow])
  have hf:(∏ᶠ v:FinPlace K,v.mathlib x) = ∏ᶠ v:FinitePlace K,v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f:= fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin,deg_fin,FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x:K) :
    ∑ᶠ v:Place K,v.weight * Real.log (v.abv x) = 0:= by
  by_cases hx:x = 0
  · simp [hx]
  have h:= congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one,Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v:Place K,Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K:ℝ)⁻¹:= by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight,Real.log_pow]
          ring
    _ = 0:= by rw [h,zero_mul]
end Place
open Function
section
variable {α β M:Type*} [DecidableEq β] [AddCommMonoid M]
variable (p:α→ β) {f:α→ M}
lemma finsum_fiber (hf:HasFiniteSupport f) :
    ∑ᶠ b,∑ᶠ a,(if p a = b then f a else 0) = ∑ᶠ a,f a:= by
  rw [finsum_eq_sum f hf,← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf:HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a,if p a = b then f a else 0:= by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf:HasFiniteSupport f) :
    HasSum f (∑ᶠ a,f a):= by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf:HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a,if p a = b then f a else 0) (∑ᶠ a,f a):= by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
noncomputable local instance _linst_56f5_primes_fact_1:∀ (p:Nat.Primes),Fact (Nat.Prime ↑p):= @_root_.OAT.Arith.primes_fact
public def place:Emb K→ Place K
  | ⟨none,σ⟩ => .inf (.mk σ)
  | ⟨some _,σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ:K →+* ℂ):place ⟨none,σ⟩ = .inf (.mk σ):= rfl
lemma place_some (p:Nat.Primes) (σ:K →+* PadicAlgCl p.val) :
    place ⟨some p,σ⟩ = (PPlace.ofEmb σ).place:= rfl
@[simp] lemma base_place (σ:Emb K):σ.place.base = σ.base:= by
  rcases σ with ⟨(_ | p),σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ:Emb K):σ.place.abv = σ.abv:= by
  rcases σ with ⟨(_ | p),σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f:K →+* L) (σ:Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v:Place K) :
    Nat.card {σ:K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg:= by
  cases v with
  | inf w =>
    have h:Nat.card {σ:K →+* ℂ // InfinitePlace.mk σ = w} = w.mult:= by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u:PPlace K w.resPrime.val:= ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective:Surjective (place (K:= K)):= by
  intro v
  have h:= card_place_fiber v
  have:0 < _:= h.symm ▸ v.deg_pos
  obtain ⟨σ⟩:= (Nat.card_pos_iff.mp this).1
  exact ⟨_,σ.property⟩
lemma expect_place (b:Option Nat.Primes) (f:Place K→ ℝ) :
    (𝔼 σ:K →+* closureAt b,f (place ⟨b,σ⟩)) =
      ∑ᶠ v:Place K,if v.base = b then v.weight * f v else 0:= by
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,NumberField.Embeddings.card,
    div_eq_mul_inv,← finsum_sum_filter (fun σ => place ⟨b,σ⟩),finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h:= card_place_fiber v
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g:= fun _ => f v),Finset.sum_const,h,nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero,zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E:Type*} [Field E]
lemma light_comp_place (i:K →+* E) (f:Place K→ ℝ) (hf:HasFiniteSupport f) :
    light fun σ:Emb E => f (σ.comap i).place:= by
  have h:HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_,(hasSum_fiber Place.base h).summable,fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f:Place K→ ℝ) (hf:HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i:K →+* E) (f:Place K→ ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v:Place K,if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i:K →+* E) (f:Place K→ ℝ) (hf:HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v:Place K,v.weight * f v:= by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f:Place K→ ℝ) (hf:HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v,v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i:K →+* L) {M:Type*} [Zero M] {f:Place K→ M}
    (hf:HasFiniteSupport f):HasFiniteSupport (fun w:Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i:K →+* L) {f:Place K→ ℝ} (hf:HasFiniteSupport f) :
    (∑ᶠ w:Place L,w.weight * f (w.comap i)) = ∑ᶠ v,v.weight * f v:= by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i:K →+* L) (v:Place K) :
    (∑ᶠ w:Place L,if w.comap i = v then w.weight else 0) = v.weight:= by
  have hf:HasFiniteSupport (fun u => if u = v then (1:ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh:= weighted_comap i hf
  rw [finsum_eq_single (fun v':Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i:K →+* L):Surjective (comap i):= by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K:Type*) [Field K] [NumberField K] (b:Option Nat.Primes) :
    (∑ᶠ v:Place K,if v.base = b then v.weight else 0) = 1:= by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _:Place K => 1)).symm
lemma base_surjective:Surjective (base (K:= K)):= by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M:Type*} [Zero M] {f:Option Nat.Primes→ M}
    (hf:HasFiniteSupport f):HasFiniteSupport (fun v:Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K:Type*) [Field K] [NumberField K]
    {f:Option Nat.Primes→ ℝ} (hf:HasFiniteSupport f) :
    (∑ᶠ v:Place K,v.weight * f v.base) = ∑ᶠ b,f b:= by
  rw [← finsum_fiber (f:= fun v:Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K:= K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v:Place K,if v.base = b then v.weight else 0) * f b:= by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _:= by rw [sum_weight_base,one_mul]
lemma weight_le_one (v:Place K):v.weight ≤ 1:= by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v:Place K):(Module.finrank ℚ K:ℝ)⁻¹ ≤ v.weight:= by
  rw [weight,← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v:Place K):v.deg ≤ Module.finrank ℚ K:= by
  have hd:0 < (Module.finrank ℚ K:ℝ):= by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v:Place ℚ):v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v:Place ℚ):v.weight = 1:= by simp [weight]
lemma sum_weight_inf (K:Type*) [Field K] [NumberField K] :
    (∑ v:InfinitePlace K,(inf v).weight) = 1:= by
  have hf:HasFiniteSupport (fun w:Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none,finsum_split hf]
  simp
end Place
end OAT.Arith
end
end
end

-- Shared.PolyAction.Basic
section
section
noncomputable section
namespace OAT.PolyAction
variable {σ τ υ:Type*} {R S:Type*} {I J K:Type*} {d:ℕ}
section
variable [CommMonoid R] [CommMonoid S]
public def monoEval (m:σ →₀ ℕ) (x:σ→ R):R :=
  m.prod (fun i n => x i ^ n)
lemma evalVec_eq (x:σ→ R) (m:Mon σ d):evalVec d x m = monoEval m.val x :=
  rfl
lemma monoEval_prod [Fintype σ] (m:σ →₀ ℕ) (x:σ→ R) :
    monoEval m x = ∏ i,(x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)
@[simp] lemma monoEval_zero (x:σ→ R):monoEval 0 x = 1:= by
  simp [monoEval]
lemma monoEval_add (m n:σ →₀ ℕ) (x:σ→ R) :
    monoEval (m + n) x = monoEval m x * monoEval n x:= by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp] lemma monoEval_single (i:σ) (n:ℕ) (x:σ→ R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n:= by
  simp [monoEval]
lemma monoEval_mul (m:σ →₀ ℕ) (x y:σ→ R) :
    monoEval m (x * y) = monoEval m x * monoEval m y:= by
  simp [monoEval,mul_pow,Finsupp.prod,Finset.prod_mul_distrib]
lemma monoEval_mapDomain (f:σ→ τ) (m:σ →₀ ℕ) (x:τ→ R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f):= by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma map_monoEval {F:Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f:F) (m:σ →₀ ℕ) (x:σ→ R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)):= by
  simp [monoEval,map_finsuppProd]
end
open MvPolynomial
open scoped Matrix
variable [CommSemiring R] [CommSemiring S]
lemma monoEval_X (m:σ →₀ ℕ) :
    monoEval m X = monomial m (1:R):= by
  rw [monomial_eq,map_one,one_mul,monoEval]
lemma bind₁_monomial_eq (f:τ→ MvPolynomial σ R) (m:τ →₀ ℕ) (c:R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c
lemma bind₁_monomial_one (f:τ→ MvPolynomial σ R) (m:τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f:= by
  rw [bind₁_monomial_eq,map_one,one_mul]
lemma sum_monomial_coeff_on [Fintype I] (idx:I→ σ →₀ ℕ)
    (hi:Function.Injective idx) (p:MvPolynomial σ R)
    (hp:∀ m ∈ p.support,m ∈ Set.range idx) :
    ∑ i,monomial (idx i) (coeff (idx i) p) = p:= by
  classical
  ext m
  by_cases hm:m ∈ Set.range idx
  · obtain ⟨i,rfl⟩:= hm
    simp [coeff_sum,coeff_monomial,hi.eq_iff]
  · have hne (i:I):idx i ≠ m:= fun h => hm ⟨i,h⟩
    have hz:coeff m p = 0:= notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_sum,coeff_monomial,hne,hz]
section subMat
variable (out:I→ τ →₀ ℕ) (inp:J→ σ →₀ ℕ) (f:τ→ MvPolynomial σ R)
lemma subMat_apply (i:I) (j:J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl
lemma map_subMat (φ:R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)):= by
  ext i j
  rw [Matrix.map_apply,subMat_apply,← coeff_map,map_monoEval,subMat_apply]
lemma subMat_X [DecidableEq J] (hi:Function.Injective inp) :
    subMat inp inp X = (1:Matrix J J R):= by
  classical
  ext i j
  simp [subMat_apply,monoEval_X,coeff_monomial,hi.eq_iff,Matrix.one_apply]
public def ClosedOn:Prop :=
  ∀ i,∀ m ∈ (monoEval (out i) f).support,m ∈ Set.range inp
lemma closedOn_X:ClosedOn (R:= R) inp inp X:= by
  classical
  intro i m hm
  rw [monoEval_X,mem_support_iff,coeff_monomial] at hm
  exact ⟨i,of_not_not fun h => hm (if_neg h)⟩
variable {out inp f}
lemma ClosedOn.map (h:ClosedOn out inp f) (φ:R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)):= by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)
lemma ClosedOn.bind (h:ClosedOn out inp f) {p:MvPolynomial τ R}
    (hp:∀ m ∈ p.support,m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support,m ∈ Set.range inp:= by
  intro m hm
  rw [p.as_sum,map_sum,mem_support_iff,coeff_sum] at hm
  obtain ⟨n,hn,hnm⟩:= Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i,rfl⟩:= hp n hn
  rw [bind₁_monomial_eq,coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))
lemma ClosedOn.comp (h:ClosedOn out inp f) {inp':K→ υ →₀ ℕ}
    {g:σ→ MvPolynomial υ R} (hg:ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)):= by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)
lemma coeff_bind₁_of_support [Fintype I] (hi:Function.Injective out)
    {p:MvPolynomial τ R} (hp:∀ m ∈ p.support,m ∈ Set.range out)
    (f:τ→ MvPolynomial σ R) (m:σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i,coeff (out i) p * coeff m (monoEval (out i) f):= by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum,coeff_sum,bind₁_monomial_eq,coeff_C_mul]
lemma coeff_vecMul_subMat [Fintype I] (hi:Function.Injective out)
    {p:MvPolynomial τ R} (hp:∀ m ∈ p.support,m ∈ Set.range out)
    (inp:J→ σ →₀ ℕ) (f:τ→ MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p):= by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm
variable [Fintype J]
lemma ClosedOn.sum_monomial (h:ClosedOn out inp f) (hi:Function.Injective inp) (i:I) :
    ∑ j,monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)
lemma subMat_mul_apply_of_support (hi:Function.Injective inp) {i:I}
    (h:∀ m ∈ (monoEval (out i) f).support,m ∈ Set.range inp)
    (inp':K→ υ →₀ ℕ) (g:σ→ MvPolynomial υ R) (j:K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j:= by
  rw [subMat_apply,← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm
lemma subMat_mul_of_closed (hi:Function.Injective inp)
    (h:ClosedOn out inp f) (inp':K→ υ →₀ ℕ) (g:σ→ MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)):= by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j
lemma map_subMat_mulVec_monoEval (hi:Function.Injective inp)
    (h:ClosedOn out inp f) (φ:R →+* S) (x:σ→ S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)):= by
  funext i
  rw [← map_monoEval,← h.sum_monomial hi i,map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl
lemma subMat_mulVec_monoEval (hi:Function.Injective inp)
    (h:ClosedOn out inp f) (x:σ→ R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x
end subMat
section affine
variable [Fintype σ] (M:Matrix τ σ R) (b:τ→ R)
lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl
lemma eval₂Hom_affine (φ:R →+* S) (x:σ→ S) (i:τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i:= by
  simp [affine,Matrix.mulVec,dotProduct]
lemma eval_affine (x:σ→ R) (i:τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i
lemma map_affine (φ:R →+* S) (i:τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i:= by
  simp [affine]
lemma bind₁_affine (g:σ→ MvPolynomial υ R) (i:τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i
lemma bind₁_affine_affine [Fintype υ] (N:Matrix σ υ R) (c:σ→ R) (i:τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i:= by
  rw [bind₁_affine]
  simp [affine_eq,Matrix.mulVec_add,Matrix.map_mul,RingHom.map_mulVec,
    add_assoc]
lemma bind₁_affine_comp [Fintype υ] (N:Matrix σ υ R) (c:σ→ R) (p:MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p:= by
  simp_rw [bind₁_bind₁,bind₁_affine_affine]
@[simp] lemma affine_one [DecidableEq σ] :
    affine (1:Matrix σ σ R) 0 = X:= by
  funext i
  simp [affine,Matrix.one_apply]
lemma affine_diagonal [DecidableEq σ] (a:σ→ R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X:= by
  funext i
  simp [affine,Matrix.diagonal_apply,apply_ite C]
lemma monoEval_affine_diagonal [DecidableEq σ] (a:σ→ R) (m:σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a):= by
  rw [affine_diagonal,monoEval_mul,Function.comp_def,← map_monoEval,monoEval_X,
    C_mul_monomial,mul_one]
@[simp] lemma coeff_zero_affine (i:τ) :
    coeff 0 (affine M b i) = b i:= by
  classical
  simp [affine,coeff_add,coeff_sum,coeff_C_mul,coeff_X,coeff_C]
@[simp] lemma coeff_single_affine (i:τ) (j:σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j:= by
  classical
  have ne:0 ≠ Finsupp.single j (1:ℕ):= Ne.symm (by simp)
  simp [affine,coeff_add,coeff_sum,coeff_C_mul,coeff_X,coeff_C,ne,
    (Finsupp.single_left_injective (one_ne_zero (α:= ℕ))).eq_iff]
lemma mem_support_affine (i:τ) (m:σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j,m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0):= by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz:0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl,h⟩
    by_cases hs:∃ j,Finsupp.single j 1 = m
    · obtain ⟨j,rfl⟩:= hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j,rfl,h⟩
    push Not at hs
    simp [affine,coeff_add,coeff_sum,coeff_C_mul,coeff_X,coeff_C,hz,hs] at h
  · rintro (⟨j,rfl,hj⟩ | ⟨rfl,hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]
lemma totalDegree_affine_le (i:τ) :
    (affine M b i).totalDegree ≤ 1:= by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j,rfl,-⟩|⟨rfl,-⟩ <;> simp
lemma totalDegree_bind₁_affine_le (p:MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree:= by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p
end affine
lemma totalDegree_monoEval_le {f:τ→ MvPolynomial σ R}
    (hf:∀ i,(f i).totalDegree ≤ d) (m:τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d:= by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))
lemma totalDegree_le_iff_Mon {p:MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support,m ∈ Set.range (@Mon.val σ d):= by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m,h m hm⟩,rfl⟩
  · intro h m hm
    obtain ⟨j,rfl⟩:= h m hm
    exact j.le
section affMat
variable [Fintype σ] (d:ℕ) (M:Matrix τ σ R) (b:τ→ R)
lemma totalDegree_monoEval_affine_le (m:τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree:= by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m
lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)
lemma affMat_apply (m:Mon τ d) (n:Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl
@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1:Matrix σ σ R) 0 = 1:= by
  rw [affMat,affine_one,subMat_X _ Mon.val_injective]
lemma affMat_mul [Fintype υ] (N:Matrix σ υ R) (c:σ→ R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b):= by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]
lemma affMat_mul_linear [Fintype υ] (N:Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0:= by
  simp [affMat_mul]
lemma map_affMat (φ:R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b):= by
  simp_rw [affMat,map_subMat,map_affine]
lemma map_affMat_linear (φ:R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0:= by
  rw [map_affMat]
  congr
  ext; simp
lemma map_affMat_apply {F:Type*} [FunLike F R S] [RingHomClass F R S]
    (φ:F) (m:Mon τ d) (n:Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ:R →+* S)) m) n
lemma affMat_diagonal [DecidableEq σ] (a:σ→ R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a):= by
  ext m n
  simp [affMat_apply,monoEval_affine_diagonal,coeff_monomial,Matrix.diagonal_apply,
    evalVec_eq,Mon.val_injective.eq_iff]
lemma affMat_mulVec_evalVec (x:σ→ R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b):= by
  have h:= subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h
lemma affMat_mulVec_evalVec_linear (x:σ→ R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x):= by
  rw [affMat_mulVec_evalVec,add_zero]
lemma fromCoeffs_affMat (m:Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m
variable {d} [Finite τ]
lemma coeffVec_bind₁_affine {p:MvPolynomial τ R} (hp:p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm
lemma bind₁_affine_fromCoeffs (c:Mon τ d→ R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b):= by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs,coeffVec_fromCoeffs]
end affMat
section Weight
lemma mem_support_monoEval_rel
    (r:(τ →₀ ℕ)→ (σ →₀ ℕ)→ Prop)
    (h0:r 0 0)
    (hadd:∀ {a b c d},r a c→ r b d→ r (a + b) (c + d))
    {f:τ→ MvPolynomial σ R}
    (hf:∀ i,∀ n ∈ (f i).support,r (Finsupp.single i 1) n)
    {m:τ →₀ ℕ} {n:σ →₀ ℕ} (h:n ∈ (monoEval m f).support) :
    r m n:= by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k,hk,hk'⟩:= mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]
variable [Fintype σ] {M:Matrix τ σ R} {b:τ→ R}
lemma mem_support_monoEval_affine_rel
    (r:(τ →₀ ℕ)→ (σ →₀ ℕ)→ Prop)
    (h0:r 0 0)
    (hadd:∀ {a b c d},r a c→ r b d→ r (a + b) (c + d))
    (hM:∀ i j,M i j ≠ 0→ r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb:∀ i,b i ≠ 0→ r (Finsupp.single i 1) 0)
    {m:τ →₀ ℕ} {n:σ →₀ ℕ} (h:n ∈ (monoEval m (affine M b)).support) :
    r m n:= by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j,rfl,hj⟩|⟨rfl,h⟩
  · exact hM i j hj
  · exact hb i h
variable {W:Type*} [AddCommMonoid W] (w:τ→ W) (v:σ→ W)
lemma weight_eq_of_mem_support_monoEval_affine
    (hM:∀ i j,M i j ≠ 0→ v j = w i)
    (hb:∀ i,b i ≠ 0→ 0 = w i)
    {m:τ →₀ ℕ} {n:σ →₀ ℕ}
    (h:n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add,map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_eq_of_affMat
    (hM:∀ i j,M i j ≠ 0→ v j = w i)
    (hb:∀ i,b i ≠ 0→ 0 = w i)
    {m:Mon τ d} {n:Mon σ d} (h:affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
variable [Preorder W] [IsOrderedAddMonoid W]
lemma weight_le_of_mem_support_monoEval_affine
    (hM:∀ i j,M i j ≠ 0→ v j ≤ w i)
    (hb:∀ i,b i ≠ 0→ 0 ≤ w i)
    {m:τ →₀ ℕ} {n:σ →₀ ℕ}
    (h:n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add,map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_le_of_affMat
    (hM:∀ i j,M i j ≠ 0→ v j ≤ w i)
    (hb:∀ i,b i ≠ 0→ 0 ≤ w i)
    {m:Mon τ d} {n:Mon σ d} (h:affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma weight_ge_of_mem_support_monoEval_affine
    (hM:∀ i j,M i j ≠ 0→ v j ≥ w i)
    (hb:∀ i,b i ≠ 0→ 0 ≥ w i)
    {m:τ →₀ ℕ} {n:σ →₀ ℕ}
    (h:n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W:= Wᵒᵈ) w v hM hb h
lemma weight_ge_of_affMat
    (hM:∀ i j,M i j ≠ 0→ v j ≥ w i)
    (hb:∀ i,b i ≠ 0→ 0 ≥ w i)
    {m:Mon τ d} {n:Mon σ d} (h:affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma degree_le_of_affMat {m:Mon τ d} {n:Mon σ d}
    (h:affMat d M b m n ≠ 0):n.val.degree ≤ m.val.degree:= by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h
lemma degree_eq_of_affMat {m:Mon τ d} {n:Mon σ d}
    (h:affMat d M 0 m n ≠ 0):n.val.degree = m.val.degree:= by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h
end Weight
end OAT.PolyAction
namespace OAT.AGL
open Matrix PolyAction
variable {ι R S:Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d:ℕ)
public def sym:AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun:= fun g => affMat d g.lin.val g.offset
    map_one':= affMat_one d
    map_mul':= fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }
lemma val_sym (g:AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset:= rfl
lemma map_sym (φ:R →+* S) (g:AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)
lemma map_val_sym (φ:R →+* S) (g:AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ
lemma sym_mulVec_evalVec (g:AGL ι R) (x:ι→ R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x
open MvPolynomial (aeval X)
variable (ι) in
public def symPoly (d:ℕ):Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))
lemma aeval_symPoly (g:AGL ι R) (m n:Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n:= by
  simp only [symPoly,map_affMat_apply,val_sym]
  congr 1 <;> ext <;> simp
lemma map_symPoly (g:AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)
variable (ι) in
public def symInvPoly (d:ℕ):Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))
lemma aeval_symInvPoly (g:AGL ι R) (m n:Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n:= by
  simp only [symInvPoly,map_affMat_apply,val_sym]
  congr 1 <;> ext <;> simp
lemma map_symInvPoly (g:AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)
end OAT.AGL
end
end
end

-- Arith.AlgHeight.Logs
section
section
noncomputable section
namespace OAT.Arith.Emb
open Real
variable {K L ι:Type*} [Field K] [Field L] (v:Emb K)
section
variable {x y:K} {a b:ℝ}
lemma abv_mul_le (hx:v.abv x ≤ exp a) (hy:v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b):= by
  rw [map_mul,exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le
lemma abv_pow_le (hx:v.abv x ≤ exp a) (n:ℕ) :
    v.abv (x ^ n) ≤ exp (n * a):= by
  rw [map_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hx _
lemma abv_prod_le {s:Finset ι} {f:ι→ K} {g:ι→ ℝ}
    (h:∀ i ∈ s,v.abv (f i) ≤ exp (g i)) :
    v.abv (∏ i ∈ s,f i) ≤ exp (∑ i ∈ s,g i):= by
  rw [map_prod,exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ v.abv.nonneg _) h
lemma abv_prod_le_const {s:Finset ι} {f:ι→ K}
    (h:∀ i ∈ s,v.abv (f i) ≤ exp a) :
    v.abv (∏ i ∈ s,f i) ≤ exp (s.card * a):= by
  simpa using v.abv_prod_le (g:= fun _ ↦ a) h
lemma abv_div_le (hx:v.abv x ≤ exp a) (y:K) :
    v.abv (x / y) ≤ exp (a - log (v.abv y)):= by
  rw [map_div₀,div_eq_mul_inv,sub_eq_add_neg,← log_inv,exp_add]
  exact mul_le_mul hx (le_exp_log _) (inv_nonneg.mpr (v.abv.nonneg _)) (exp_pos _).le
lemma abv_add_le (hx:v.abv x ≤ exp a) (hy:v.abv y ≤ exp a) :
    v.abv (x + y) ≤ exp (v.arch (log 2) + a):= by
  unfold arch
  split
  · rw [exp_add,exp_log (by norm_num),two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [zero_add]
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)
lemma abv_sub_le (hx:v.abv x ≤ exp a) (hy:v.abv y ≤ exp a) :
    v.abv (x - y) ≤ exp (v.arch (log 2) + a):= by
  rw [sub_eq_add_neg]
  exact v.abv_add_le hx (by rwa [v.abv.map_neg])
lemma abv_sum_le_of_card {s:Finset ι} {f:ι→ K} (hb:s.card ≤ exp b)
    (h:∀ i ∈ s,v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s,f i) ≤ exp (v.arch b + a):= by
  unfold arch
  split
  · rw [exp_add]
    refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
  · rename_i hv
    rw [zero_add]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty,map_zero]
      exact (exp_pos _).le
    · exact ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma abv_sum_le {s:Finset ι} {f:ι→ K}
    (h:∀ i ∈ s,v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s,f i) ≤ exp (v.arch (log s.card) + a) :=
  v.abv_sum_le_of_card (le_exp_log _) h
lemma abv_intCast_of_base (hv:v.base = none) (z:ℤ):v.abv z = |(z:ℝ)|:= by
  rcases v with ⟨_ | p,σ⟩
  · change ‖(σ z:ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv
lemma abv_intCast_le {z:ℤ} (hz:|(z:ℝ)| ≤ exp a):v.abv z ≤ exp (v.arch a):= by
  unfold arch
  split <;> rename_i hv
  · rwa [v.abv_intCast_of_base hv]
  · rw [exp_zero]
    exact (v.isNonarchimedean hv).apply_intCast_le_one
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
private lemma log_pair (a:K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0:= by
  let x:Unit→ K:= fun _ ↦ a
  let F:= jointField x
  have:NumberField F:= numberField_jointField (Set.finite_range x)
  let y:F:= jointRep x ()
  let i:= algebraMap F K
  have h:(fun v:Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)):= by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf:= Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf,(mean_comp_place i _ hf).trans (Place.product_formula y)⟩
lemma light_log (x:K):light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1
lemma product_formula (x:K):mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2
lemma isIntegral_iff (a:K) :
    IsIntegral ℤ a ↔ ∀ v:Emb K,v.base ≠ none→ v.abv a ≤ 1:= by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha,fun h ↦ ?_⟩
  let x:Unit→ K:= fun _ ↦ a
  let F:= jointField x
  have:NumberField F:= numberField_jointField (Set.finite_range x)
  let y:F:= jointRep x ()
  let i:= algebraMap F K
  suffices hy:IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v,hv⟩:= place_surjective (Place.fin w)
  obtain ⟨v,rfl⟩:= comap_surjective i v
  rw [← Place.abv_fin,← hv,place_abv]
  apply h v
  rw [← base_comap i,← base_place,hv]
  exact Option.some_ne_none _
end
public def logs (x:ι→ K):ℝ:= log (⨆ i,v.abv (x i))
public def logsAff (x:ι→ K):ℝ:= v.logs (fun o ↦ Option.elim o 1 x)
lemma logs_comap (w:Emb L) (f:K →+* L) (x:ι→ K) :
    (w.comap f).logs x = w.logs (fun i ↦ f (x i)):= rfl
lemma logsAff_comap (w:Emb L) (f:K →+* L) (x:ι→ K) :
    (w.comap f).logsAff x = w.logsAff (fun i ↦ f (x i)):= by
  rw [logsAff,logs_comap]
  refine congrArg w.logs (funext ?_)
  rintro (_ | i)
  · exact map_one _
  · rfl
variable {x:ι→ K}
lemma abv_le_exp_logs (hx:(Set.range x).Finite) (i:ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)
lemma logs_le (hne:x ≠ 0) {a:ℝ} (h:∀ i,v.abv (x i) ≤ exp a) :
    v.logs x ≤ a:= by
  obtain ⟨i,hi⟩:= Function.ne_iff.mp hne
  have:Nonempty ι:= ⟨i⟩
  have hbd:BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_,Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)
@[simp] lemma logs_zero:v.logs (0:ι→ K) = 0:= by
  cases isEmpty_or_nonempty ι <;> simp [logs]
lemma abv_le_exp_logsAff (hx:(Set.range x).Finite) (i:ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)
lemma logsAff_nonneg (hx:(Set.range x).Finite):0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none
lemma logsAff_le {a:ℝ} (ha:0 ≤ a) (h:∀ i,v.abv (x i) ≤ exp a) :
    v.logsAff x ≤ a:= by
  refine v.logs_le (Function.ne_iff.mpr ⟨none,one_ne_zero⟩) ?_
  rintro (_ | i)
  · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
  · exact h i
@[simp] lemma logsAff_zero:v.logsAff (0:ι→ K) = 0 :=
  le_antisymm (v.logsAff_le le_rfl (by simp)) (v.logsAff_nonneg Set.finite_range_const)
lemma logs_const [Nonempty ι] (a:K) :
    v.logs (fun _:ι ↦ a) = log (v.abv a):= by simp [logs]
end OAT.Arith.Emb
end
end
end

-- Arith.Place.Budget
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAT.Arith
variable {K:Type*} [Field K] [NumberField K] {ι:Type*}
namespace Place
variable (v:Place K)
public def abvMax (x:ι→ K):ℝ:= ⨆ i,v.abv (x i)
lemma abvMax_nonneg (x:ι→ K):0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)
@[simp] lemma abvMax_zero:v.abvMax (0:ι→ K) = 0:= by
  simp only [abvMax,Pi.zero_apply,map_zero,Real.iSup_const_zero]
variable {x:ι→ K}
lemma le_abvMax (hx:(Set.range x).Finite) (i:ι):v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
lemma abvMax_le {r:ℝ} (hr:0 ≤ r) (h:∀ i,v.abv (x i) ≤ r):v.abvMax x ≤ r :=
  Real.iSup_le h hr
lemma abvMax_pos (hx:(Set.range x).Finite) (hx0:x ≠ 0):0 < v.abvMax x:= by
  obtain ⟨i,hi⟩:= Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)
lemma exists_eq_abvMax [Nonempty ι] (hx:(Set.range x).Finite) :
    ∃ i,v.abv (x i) = v.abvMax x:= by
  obtain ⟨_,⟨i,rfl⟩,h⟩:= Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i,(v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
lemma eventually_abvMax_le_one (hx:(Set.range x).Finite) :
    ∀ᶠ v:Place K in cofinite,v.abvMax x ≤ 1:= by
  have h:∀ᶠ v:Place K in cofinite,∀ z ∈ Set.range x,v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))
lemma eventually_abvMax (hx:(Set.range x).Finite) (hx0:x ≠ 0) :
    ∀ᶠ v:Place K in cofinite,v.abvMax x = 1:= by
  obtain ⟨i,hi⟩:= Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx,eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))
lemma hasFiniteMulSupport_abvMax (hx:(Set.range x).Finite) (hx0:x ≠ 0) :
    HasFiniteMulSupport fun v:Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)
lemma hasFiniteSupport_log_abvMax (hx:(Set.range x).Finite) :
    HasFiniteSupport fun v:Place K => Real.log (v.abvMax x):= by
  apply (eventually_cofinite (p:= fun v:Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0:x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv,Real.log_one]
lemma abvMax_fin_pow [Nonempty ι] (w:FinPlace K) (hx:(Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i,w.mathlib (x i):= by
  obtain ⟨i,hi⟩:= (fin w).exists_eq_abvMax hx
  have h j:w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg:= by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi,abv_fin,w.abv_pow_deg]
  exact le_ciSup (f:= fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg,by rintro _ ⟨j,rfl⟩; exact h j⟩ i
lemma hasFiniteMulSupport_abvMax_pow (hx:(Set.range x).Finite) (hx0:x ≠ 0) :
    HasFiniteMulSupport fun v:Place K => v.abvMax x ^ v.deg:= by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he:v.abvMax x = 1)
  exact hv (by simp [he])
lemma mulHeight_eq (hx:(Set.range x).Finite) (hx0:x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v:Place K,v.abvMax x ^ v.deg:= by
  have:Nonempty ι:= (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0),NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin,abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f:= fun w => ⨆ i,w (x i))).symm
lemma logHeight_eq_finsum (hx:(Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v:Place K,v.deg * Real.log (v.abvMax x):= by
  by_cases hx0:x = 0
  · simp [hx0]
  rw [Height.logHeight,mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]
lemma logHeight_eq (x:ι→ K) (hx:(Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v:Place K,v.weight * Real.log (⨆ i,v.abv (x i)):= by
  rw [logHeight_eq_finsum hx,div_eq_mul_inv,finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight,abvMax]
  ring
end Place
lemma dvd_finprod {M:Type*} [CommMonoid M] {f:ι→ M}
    (hf:HasFiniteMulSupport f) (i:ι):f i ∣ ∏ᶠ j,f j:= by
  by_cases hi:f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)
namespace FinPlace
variable (w:FinPlace K)
lemma exists_nat_pow {x:K} (hx:1 ≤ w.abv x):∃ n:ℕ,w.abv x = w.step ^ n:= by
  have hx0:x ≠ 0:= w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn:= (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_,by rw [← zpow_natCast,Int.toNat_of_nonneg hn]⟩
lemma exists_nat_denom {r:ℝ} (hr:1 ≤ r) (hx:∃ x,w.abv x = r) :
    ∃ d:ℕ,(d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1:= by
  obtain ⟨x,rfl⟩:= hx
  obtain ⟨n,hn⟩:= w.exists_nat_pow hr
  have hd:w.abv x ^ w.deg = ((w.resPrime.val:ℝ) ^ w.f) ^ n:= by
    rw [hn,←pow_mul,Nat.mul_comm,pow_mul,step_pow_deg,absNorm_eq,Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n,by rw [hd,Nat.cast_pow,Nat.cast_pow],?_⟩
  rw [Nat.cast_pow,Nat.cast_pow,map_pow,map_pow,abv_resPrime,
    inv_pow,inv_pow,← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _),mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'
lemma exists_nat_denom_all {R:FinPlace K→ ℝ}
    (hf:HasFiniteMulSupport R) (hR:∀ w,1 ≤ R w)
    (hx:∀ w:FinPlace K,∃ x,w.abv x = R w) :
    ∃ D:ℕ,0 < D ∧ (D:ℝ) = ∏ᶠ w,R w ^ w.deg ∧
      ∀ w:FinPlace K,w.abv D * R w ≤ 1:= by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF:HasFiniteMulSupport d:= by
    refine hf.subset ?_
    intro w hw (he:R w = 1)
    exact hw (by simpa [he] using hd w)
  have e:((∏ᶠ w,d w):ℕ) = (∏ᶠ w,R w ^ w.deg:ℝ):= by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_,?_,e,fun w => ?_⟩
  · have h:1 ≤ ∏ᶠ w,R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n,hn⟩:= dvd_finprod hdF w
    rw [hn,Nat.cast_mul,map_mul,mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)
end FinPlace
namespace Place
lemma exists_nat_denom {R:Place K→ ℝ}
    (hf:HasFiniteMulSupport R) (hR:∀ v,1 ≤ R v)
    (hx:∀ w:FinPlace K,∃ x,w.abv x = R (fin w)) :
    ∃ D:ℕ,0 < D ∧
      (∀ z:InfinitePlace K,D * R (inf z) ≤ ∏ᶠ v,R v ^ v.deg) ∧
      ∀ w:FinPlace K,w.abv D * R (fin w) ≤ 1:= by
  obtain ⟨D,hD,e,h⟩:= FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D,hD,fun z => ?_,h⟩
  have hfp:HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he:R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w,R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp,← e,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))
variable (v:Place K) {x:ι→ K}
lemma log_abvMax_le_logHeight (hx:(Set.range x).Finite)
    (h:∀ w:Place K,1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x:= by
  rw [logHeight_eq_finsum hx]
  have h' (w:Place K):= Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg:ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
lemma abvMax_le_exp_logHeight (hx:(Set.range x).Finite)
    (h:∀ w:Place K,1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)
lemma exp_logHeight_eq (hx:(Set.range x).Finite) (hx0:x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v:Place K,v.abvMax x ^ v.deg:= by
  rw [Height.logHeight,mulHeight_eq hx hx0,Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _
lemma exists_denominator' [Nonempty ι] (hx:(Set.range x).Finite)
    (h:∀ v:Place K,1 ≤ v.abvMax x) :
    ∃ D:ℕ,0 < D ∧
      (∀ z:InfinitePlace K,D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i,IsIntegral ℤ ((D:K) * x i):= by
  have hx0:x ≠ 0:= by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α:= ℝ))
    simpa using h (inf (Classical.ofNonempty:InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩:= exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩:= (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D,hD,h₁,fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)
omit [Field K] [NumberField K] in
lemma finite_range_elim (hx:(Set.range x).Finite) (a:K) :
    (Set.range fun o => Option.elim o a x).Finite:= by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
lemma one_le_abvMax_elim (hx:(Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x:= by
  simpa using v.le_abvMax (finite_range_elim hx 1) none
lemma abv_le_exp_logHeight (hx:(Set.range x).Finite) (i:ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))
lemma exists_denominator (x:ι→ K) (hx:(Set.range x).Finite) :
    ∃ D:ℕ,0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i,IsIntegral ℤ ((D:K) * x i):= by
  obtain ⟨D,hD,h₁,h₂⟩:= exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D,hD,?_,fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)
end Place
variable {x:ι→ K}
namespace Emb
variable {E:Type*} [Field E]
lemma light_log_abvMax (i:K →+* E) (hx:(Set.range x).Finite) :
    light fun σ => Real.log (⨆ j,σ.abv (i (x j))):= by
  simpa only [Place.abvMax,place_abv,abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i:K →+* E) (hx:(Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j,σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K:= by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax,place_abv,abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
end Emb
lemma Place.normalized_logHeight_comp {L:Type*} [Field L] [NumberField L]
    (i:K →+* L) (hx:(Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K:= by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x:= i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm
end OAT.Arith
end
end
end

-- Arith.AlgHeight.Basic
section
section
noncomputable section
namespace OAT.Arith
open Real
variable {ι K L:Type*} [Field K] [Field L]
section
variable [CharZero K] {x:ι→ K}
lemma projectiveHeight_joint [NumberField (jointField x)] (hx:(Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x):= by
  have h:NumberField (IntermediateField.adjoin ℚ (Set.range x)):= ‹NumberField (jointField x)›
  simp only [projectiveHeight,dif_pos (And.intro hx h)]
  rfl
lemma projectiveHeight_junk (hx:¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0:= by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight,dif_neg hx]
variable [CharZero L] {F:Type*} [FunLike F K L] [RingHomClass F K L]
lemma projectiveHeight_map (f:F) (x:ι→ K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x:= by
  by_cases hx:(Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx,projectiveHeight_junk]
    have hf:Function.Injective f:= (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map,finiteRange_map_iff hf]
  let y i:= f (x i)
  have hy:0 < jointDegree y:= (jointDegree_map f x).symm ▸ hx.2
  have:= jointDegree_pos_iff.mp hx.2
  have:= jointDegree_pos_iff.mp hy
  let g:= (RingHomClass.toRingHom f).toRatAlgHom
  have h:(jointField x).map g ≤ jointField y:= (jointField_map g x).symm.le
  let i:= (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1,projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)
lemma affineHeight_map (f:F) (x:ι→ K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x:= by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl
lemma height_map (f:F) (a:K):height (f a) = height a :=
  affineHeight_map f (fun _:Unit ↦ a)
end
section
variable [NumberField K] {x:ι→ K}
lemma projectiveHeight_eq (hx:(Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K:= by
  have:= numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm
lemma affineHeight_eq (hx:(Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)
lemma height_eq (a:K):height a = Height.logHeight₁ a / Module.finrank ℚ K:= by
  let e:Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0),![some (),none],by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height,affineHeight_eq Set.finite_range_const,Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x:Option Unit→ K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))
end
variable [CharZero K]
namespace Emb
variable [Algebra.IsAlgebraic ℚ K] {x:ι→ K}
lemma light_logs (hx:(Set.range x).Finite):light (fun v ↦ v.logs x):= by
  have:= numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma light_logsAff (hx:(Set.range x).Finite):light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)
lemma mean_logs (hx:(Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x:= by
  have:= numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma mean_logsAff (hx:(Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)
lemma projectiveHeight_le (hx:(Set.range x).Finite) (hne:x ≠ 0)
    {f:Emb K→ ℝ} (hf:light f)
    (h:∀ (v:Emb K) i,v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f:= by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)
lemma affineHeight_le (hx:(Set.range x).Finite)
    {f:Emb K→ ℝ} (hf:light f) (hn:∀ v,0 ≤ f v)
    (h:∀ (v:Emb K) i,v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f:= by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)
lemma height_le {a:K}
    {f:Emb K→ ℝ} (hf:light f) (hn:∀ v,0 ≤ f v)
    (h:∀ v:Emb K,v.abv a ≤ exp (f v)) :
    height a ≤ mean K f :=
  affineHeight_le Set.finite_range_const hf hn (fun v _ ↦ h v)
private lemma nonneg (hx:(Set.range x).Finite):0 ≤ projectiveHeight x:= by
  rw [← mean_logs hx]
  by_cases h:x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i,hi⟩:= Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)
end Emb
lemma projectiveHeight_nonneg (x:ι→ K):0 ≤ projectiveHeight x:= by
  by_cases hx:(Set.range x).Finite ∧ 0 < jointDegree x
  · have:= jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge
lemma affineHeight_nonneg (x:ι→ K):0 ≤ affineHeight x:= projectiveHeight_nonneg _
lemma height_nonneg (x:K):0 ≤ height x:= affineHeight_nonneg _
lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x:ι→ K}
    {f:Emb K→ ℝ} (hf:Emb.light f) (hn:∀ v,0 ≤ f v)
    (h:∀ (v:Emb K) i,v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f:= by
  by_cases hx:(Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight,projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))
variable [Algebra.IsAlgebraic ℚ K] {x:ι→ K}
private lemma rel_affineHeight (hx:(Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)):= by
  have ha:affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha,affineHeight_eq (finiteRange_jointRep hx),jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')
lemma Emb.abv_le_affineHeight (v:Emb K) (hx:(Set.range x).Finite) (i:ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x):= by
  have:= numberField_jointField hx
  rw [rel_affineHeight hx]
  have h:= (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h
lemma Emb.abv_le (v:Emb K) (a:K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a):= by
  rw [← jointDegree_const (ι:= Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()
lemma norm_map_le (f:K →+* ℂ) (a:K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none,f⟩ a
lemma exists_nat_denom (hx:(Set.range x).Finite) :
    ∃ d:ℕ,0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i,IsIntegral ℤ ((d:K) * x i):= by
  have:= numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d,hd,hd',hd''⟩:= Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d,hd,hd',fun i ↦ ?_⟩
  have h:= (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul,map_natCast] at h
  exact h
lemma exists_nat_denom_single (a:K) :
    ∃ d:ℕ,0 < d ∧ d ≤ exp ((minpoly ℚ a).natDegree * height a) ∧
      IsIntegral ℤ ((d:K) * a):= by
  obtain ⟨d,hd,hd',hd''⟩:= exists_nat_denom (Set.finite_range (fun _:Unit ↦ a))
  rw [jointDegree_const] at hd'
  exact ⟨d,hd,hd',hd'' ()⟩
end OAT.Arith
end
end
end

-- Arith.AlgHeight.Operations
section
section
noncomputable section
namespace OAT.Arith
open Real Emb
variable {K ι κ:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp] lemma projectiveHeight_zero:projectiveHeight (0:ι→ K) = 0:= by
  rw [← mean_logs (x:= (0:ι→ K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)
@[simp] lemma affineHeight_zero:affineHeight (0:ι→ K) = 0:= by
  rw [← mean_logsAff (x:= (0:ι→ K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)
@[simp] lemma height_zero:height (0:K) = 0:= affineHeight_zero
section Reindex
variable {x:ι→ K} {y:κ→ K}
lemma projectiveHeight_mono (hy:(Set.range y).Finite) (h:Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y:= by
  by_cases h0:x = 0
  · rw [h0,projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j,e⟩:= h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j
lemma projectiveHeight_congr (h:Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y:= by
  by_cases hx:(Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma affineHeight_mono (hy:(Set.range y).Finite) (h:Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y:= by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim,Option.range_elim]
  exact Set.insert_subset_insert h
lemma affineHeight_congr (h:Set.range x = Set.range y) :
    affineHeight x = affineHeight y:= by
  apply projectiveHeight_congr
  rw [Option.range_elim,Option.range_elim,h]
lemma affineHeight_comp_le (hx:(Set.range x).Finite) (f:κ→ ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)
lemma affineHeight_comp_surjective (x:ι→ K) {f:κ→ ι} (hf:Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x:= by
  apply affineHeight_congr
  rw [← Function.comp_def,Set.range_comp,hf.range_eq,Set.image_univ]
lemma affineHeight_const [Nonempty ι] (a:K) :
    affineHeight (fun _:ι ↦ a) = height a:= by
  unfold height
  exact affineHeight_congr (by simp)
lemma affineHeight_const_le (a:K):affineHeight (fun _:ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma height_le_affineHeight (hx:(Set.range x).Finite) (i:ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)
lemma projectiveHeight_le_affineHeight (x:ι→ K) :
    projectiveHeight x ≤ affineHeight x:= by
  by_cases hx:(Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _
lemma affineHeight_of_one (h:1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x:= by
  apply projectiveHeight_congr
  rw [Option.range_elim,Set.insert_eq_of_mem h]
lemma projectiveHeight_const (a:K):projectiveHeight (fun _:ι ↦ a) = 0:= by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _:ι ↦ a) = 0 from Subsingleton.elim _ _,projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a
@[simp] lemma height_one:height (1:K) = 0 :=
  (affineHeight_of_one ⟨(),rfl⟩).trans (projectiveHeight_const 1)
@[simp] lemma affineHeight_one:affineHeight (1:ι→ K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)
end Reindex
section Scaling
variable {x:ι→ K}
lemma projectiveHeight_mul_le (hx:(Set.range x).Finite) (a:K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x:= by
  by_cases h:(fun i ↦ a * x i) = 0
  · rw [h,projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb:= projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add,product_formula,zero_add,mean_logs hx] at hb
lemma projectiveHeight_mul (hx:(Set.range x).Finite) {a:K} (ha:a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x:= by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹
lemma affineHeight_ratios (hx:(Set.range x).Finite) {i:ι} (h:x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x:= by
  rw [affineHeight_of_one ⟨i,div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)
end Scaling
section Powers
@[simp] lemma height_inv (a:K):height a⁻¹ = height a:= by
  let x:Unit→ K:= fun _ ↦ a
  let b:= jointRep x ()
  have:= numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl,← map_inv₀,
    height_map,height_map,height_eq,height_eq,Height.logHeight₁_inv]
lemma height_pow (a:K) (n:ℕ):height (a ^ n) = n * height a:= by
  let x:Unit→ K:= fun _ ↦ a
  let b:= jointRep x ()
  have:= numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl,← map_pow,
    height_map,height_map,height_eq,height_eq,Height.logHeight₁_pow,mul_div_assoc]
lemma height_eq_zero_of_pow_eq_one {a:K} {n:ℕ} (hn:n ≠ 0) (ha:a ^ n = 1) :
    height a = 0:= by
  have h:= height_pow a n
  rw [ha,height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)
end Powers
namespace Emb
public structure Budget (f:Emb K→ ℝ) (a:ℝ):Prop where
  light:Emb.light f
  nonneg (v):0 ≤ f v
  cost:mean K f ≤ a
namespace Budget
variable {f g:Emb K→ ℝ} {a b:ℝ}
lemma mono (hf:Budget f a) (h:a ≤ b):Budget f b :=
  ⟨hf.light,hf.nonneg,hf.cost.trans h⟩
lemma add (hf:Budget f a) (hg:Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light,fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩
lemma mul (hf:Budget f a) (hb:0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b,fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩
lemma sum {s:Finset ι} {f:ι→ Emb K→ ℝ} {a:ι→ ℝ} (hf:∀ i ∈ s,Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s,f i v) (∑ i ∈ s,a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light),fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩
lemma aff (hf:Budget f a) {x:ι→ K}
    (h:∀ (v:Emb K) i,v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost
end Budget
lemma budget_arch {a:ℝ} (ha:0 ≤ a):Budget (fun v:Emb K ↦ v.arch a) a :=
  ⟨light_arch _,fun v ↦ v.arch_nonneg ha,(mean_arch _).le⟩
lemma budget_logsAff {x:ι→ K} (hx:(Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx,fun v ↦ v.logsAff_nonneg hx,(mean_logsAff hx).le⟩
end Emb
section Arithmetic
variable {x y:ι→ K}
lemma affineHeight_sumElim_le {y:κ→ K} (hx:(Set.range x).Finite) (hy:(Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y:= by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))
lemma affineHeight_mul_le (hx:(Set.range x).Finite) (hy:(Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)
lemma affineHeight_add_le (hx:(Set.range x).Finite) (hy:(Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num:(1:ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))
lemma affineHeight_neg (hx:(Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x:= by
  have h {z:ι→ K} (hz:(Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z:= by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
lemma affineHeight_sub_le (hx:(Set.range x).Finite) (hy:(Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y):= by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)
lemma height_mul_le (a b:K):height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const
lemma height_div_le (a b:K):height (a / b) ≤ height a + height b:= by
  rw [div_eq_mul_inv,← height_inv b]
  exact height_mul_le a _
lemma height_add_le (a b:K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const
@[simp] lemma height_neg (a:K):height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma height_sub_le (a b:K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const
lemma affineHeight_pow_le (hx:(Set.range x).Finite) (n:ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _
lemma affineHeight_prod_le {s:Finset κ} {x:κ→ ι→ K}
    (hx:∀ j ∈ s,(Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s,x j i) ≤ ∑ j ∈ s,affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i
lemma affineHeight_sum_le {s:Finset κ} {x:κ→ ι→ K}
    (hx:∀ j ∈ s,(Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s,x j i) ≤ log s.card + ∑ j ∈ s,affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f:= fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))
lemma height_prod_le (s:Finset ι) (x:ι→ K) :
    height (∏ i ∈ s,x i) ≤ ∑ i ∈ s,height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)
lemma height_sum_le (s:Finset ι) (x:ι→ K) :
    height (∑ i ∈ s,x i) ≤ log s.card + ∑ i ∈ s,height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)
lemma affineHeight_sum_le_joint {x:ι→ κ→ K}
    (hx:(Set.range (Function.uncurry x)).Finite) (s:Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s,x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i,j))
lemma height_sum_le_joint (hx:(Set.range x).Finite) (s:Finset ι) :
    height (∑ i ∈ s,x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)
lemma affineHeight_le_sum_of_cover {J:κ→ Type*} {y:∀ j,J j→ K}
    {s:Finset κ} (hy:∀ j ∈ s,(Set.range (y j)).Finite)
    (h:∀ i,∃ j ∈ s,x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s,affineHeight (y j):= by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j,hj,k,hk⟩:= h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f:= fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
lemma affineHeight_sigma_le [Fintype κ] {J:κ→ Type*} {x:(Σ j,J j)→ K}
    (hx:(Set.range x).Finite) :
    affineHeight x ≤ ∑ j,affineHeight (fun i ↦ x ⟨j,i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_,Finset.mem_univ _,i.2,rfl⟩)
lemma affineHeight_le_sum [Fintype ι] (x:ι→ K) :
    affineHeight x ≤ ∑ i,height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i,Finset.mem_univ _,(),rfl⟩)
end Arithmetic
section
variable (v:Emb K)
lemma Emb.le_abv {a:K} (ha:a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a:= by
  rw [exp_neg,inv_le_comm₀ (exp_pos _) (v.abv.pos ha),← map_inv₀,← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι:= Unit),← jointDegree_const (ι:= Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)
lemma Emb.abs_log_abv_le (a:K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a:= by
  by_cases h:a = 0
  · simp [h]
  · rw [abs_le,le_log_iff_exp_le (v.abv.pos h),log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h,v.abv_le a⟩
lemma Emb.le_abv_affineHeight {x:ι→ K} (hx:(Set.range x).Finite) {i:ι} (hi:x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)
lemma le_norm_map (f:K →+* ℂ) {a:K} (ha:a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none,f⟩ ha
lemma abs_log_norm_map_le (f:K →+* ℂ) (a:K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none,f⟩ a
end
lemma affineHeight_le_of_integral {x:ι→ K} {a:ℝ} (ha:0 ≤ a)
    (hint:∀ i,IsIntegral ℤ (x i))
    (h:∀ (σ:K →+* ℂ) (i),‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a:= by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p,σ⟩ i
  · rw [arch,if_pos rfl]
    exact h σ i
  · have ne:(Emb.mk (some p) σ).base ≠ none:= Option.some_ne_none _
    rw [arch,if_neg ne,exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne
lemma affineHeight_le_of_denom {x:ι→ K} (hx:(Set.range x).Finite) {a:ℝ} (ha:0 ≤ a)
    {d:K} (hd:d ≠ 0) (hdint:IsIntegral ℤ d)
    (hdarch:∀ σ:K →+* ℂ,‖σ d‖ ≤ exp a)
    (hint:∀ i,IsIntegral ℤ (d * x i))
    (h:∀ (σ:K →+* ℂ) i,‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a:= by
  rw [affineHeight,← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i
end OAT.Arith
end
end
end

-- Arith.AlgHeight.PowerSeries
section
section
noncomputable section
open Finset
namespace OAT.Arith
open Real
open scoped MvPolynomialNorm
variable {ι κ K:Type*}
lemma exists_sorted_orders [Fintype ι] {n:ℕ} (f:ι→ ℕ) (h:∑ i,f i ≤ n) :
    ∃ e:Fin (Fintype.card ι) ≃ ι,∀ i,f (e i) ≤ n / (i.val + 1):= by
  let a:= (Fintype.equivFin ι).symm
  let g:= OrderDual.toDual ∘ f ∘ a
  let e:= (Tuple.sort g).trans a
  have he:Antitone (f ∘ e):= Tuple.monotone_sort g
  refine ⟨e,fun i => (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ = ∑ _j ∈ Iic i,f (e i):= by simp [mul_comm]
    _ ≤ ∑ j ∈ Iic i,f (e j):= sum_le_sum fun _ hj => he (mem_Iic.mp hj)
    _ ≤ ∑ j,f (e j):= sum_le_sum_of_subset (subset_univ _)
    _ ≤ n:= (e.sum_comp f).trans_le h
namespace Emb
variable [Field K] (v:Emb K)
lemma abv_sum_intCast_mul_le {s:Finset ι} {c:ι→ ℤ} {x:ι→ K} {a b:ℝ}
    (hb:∑ i ∈ s,‖c i‖ ≤ exp b)
    (h:∀ i ∈ s,v.abv (x i) ≤ exp a) :
    v.abv (∑ i ∈ s,(c i:K) * x i) ≤ exp (v.arch b + a):= by
  by_cases hv:v.base = none
  · rw [arch,if_pos hv,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_nonneg _))
    rw [sum_mul]
    refine (v.abv.sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [map_mul,v.abv_intCast_of_base hv]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · have ha:v.arch b = v.arch (log s.card):= by simp [arch,hv]
    rw [ha]
    refine v.abv_sum_le fun i hi => ?_
    rw [map_mul]
    have hint:v.abv (c i:K) ≤ 1 :=
      (v.isNonarchimedean hv).apply_intCast_le_one
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hint).trans (h i hi)
variable {d n:ℕ} {b:ℕ→ ℝ} {B:ℝ}
lemma abv_gradedProd_le [Fintype ι] {x:ι→ K} (f:ι→ ℕ)
    (hd:Fintype.card ι ≤ d) (hf:∑ i,f i ≤ n)
    (hb:∀ k < d,0 ≤ b k)
    (hx:∀ k < d,∀ i,f i ≤ n / (k+1)→ v.abv (x i) ≤ exp (b k + B * f i)) :
    v.abv (∏ i,x i) ≤ exp ((∑ k ∈ range d,b k) + B * (∑ i,f i:ℕ)):= by
  obtain ⟨e,he⟩:= exists_sorted_orders f hf
  rw [← e.prod_comp x]
  calc
    _ ≤ exp (∑ k:Fin (Fintype.card ι),(b k.val + B * f (e k))) :=
      v.abv_prod_le fun k _ => hx _ (k.isLt.trans_le hd) _ (he k)
    _ ≤ _:= by
      rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,e.sum_comp,Fin.sum_univ_eq_sum_range]
      exact exp_le_exp.mpr (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hd)
        fun k hk _ => hb k (mem_range.mp hk)) le_rfl)
lemma abv_coeff_prod_le [Fintype ι] {x:ι→ PowerSeries K}
    (hd:Fintype.card ι ≤ d) (hb:∀ k < d,0 ≤ b k)
    (hx:∀ k < d,∀ i j,j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {m:ℕ} (hm:m ≤ n) :
    v.abv (PowerSeries.coeff m (∏ i,x i)) ≤
      exp (v.arch (d + n) + ((∑ k ∈ range d,b k) + B * m)):= by
  classical
  rw [PowerSeries.coeff_prod]
  apply v.abv_sum_le_of_card
  · rw [card_finsuppAntidiag_nat_eq_choose,card_univ]
    calc
      _ ≤ ((2^(d+n):ℕ):ℝ):= Nat.cast_le.mpr ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _:= by
        rw [Nat.cast_pow,← Nat.cast_add,← mul_one (↑(d+n):ℝ),exp_nat_mul]
        have:((2:ℕ):ℝ) ≤ exp 1:= by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
        exact pow_le_pow_left₀ (by positivity) this _
  · intro f hf
    have he:= (mem_finsuppAntidiag.mp hf).1
    have h:= v.abv_gradedProd_le f hd (he.trans_le hm) hb
      fun k hk i => hx k hk i (f i)
    rwa [he] at h
lemma abv_coeff_aeval_le {x:ι→ PowerSeries K}
    (hb:∀ k < d,0 ≤ b k)
    (hx:∀ k < d,∀ i j,j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {p:MvPolynomial ι ℤ} {h:ℝ}
    (hd:p.totalDegree ≤ d) (hp:‖p‖ ≤ exp h)
    {m:ℕ} (hm:m ≤ n) :
    v.abv (PowerSeries.coeff m (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + ((∑ k ∈ range d,b k) + B * m)):= by
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq,map_sum,
    add_assoc h,arch_add,add_assoc]
  have hk (z:ℤ) (q:PowerSeries K) :
      PowerSeries.coeff m (algebraMap ℤ (PowerSeries K) z * q) =
        (z:K) * PowerSeries.coeff m q:= by rw [eq_intCast,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
  simp only [hk]
  apply v.abv_sum_intCast_mul_le
  · rwa [← MvPolynomial.norm_eq_sum]
  · intro f hf
    let y (i:Σ j:f.support,Fin (f j)):= x i.fst
    have he:∏ j ∈ f.support,x j ^ f j = ∏ i,y i:= by
      simpa [Fintype.prod_sigma,y] using (prod_attach f.support (fun j => x j ^ f j)).symm
    rw [he]
    apply v.abv_coeff_prod_le _ hb (fun k hk i => hx k hk i.fst) hm
    simpa [Fintype.card_sigma] using ((sum_attach f.support f).trans_le
      ((MvPolynomial.le_totalDegree hf).trans hd))
lemma abv_coeff_aeval_le_linear {x:ι→ PowerSeries K} {A:ℝ}
    (hA:0 ≤ A)
    (hx:∀ i j,j ≤ n→ v.abv (PowerSeries.coeff j (x i)) ≤ exp (A + B * j))
    {p:MvPolynomial ι ℤ} {h:ℝ}
    (hd:p.totalDegree ≤ d) (hp:‖p‖ ≤ exp h) :
    v.abv (PowerSeries.coeff n (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + (d * A + B * n)):= by
  simpa using (v.abv_coeff_aeval_le (b:= fun _ => A) (B:= B) (fun _ _ => hA)
    (fun _ _ i j hj => hx i j (hj.trans (Nat.div_le_self ..))) hd hp le_rfl)
end Emb
open Emb
variable [Field K]
public def jetCoeffs (n:ℕ) (x:ι→ PowerSeries K):ι × Fin (n+1)→ K :=
  fun t => PowerSeries.coeff t.2 (x t.1)
lemma norm_map_coeff_aeval_le (σ:K →+* ℂ) {x:ι→ PowerSeries K} {A B:ℝ} {d n:ℕ}
    (hA:0 ≤ A)
    (hx:∀ i j,j ≤ n→ ‖σ (PowerSeries.coeff j (x i))‖ ≤ exp (A + B * j))
    {p:MvPolynomial ι ℤ} {h:ℝ}
    (hd:p.totalDegree ≤ d) (hp:‖p‖ ≤ exp h) :
    ‖σ (PowerSeries.coeff n (MvPolynomial.aeval x p))‖ ≤
      exp (h + d + n + (d * A + B * n)) :=
  abv_coeff_aeval_le_linear ⟨none,σ⟩ hA hx hd hp
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {d n:ℕ} {h:ℝ}
theorem affineHeight_jetCoeffs_aeval [Finite ι] (n:ℕ) (x:ι→ PowerSeries K)
    {p:κ→ MvPolynomial ι ℤ}
    (hd:∀ i,(p i).totalDegree ≤ d) (hh:0 ≤ h) (hp:∀ i,‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + ∑ k ∈ range d,affineHeight (jetCoeffs (n / (k+1)) x):= by
  let b (k:ℕ) (v:Emb K):= v.logsAff (jetCoeffs (n / (k+1)) x)
  let a (v:Emb K):= v.arch (h + d + n)
  have hb (k:ℕ) (v:Emb K):0 ≤ b k v:= v.logsAff_nonneg (Set.finite_range _)
  suffices affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      mean K (fun v => a v + ∑ k ∈ range d,b k v) by
    rwa [mean_add a,mean_sum _ b,mean_arch,sum_congr rfl
      (fun k _ => mean_logsAff (Set.finite_range _))] at this
  apply affineHeight_le'
  · exact (light_arch _).add (light_sum (fun k _ => light_logsAff (Set.finite_range _)))
  · intro v
    exact add_nonneg (v.arch_nonneg (by positivity)) (sum_nonneg fun k _ => hb k v)
  · rintro v ⟨i,m⟩
    rw [← add_zero (∑ k ∈ range d,b k v),← zero_mul (m.val:ℝ)]
    refine v.abv_coeff_aeval_le (fun k _ => hb k v) ?_ (hd i) (hp i) (Nat.lt_succ_iff.mp m.2)
    intro k _ i j hj
    rw [zero_mul,add_zero]
    exact v.abv_le_exp_logsAff (Set.finite_range (jetCoeffs (n / (k+1)) x))
      (i,⟨j,Nat.lt_succ_iff.mpr hj⟩)
theorem affineHeight_jetCoeffs_aeval_linear [Finite ι] (n:ℕ)
    {x:ι→ PowerSeries K} {A B:ℝ}
    (hB:0 ≤ B) (hx:∀ m ≤ n,affineHeight (jetCoeffs m x) ≤ A + B * m)
    {p:κ→ MvPolynomial ι ℤ}
    (hd:∀ i,(p i).totalDegree ≤ d) (hh:0 ≤ h) (hp:∀ i,‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + (d * A + B * n * (1 + log d)):= by
  apply (affineHeight_jetCoeffs_aeval n x hd hh hp).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ range d,(A + B * n * ((k+1:ℕ):ℝ)⁻¹):= by
      refine sum_le_sum fun k _ => (hx _ (Nat.div_le_self ..)).trans (add_le_add le_rfl ?_)
      rw [mul_assoc,← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le hB
    _ = d * A + B * n * harmonic d:= by
      simp [sum_add_distrib,← mul_sum,harmonic]
    _ ≤ _:= add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))
end OAT.Arith
end
end
end

-- Arith.AlgHeight.Orbit
section
section
noncomputable section
namespace OAT.Arith
open IntermediateField
variable {K ι:Type*} [Field K] [CharZero K] {x:ι→ K}
public def conjugateTuples (x:ι→ K):Set (ι→ K) :=
  Set.range (fun g:Gal(K/ℚ) ↦ fun i ↦ g (x i))
public def conjugateRanges (x:ι→ K):Set (Set K) :=
  Set.range (fun g:Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))
lemma conjugateRanges_eq (x:ι→ K) :
    conjugateRanges x = Set.range '' conjugateTuples x :=
  Set.range_comp Set.range (fun g:Gal(K/ℚ) ↦ fun i ↦ g (x i))
public def allConjugates (x:ι→ K) (p:Gal(K/ℚ) × ι):K :=
  p.1 (x p.2)
lemma range_allConjugates (x:ι→ K) :
    Set.range (allConjugates x) = ⋃₀ conjugateRanges x:= by
  ext
  constructor
  · rintro ⟨⟨g,i⟩,rfl⟩
    exact ⟨_,⟨g,rfl⟩,i,rfl⟩
  · rintro ⟨_,⟨g,rfl⟩,i,rfl⟩
    exact ⟨(g,i),rfl⟩
lemma mem_fixingSubgroup_jointField (x:ι→ K) (g:Gal(K/ℚ)) :
    g ∈ (jointField x).fixingSubgroup ↔ ∀ i,g (x i) = x i:= by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h i ↦ h _ (mem_jointField x i),fun h y hy ↦ ?_⟩
  have he:g.toAlgHom.comp (jointField x).val = (jointField x).val:= by
    apply adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact h i
  exact DFunLike.congr_fun he ⟨y,hy⟩
lemma fixingSubgroup_jointField (x:ι→ K) :
    (jointField x).fixingSubgroup = MulAction.stabilizer Gal(K/ℚ) x:= by
  ext
  rw [mem_fixingSubgroup_jointField,MulAction.mem_stabilizer_iff,funext_iff]
  rfl
open scoped Pointwise in
lemma ncard_conjugateRanges_le (H:Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h:∀ g ∈ H,∀ i,g (x i) ∈ Set.range x) :
    (conjugateRanges x).ncard ≤ H.index:= by
  have horb:conjugateRanges x = MulAction.orbit Gal(K/ℚ) (Set.range x):= by
    apply congrArg Set.range
    exact funext fun g ↦ Set.range_comp g x
  rw [horb,← MulAction.index_stabilizer]
  apply Subgroup.index_antitone
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  show (g:Gal(K/ℚ)) '' Set.range x = _
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact h g hg i
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,h _ (H.inv_mem hg) i,g.apply_symm_apply _⟩
variable [Normal ℚ K]
lemma ncard_conjugateTuples (x:ι→ K) :
    (conjugateTuples x).ncard = jointDegree x:= by
  have:IsGalois ℚ K:= ⟨⟩
  rw [jointDegree_eq,finrank_eq_fixingSubgroup_index,fixingSubgroup_jointField,
    MulAction.index_stabilizer]
  rfl
lemma finite_conjugateTuples (hx:(Set.range x).Finite):(conjugateTuples x).Finite :=
  Set.finite_of_ncard_pos (by rw [ncard_conjugateTuples]; exact jointDegree_pos hx)
lemma jointDegree_le_index (H:Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h:∀ g ∈ H,∀ i,g (x i) = x i) :
    jointDegree x ≤ H.index:= by
  have:IsGalois ℚ K:= ⟨⟩
  rw [jointDegree_eq,finrank_eq_fixingSubgroup_index]
  exact Subgroup.index_antitone (fun _ hg ↦ (mem_fixingSubgroup_jointField ..).mpr (h _ hg))
lemma finite_conjugateRanges (hx:(Set.range x).Finite):(conjugateRanges x).Finite:= by
  rw [conjugateRanges_eq]
  exact (finite_conjugateTuples hx).image _
lemma ncard_conjugateRanges_le_jointDegree (hx:(Set.range x).Finite) :
    (conjugateRanges x).ncard ≤ jointDegree x:= by
  rw [conjugateRanges_eq,← ncard_conjugateTuples]
  exact Set.ncard_image_le (finite_conjugateTuples hx)
lemma finiteRange_allConjugates (hx:(Set.range x).Finite) :
    (Set.range (allConjugates x)).Finite:= by
  rw [range_allConjugates]
  refine (finite_conjugateRanges hx).sUnion ?_
  rintro _ ⟨g,rfl⟩
  exact finiteRange_map hx g
lemma affineHeight_allConjugates (hx:(Set.range x).Finite) :
    affineHeight (allConjugates x) ≤ (conjugateRanges x).ncard * affineHeight x:= by
  classical
  let:= (finite_conjugateRanges hx).fintype
  choose g hg using (fun s:conjugateRanges x ↦
    show ∃ g:Gal(K/ℚ),Set.range (fun i ↦ g (x i)) = s.val from s.property)
  calc
    _ ≤ ∑ s,affineHeight (fun i ↦ g s (x i)):= by
      refine affineHeight_le_sum_of_cover (fun s _ ↦ finiteRange_map hx (g s)) ?_
      rintro ⟨f,i⟩
      refine ⟨⟨_,f,rfl⟩,Finset.mem_univ _,?_⟩
      rw [hg]
      exact ⟨i,rfl⟩
    _ = _:= by simp [affineHeight_map]
namespace Emb
lemma exists_comap_eq (v w:Emb K) (h:v.base = w.base) :
    ∃ g:Gal(K/ℚ),v.comap (g:K →+* K) = w:= by
  rcases v with ⟨p,κ⟩
  rcases w with ⟨q,σ⟩
  change p = q at h
  subst q
  let:= κ.toAlgebra
  exact ⟨σ.toRatAlgHom.restrictNormal' K,congrArg (mk p)
    (RingHom.ext (σ.toRatAlgHom.restrictNormal_commutes K))⟩
lemma logsAff_le_conjugateRanges (v:Emb K) (hx:(Set.range x).Finite) :
    v.logsAff x ≤ (conjugateRanges x).ncard * affineHeight x:= by
  have hf:= finiteRange_allConjugates hx
  have h (w:Emb K) (hw:w.base = v.base):v.logsAff x ≤ w.logsAff (allConjugates x):= by
    obtain ⟨g,rfl⟩:= exists_comap_eq w v hw
    exact logsAff_le _ (w.logsAff_nonneg hf) fun i ↦ w.abv_le_exp_logsAff hf (g,i)
  refine le_trans ?_ (affineHeight_allConjugates hx)
  rw [← mean_logsAff hf]
  refine le_trans ?_ (contribution_le_mean v.base (light_logsAff hf)
    (fun w ↦ w.logsAff_nonneg hf))
  obtain ⟨b,hb⟩:= (light_logsAff hf).bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (fun σ ↦ ⟨h ⟨_,σ⟩ rfl,
    (le_abs_self _).trans (hb ⟨_,σ⟩)⟩)).1
lemma abv_le_conjugateRanges (v:Emb K) (hx:(Set.range x).Finite) (i:ι) :
    v.abv (x i) ≤ Real.exp ((conjugateRanges x).ncard * affineHeight x) :=
  (v.abv_le_exp_logsAff hx i).trans (Real.exp_le_exp.mpr (v.logsAff_le_conjugateRanges hx))
end Emb
lemma Emb.abv_le_index (v:Emb K) (hx:(Set.range x).Finite)
    (H:Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h:∀ g ∈ H,∀ i,g (x i) ∈ Set.range x) (i:ι) :
    v.abv (x i) ≤ Real.exp (H.index * affineHeight x) :=
  (v.abv_le_conjugateRanges hx i).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_conjugateRanges_le H h))
      (affineHeight_nonneg _)))
section Complex
lemma Emb.abv_le_numberField (v:Emb qbar) {x:ι→ qbar} (hx:(Set.range x).Finite)
    (k:IntermediateField ℚ ℂ) [NumberField k]
    (h:∀ g ∈ GK k,∀ i,g (x i) ∈ Set.range x) (i:ι) :
    v.abv (x i) ≤ Real.exp (Module.finrank ℚ k * affineHeight x):= by
  rw [← index_GK]
  exact v.abv_le_index hx (GK k) h i
lemma norm_galois_le_numberField {x:ι→ qbar} (hx:(Set.range x).Finite)
    (k:IntermediateField ℚ ℂ) [NumberField k]
    (h:∀ g ∈ GK k,∀ i,g (x i) ∈ Set.range x) (σ:GQ) (i:ι) :
    ‖(σ (x i):ℂ)‖ ≤ Real.exp (Module.finrank ℚ k * affineHeight x) :=
  Emb.abv_le_numberField ⟨none,qbar.val.toRingHom.comp σ⟩ hx k h i
end Complex
end OAT.Arith
end
end
end

-- Shared.MvPolynomial.CoeffsSubring
section
section
noncomputable section
namespace MvPolynomial
variable {R S:Type*} [CommRing R] [CommRing S]
public def coeffsSubring (σ:Type*) (s:Subring R):Subring (MvPolynomial σ R) where
  carrier:= {p | ∀ d,coeff d p ∈ s}
  zero_mem' d:= by simp
  add_mem' hp hq d:= by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d:= by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d:= by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d:= by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ:Type*} {s:Subring R} {t:Subring S} {p:MvPolynomial σ R}
lemma mem_coeffsSubring:p ∈ coeffsSubring σ s ↔ ∀ d,coeff d p ∈ s:= Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d:σ →₀ ℕ} {a:R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s:= by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a:R}:C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d:= 0)
@[simp]
lemma X_mem_coeffsSubring (i:σ):X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs:Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M:= s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ:R →+* S):(map (σ:= σ) φ).range = coeffsSubring σ φ.range:= by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s:Subring R) :
    (map (σ:= σ) s.subtype).range = coeffsSubring σ s:= by
  rw [range_map_eq_coeffsSubring,Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥:Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ:R →+* S} (hp:p ∈ coeffsSubring σ s)
    (hφ:∀ a ∈ s,φ a ∈ t):map φ p ∈ coeffsSubring σ t:= by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ:R →+* S} {x:σ→ S}
    (hp:p ∈ coeffsSubring σ s) (hφ:∀ a ∈ s,φ a ∈ t) (hx:∀ i,x i ∈ t) :
    eval₂Hom φ x p ∈ t:= by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x:σ→ MvPolynomial τ R}
    (hp:p ∈ coeffsSubring σ s) (hx:∀ i,x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ:= C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end
end
end

-- Shared.QbarEmbedding
section
section
noncomputable section
namespace OAT
variable (K:Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
public def qbarEmbeddingEquiv:(K →+* ℂ) ≃ (K →+* qbar) where
  toFun f:= f.codRestrict qbar fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom f.toRatAlgHom)
  invFun f:= (algebraMap qbar ℂ).comp f
  left_inv _:= rfl
  right_inv _:= rfl
@[simp] lemma coe_qbarEmbeddingEquiv (f:K →+* ℂ) (x) :
    (qbarEmbeddingEquiv K f x:ℂ) = f x:= rfl
@[simp] lemma qbarEmbeddingEquiv_symm_apply (f:K →+* qbar) (x) :
    (qbarEmbeddingEquiv K).symm f x = (f x:ℂ):= rfl
public def galOfEmbedding:(qbar →+* ℂ) ≃ GQ where
  toFun f:= .ofBijective (qbarEmbeddingEquiv qbar f).toRatAlgHom (AlgHom.normal_bijective ..)
  invFun g:= (algebraMap qbar ℂ).comp g.toAlgHom.toRingHom
  left_inv _:= rfl
  right_inv _:= AlgEquiv.ext fun _ => rfl
@[simp] lemma coe_galOfEmbedding (f:qbar →+* ℂ) (x) :
    (galOfEmbedding f x:ℂ) = f x:= rfl
@[simp] lemma galOfEmbedding_symm_apply (g:GQ) (x) :
    galOfEmbedding.symm g x = (g x:ℂ):= rfl
@[simp] lemma galOfEmbedding_algebraMap:galOfEmbedding (algebraMap qbar ℂ) = 1 :=
  AlgEquiv.ext fun _ => rfl
@[simp] lemma galOfEmbedding_symm_one:galOfEmbedding.symm 1 = algebraMap qbar ℂ :=
  rfl
omit [Algebra.IsAlgebraic ℚ K] in
lemma exists_embedding_comp (x:K →+* qbar) (y:K →+* ℂ) :
    ∃ σ:qbar →+* ℂ,σ.comp x = y:= by
  let:= x.toAlgebra
  let:= y.toAlgebra
  have:Algebra.IsAlgebraic K qbar:= Algebra.IsAlgebraic.tower_top (K:= ℚ) _
  let f:qbar →ₐ[K] ℂ:= IsAlgClosed.lift
  exact ⟨f.toRingHom,RingHom.ext (fun a => f.commutes a)⟩
end OAT
end
end
end

-- Eff.Coefficients
section
section
namespace OAT.Effective
theorem realCharZero:CharZero ℝ:= inferInstance
theorem realAlgebraicFieldSubsemiring:SubsemiringClass (IntermediateField ℚ ℝ) ℝ :=
  inferInstance
theorem algebraicFieldSubsemiring:SubsemiringClass (IntermediateField ℚ ℂ) ℂ:= inferInstance
end OAT.Effective
end
end

-- Eff.ExternalDefs
section
section
noncomputable section
namespace OAT.Effective
open scoped Classical
public abbrev RatCode:= ℤ × ℕ
public def decodeRat (z:RatCode):ℚ:= z.1 / (z.2:ℚ)
public abbrev AlgCode:= List RatCode × RatCode × RatCode
public abbrev ComplexCode:= AlgCode × AlgCode
open Polynomial in
public def decodeCoeff (l:List RatCode):Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0
public def AlgCode.describes (z:AlgCode) (x:ℝ):Prop :=
  (decodeRat z.2.1:ℝ) < x ∧ x < (decodeRat z.2.2:ℝ) ∧
    Polynomial.aeval x (decodeCoeff z.1) = 0
public def decodeAlg (z:AlgCode):algebraicClosure ℚ ℝ :=
  if h:∃! x:algebraicClosure ℚ ℝ,z.describes x then
    h.exists.choose
  else 0
open Polynomial in
theorem I_mem_qbar:Complex.I ∈ qbar:= by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X ^ 2 + 1,?_,?_⟩
  · intro h
    simpa using congrArg (eval (0:ℚ)) h
  · simp
public def mkAlgComplex (x y:algebraicClosure ℚ ℝ):qbar :=
  ⟨⟨x,y⟩,by
    have h (z:algebraicClosure ℚ ℝ):((z:ℝ):ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ((mem_algebraicClosure_iff.mp z.property).isIntegral.map Complex.ofRealAm).isAlgebraic
    rw [Complex.mk_eq_add_mul_I]
    exact qbar.add_mem (h x) (qbar.mul_mem (h y) I_mem_qbar)⟩
public def decodeComplex (z:ComplexCode):qbar:= mkAlgComplex (decodeAlg z.1) (decodeAlg z.2)
public abbrev PolyCode (α:Type):= List (List ℕ × α)
open MvPolynomial in
public def decodePoly {α:Type} {R:Type*} [CommSemiring R] (dec:α→ R) (n:ℕ)
    (l:PolyCode α):MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h:i < n then X (⟨i,h⟩:Fin n) else 0).prod).sum
end OAT.Effective
end
end
end

-- CurvePeriods.RootI
section
section
noncomputable section
namespace OAT.Arith.RootI
open NumberField
lemma I_mem_qbar:Complex.I ∈ qbar :=
  Effective.I_mem_qbar
public def QI:qbar:= ⟨Complex.I,I_mem_qbar⟩
@[simp] lemma coe_QI:(QI:ℂ) = Complex.I:= rfl
lemma QI_sq:QI ^ 2 = -1:= Subtype.ext Complex.I_sq
public def Good (σ:qbar →+* ℂ):Prop:= σ QI = Complex.I
@[simp] lemma good_algebraMap:Good (algebraMap qbar ℂ):= rfl
lemma good_conj {σ:qbar →+* ℂ} (h:¬ Good σ) :
    Good ((starRingEnd ℂ).comp σ):= by
  have he:σ QI ^ 2 = Complex.I ^ 2:= by rw [← map_pow,QI_sq,map_neg,map_one,Complex.I_sq]
  have he':= (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h
  unfold Good
  simp [he']
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  (i:RootI K) (v:InfinitePlace K)
public def embedQ:K →+* qbar:= qbarEmbeddingEquiv K (i.embedding v)
@[simp] lemma coe_embedQ (x):(i.embedQ v x:ℂ) = i.embedding v x:= rfl
@[simp] lemma embedQ_val:i.embedQ v i.val = QI:= Subtype.ext (i.embedding_val v)
public def move (σ:qbar →+* ℂ):InfinitePlace K :=
  .mk (σ.comp (i.embedQ v))
@[simp] lemma move_algebraMap:i.move v (algebraMap qbar ℂ) = v :=
  i.mk_embedding v
lemma move_apply (σ:qbar →+* ℂ) (x:K) :
    i.move v σ x = ‖σ (i.embedQ v x)‖:= rfl
lemma embedding_move {σ:qbar →+* ℂ} (h:Good σ) :
    i.embedding (i.move v σ) = σ.comp (i.embedQ v) :=
  i.embedding_mk _ (by rw [RingHom.comp_apply,embedQ_val]; exact h)
lemma embedding_move_apply {σ:qbar →+* ℂ} (h:Good σ) (x:K) :
    i.embedding (i.move v σ) x = σ (i.embedQ v x) :=
  RingHom.congr_fun (i.embedding_move v h) x
lemma exists_move (w:InfinitePlace K) :
    ∃ σ:qbar →+* ℂ,Good σ ∧ i.move v σ = w:= by
  obtain ⟨σ,h⟩:= exists_embedding_comp K (i.embedQ v) (i.embedding w)
  refine ⟨σ,?_,by rw [move,h,mk_embedding]⟩
  simpa [Good] using RingHom.congr_fun h i.val
lemma embedQ_comap (f:K →+* L) (w:InfinitePlace L) :
    i.embedQ (w.comap f) = ((i.map f).embedQ w).comp f :=
  RingHom.ext fun _ => Subtype.ext (RingHom.congr_fun (i.embedding_comap f w) _)
lemma move_comap (f:K →+* L) (w:InfinitePlace L) (σ:qbar →+* ℂ) :
    i.move (w.comap f) σ = ((i.map f).move w σ).comap f:= by
  rw [move,embedQ_comap,move,InfinitePlace.comap_mk]
  rfl
end OAT.Arith.RootI
end
end
end

-- CurvePeriods.Core.Pump
section
section
noncomputable section
namespace OAT.CurvePeriods
open MvPolynomial
variable {ι ℓ σ:Type*} [Fintype ι]
public def blockDeg (e:ι ↪ ℓ) (d:ℓ × σ →₀ ℕ) (i:σ):ℕ :=
  ∑ j,d (e j,i)
public structure SameGrade (e:ι ↪ ℓ) (d d':ℓ × σ →₀ ℕ):Prop where
  off (l:ℓ):l ∉ Set.range e→ ∀ i,d (l,i) = d' (l,i)
  block:blockDeg e d = blockDeg e d'
lemma blockDeg_add (e:ι ↪ ℓ) (d d':ℓ × σ →₀ ℕ) :
    blockDeg e (d + d') = blockDeg e d + blockDeg e d':= by
  ext; simp [blockDeg,Finset.sum_add_distrib]
namespace SameGrade
variable {e:ι ↪ ℓ} {a b c d:ℓ × σ →₀ ℕ}
lemma refl (e:ι ↪ ℓ) (a:ℓ × σ →₀ ℕ):SameGrade e a a :=
  ⟨fun _ _ _ => rfl,rfl⟩
lemma symm (h:SameGrade e a b):SameGrade e b a :=
  ⟨fun l hl i => (h.off l hl i).symm,h.block.symm⟩
lemma trans (hab:SameGrade e a b) (hbc:SameGrade e b c):SameGrade e a c :=
  ⟨fun l hl i => (hab.off l hl i).trans (hbc.off l hl i),hab.block.trans hbc.block⟩
public instance:Trans (SameGrade (σ:= σ) e) (SameGrade e) (SameGrade e):= ⟨trans⟩
lemma add (hab:SameGrade e a b) (hcd:SameGrade e c d):SameGrade e (a + c) (b + d) :=
  ⟨fun l hl i => congrArg₂ (·+·) (hab.off l hl i) (hcd.off l hl i),
   by rw [blockDeg_add,blockDeg_add,hab.block,hcd.block]⟩
lemma single (e:ι ↪ ℓ) (j k:ι) (i:σ) (n:ℕ) :
    SameGrade e (Finsupp.single (e j,i) n) (Finsupp.single (e k,i) n):= by
  classical
  constructor
  · intro l hl i'
    have ne (x:ι):e x ≠ l:= fun h => hl ⟨x,h⟩
    simp [ne]
  · ext i'
    by_cases h:i = i' <;> simp [blockDeg,Finsupp.single_apply,h]
end SameGrade
lemma sum_eq_block_add_off {A:Type*} [AddCommMonoid A] [Fintype ℓ] [DecidableEq ℓ]
    (e:ι ↪ ℓ) (f:ℓ→ A) :
    ∑ l,f l = ∑ j,f (e j) + ∑ l ∈ (Finset.univ.map e)ᶜ,f l:= by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e),Finset.sum_map]
variable {e:ι ↪ ℓ} {d d':ℓ × σ →₀ ℕ}
lemma SameGrade.sum_eq [Fintype ℓ] (h:SameGrade e d d') (i:σ) :
    ∑ l,d (l,i) = ∑ l,d' (l,i):= by
  classical
  rw [sum_eq_block_add_off e]
  conv_rhs => rw [sum_eq_block_add_off e]
  refine congrArg₂ (·+·) (congrFun h.block i)
    (Finset.sum_congr rfl fun l hl => h.off l ?_ i)
  simpa [Set.mem_range] using hl
lemma SameGrade.degree_eq [Finite ℓ] [Finite σ] (h:SameGrade e d d'):d.degree = d'.degree:= by
  let:= Fintype.ofFinite ℓ
  let:= Fintype.ofFinite σ
  simp [Finsupp.degree_eq_sum,Fintype.sum_prod_type_right,h.sum_eq]
section Mass
variable [Fintype σ]
public def laneMass (w:σ→ ℕ) (d:ℓ × σ →₀ ℕ) (l:ℓ):ℝ :=
  ∑ i,(w i:ℝ) * d (l,i)
public def blockMass (e:ι ↪ ℓ) (w:σ→ ℕ) (d:ℓ × σ →₀ ℕ):ℝ :=
  ∑ j,laneMass w d (e j)
public def charge (e:ι ↪ ℓ) (w:σ→ ℕ) (ν:ι→ ℝ) (d:ℓ × σ →₀ ℕ):ℝ :=
  ∑ j,ν j * laneMass w d (e j)
variable (e) (w:σ→ ℕ)
lemma blockMass_eq_sum (d:ℓ × σ →₀ ℕ) :
    blockMass e w d = ∑ i,(w i:ℝ) * blockDeg e d i:= by
  simp only [blockMass,laneMass,blockDeg,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_comm
lemma SameGrade.blockMass_eq {e:ι ↪ ℓ} (h:SameGrade e d d') :
    blockMass e w d = blockMass e w d':= by
  simp only [blockMass_eq_sum,h.block]
lemma SameGrade.laneMass_off {e:ι ↪ ℓ} (h:SameGrade e d d') {l} (hl:l ∉ Set.range e) :
    laneMass w d l = laneMass w d' l:= by
  simp only [laneMass,h.off l hl]
lemma laneMass_add (d d':ℓ × σ →₀ ℕ) (l:ℓ) :
    laneMass w (d + d') l = laneMass w d l + laneMass w d' l:= by
  simp [laneMass,mul_add,Finset.sum_add_distrib]
lemma laneMass_nonneg (d:ℓ × σ →₀ ℕ) (l:ℓ):0 ≤ laneMass w d l:= by
  unfold laneMass
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma blockMass_nonneg (d:ℓ × σ →₀ ℕ):0 ≤ blockMass e w d :=
  Finset.sum_nonneg fun _ _ => laneMass_nonneg ..
lemma laneMass_mono (h:d ≤ d') (l:ℓ):laneMass w d l ≤ laneMass w d' l :=
  Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h _)) (Nat.cast_nonneg _)
lemma blockMass_mono (h:d ≤ d'):blockMass e w d ≤ blockMass e w d' :=
  Finset.sum_le_sum fun _ _ => laneMass_mono w h _
lemma laneMass_le_blockMass (d:ℓ × σ →₀ ℕ) (j:ι) :
    laneMass w d (e j) ≤ blockMass e w d :=
  Finset.single_le_sum (f:= fun j => laneMass w d (e j))
    (fun _ _ => laneMass_nonneg ..) (Finset.mem_univ j)
end Mass
section Pump
variable {R S:Type*} [CommSemiring R] [CommSemiring S]
variable (e) (M:σ→ Matrix ι ι R)
public def pump:MvPolynomial (ℓ × σ) R →ₐ[R] MvPolynomial (ℓ × σ) R :=
  bind₁ fun (l,i) =>
    Function.extend e (fun j => ∑ k,C (M i j k) * X (e k,i)) (fun l => X (l,i)) l
@[simp] lemma pump_C (a:R):pump e M (C a) = C a:= bind₁_C_right _ _
lemma pump_X (j:ι) (i:σ) :
    pump e M (X (e j,i)) = ∑ k,C (M i j k) * X (e k,i):= by
  simp only [pump,bind₁_X_right,e.injective.extend_apply]
lemma pump_X_off {l:ℓ} (hl:l ∉ Set.range e) (i:σ) :
    pump e M (X (l,i)) = X (l,i):= by
  rw [pump,bind₁_X_right]
  exact Function.extend_apply' _ _ _ hl
lemma pump_one [DecidableEq ι] (f:MvPolynomial (ℓ × σ) R):pump e 1 f = f:= by
  refine DFunLike.congr_fun (g:= AlgHom.id R _) (algHom_ext ?_) f
  rintro ⟨l,i⟩
  rw [AlgHom.id_apply]
  by_cases h:l ∈ Set.range e
  · obtain ⟨j,rfl⟩:= h
    simp [pump_X,Matrix.one_apply]
  · rw [pump_X_off _ _ h]
lemma pump_pump (N:σ→ Matrix ι ι R) (f:MvPolynomial (ℓ × σ) R) :
    pump e N (pump e M f) = pump e (M * N) f:= by
  refine DFunLike.congr_fun (f:= (pump e N).comp (pump e M)) (algHom_ext ?_) f
  rintro ⟨l,i⟩
  rw [AlgHom.comp_apply]
  by_cases h:l ∈ Set.range e
  · obtain ⟨j,rfl⟩:= h
    simp only [pump_X,map_sum,map_mul,pump_C,Pi.mul_apply,Matrix.mul_apply,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  · simp only [pump_X_off _ _ h]
lemma map_pump (φ:R →+* S) (f:MvPolynomial (ℓ × σ) R) :
    map φ (pump e M f) = pump e (fun i => (M i).map φ) (map φ f):= by
  refine DFunLike.congr_fun (f:= (map φ).comp (pump e M).toRingHom)
    (g:= (pump e (fun i => (M i).map φ)).toRingHom.comp (map φ)) (ringHom_ext ?_ ?_) f
  · simp
  · rintro ⟨l,i⟩
    by_cases h:l ∈ Set.range e
    · obtain ⟨j,rfl⟩:= h
      simp [pump_X]
    · simp [pump_X_off _ _ h]
lemma mem_support_pump_rel
    (r:(ℓ × σ →₀ ℕ)→ (ℓ × σ →₀ ℕ)→ Prop)
    (hrefl:∀ d,r d d)
    (hadd:∀ {a b c d},r a b→ r c d→ r (a + c) (b + d))
    (hedge:∀ i j k,M i j k ≠ 0 →
      r (Finsupp.single (e j,i) 1) (Finsupp.single (e k,i) 1))
    {f} (h:d ∈ (pump e M f).support) :
    ∃ d' ∈ f.support,r d' d:= by
  have he:pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [he] at h
  refine mem_support_bind₁_rel r (hrefl _) hadd ?_ h
  rintro ⟨l,i⟩ g hg
  by_cases hl:l ∈ Set.range e
  · obtain ⟨j,rfl⟩:= hl
    rw [pump_X] at hg
    obtain ⟨k,-,hk⟩:= mem_support_sum hg
    have hne:M i j k ≠ 0:= by intro hz; simp [hz] at hk
    rw [C_mul_X_eq_monomial] at hk
    rw [eq_of_mem_support_monomial hk]
    exact hedge _ _ _ hne
  · rw [pump_X_off _ _ hl] at hg
    rw [eq_single_of_mem_support_X hg]
    exact hrefl _
variable {e M}
lemma mem_support_pump {f} (h:d ∈ (pump e M f).support) :
    ∃ d' ∈ f.support,SameGrade e d' d :=
  mem_support_pump_rel e M _ (SameGrade.refl e) SameGrade.add
    (fun _ _ _ _ => SameGrade.single ..) h
lemma sameGrade_of_pump_monomial {a:R}
    (h:coeff d' (pump e M (monomial d a)) ≠ 0):SameGrade e d d':= by
  obtain ⟨_,hg,hgr⟩:= mem_support_pump (mem_support_iff.mpr h)
  exact eq_of_mem_support_monomial hg ▸ hgr
variable (e M)
lemma coeff_pump (f:MvPolynomial (ℓ × σ) R) (d:ℓ × σ →₀ ℕ) :
    coeff d (pump e M f) =
      ∑ c ∈ f.support,coeff c f * coeff d (pump e M (monomial c 1)):= by
  conv_lhs => rw [f.as_sum,map_sum,coeff_sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← coeff_C_mul_apply,← pump_C e M (coeff c f),← map_mul,C_mul_monomial,mul_one]
end Pump
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Core.Pace
section
section
noncomputable section
namespace OAT.CurvePeriods
namespace Pace
public def m (L:ℕ):ℕ:= 2 ^ L
public def r (L:ℕ):ℕ:= L ^ 5
public def H (L:ℕ):ℕ:= (m L)^2 * L^2
public def R (L:ℕ):ℕ:= L ^ 20
public def depth (L:ℕ):ℕ:= L ^ 8
public def lam (L:ℕ):ℝ:= ((2:ℝ) ^ (L ^ 2))⁻¹
public def bend (L:ℕ):ℝ:= R L / (H L:ℝ)
public def K (L s:ℕ):ℕ:= 2 ^ (3 * m L * L^2 / r L + 1 + s * (L * R L))
public abbrev Lane (L:ℕ):= Fin (r L)
public abbrev Samples (L:ℕ):= Fin (m L)
public abbrev Vars (L:ℕ):= Lane L × Samples L
end Pace
open Pace
public structure Pace (L:ℕ) where
  T:ℕ
  N:ℕ
  w:Samples L→ ℕ
  D:Samples L→ ℕ
  T_pos:0 < T
  N_eq:∀ i,w i * D i = N
  w_lb:∀ i,T^10 ≤ w i
  D_lb:∀ i,T^10 ≤ D i
  sep:∀ {i j},i < j→ T * w i ≤ w j
  div:∀ {d:ℕ},d ≠ 0→ d ≤ T→ ∀ i,d ∣ D i
namespace Pace
open Filter
public def fast (L:ℕ):Filter (Pace L):= comap T atTop
theorem tendsto_T (L:ℕ):Tendsto T (fast L) atTop :=
  tendsto_comap
variable {L:ℕ} (p:Pace L)
public def light:ℝ:= p.N / (p.T:ℝ)
theorem w_pos (i:Samples L):0 < p.w i :=
  (pow_pos p.T_pos _).trans_le (p.w_lb i)
theorem D_pos (i:Samples L):0 < p.D i :=
  (pow_pos p.T_pos _).trans_le (p.D_lb i)
theorem m_pos (L:ℕ):0 < m L :=
  pow_pos (by decide:0 < (2:ℕ)) _
public instance:NeZero (m L):= ⟨(m_pos L).ne'⟩
theorem N_lb:p.T^20 ≤ p.N:= by
  rw [show 20 = 10+10 from rfl,pow_add]
  exact (Nat.mul_le_mul (p.w_lb 0) (p.D_lb 0)).trans_eq (p.N_eq 0)
theorem N_pos:0 < p.N :=
  (pow_pos p.T_pos _).trans_le p.N_lb
end Pace
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Boost.Approx
section
section
noncomputable section
namespace OAT.CurvePeriods.Boost
open MvPolynomial
open scoped OAT.MvPolynomialNorm
variable {I τ V:Type*}
public structure ArithApprox (views:(qbar →+* ℂ)→ τ→ Prop)
    (model:τ→ (I→ MvPolynomial V ℂ)→ Prop)
    (height precision:ℝ) (D:I→ MvPolynomial V ℂ)
    (d:qbar) (H:I→ MvPolynomial V qbar):Prop where
  ne:d ≠ 0
  integral_den:IsIntegral ℤ d
  house_den:∀ σ:qbar →+* ℂ,‖σ d‖ ≤ Real.exp height
  integral:∀ i a,IsIntegral ℤ (d * coeff a (H i))
  house:∀ (σ:qbar →+* ℂ) i,‖map σ (H i)‖ ≤ Real.exp height
  high:∀ i,‖map (algebraMap qbar ℂ) (H i) - D i‖ ≤ Real.exp (-precision)
  low:∀ σ t,views σ t→ ∃ X,model t X ∧
    ∀ i,‖map σ (H i) - X i‖ ≤ Real.exp (-precision)
public def Deform (views:(qbar →+* ℂ)→ τ→ Prop) (model:τ→ (I→ MvPolynomial V ℂ)→ Prop)
    (height precision:ℝ) (T:I→ MvPolynomial V ℂ):Prop :=
  ∃ D:I→ Polynomial (MvPolynomial V ℂ),(∀ i,(D i).eval 0 = T i) ∧
    ∀ z:ℂ,‖z‖ = 1→ ∃ d H,
      ArithApprox views model height precision (fun i => (D i).eval (C z)) d H
variable {views:(qbar →+* ℂ)→ τ→ Prop} {model:τ→ (I→ MvPolynomial V ℂ)→ Prop}
  {h p:ℝ}
theorem ArithApprox.weaken {h' p':ℝ} {D d H}
    (ha:ArithApprox views model h p D d H) (hh:h ≤ h') (hp:p' ≤ p) :
    ArithApprox views model h' p' D d H where
  ne:= ha.ne
  integral_den:= ha.integral_den
  house_den σ:= (ha.house_den σ).trans (Real.exp_le_exp.mpr hh)
  integral:= ha.integral
  house σ i:= (ha.house σ i).trans (Real.exp_le_exp.mpr hh)
  high i:= (ha.high i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))
  low σ t hv:= by
    obtain ⟨X,hm,he⟩:= ha.low σ t hv
    exact ⟨X,hm,fun i => (he i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))⟩
theorem Deform.weaken {h' p':ℝ} {T}
    (ha:Deform views model h p T) (hh:h ≤ h') (hp:p' ≤ p) :
    Deform views model h' p' T:= by
  obtain ⟨D,h0,ha⟩:= ha
  refine ⟨D,h0,fun z hz => ?_⟩
  obtain ⟨d,H,hH⟩:= ha z hz
  exact ⟨_,_,hH.weaken hh hp⟩
section Affine
variable [Fintype I] {J:Type*} {model':τ→ (J→ MvPolynomial V ℂ)→ Prop} {g:ℝ}
private theorem error_affine (a:I→ ℂ) (b:ℂ) (hb:‖b‖ + ∑ i,‖a i‖ ≤ Real.exp g)
    {X Y:I→ MvPolynomial V ℂ} (hxy:∀ i,‖X i - Y i‖ ≤ Real.exp (-p)) :
    ‖(C b + ∑ i,C (a i) * X i) - (C b + ∑ i,C (a i) * Y i)‖ ≤ Real.exp (-(p - g)):= by
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,neg_sub,sub_eq_add_neg,
    Real.exp_add]
  have ha:∑ i,‖a i‖ ≤ Real.exp g:= (le_add_of_nonneg_left (norm_nonneg b)).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub]
  refine (norm_mul_le ..).trans ?_
  rw [norm_C]
  exact mul_le_mul_of_nonneg_left (hxy i) (norm_nonneg _)
private theorem house_affine (a:I→ ℂ) (b:ℂ)
    (hb:‖b‖ + ∑ i,‖a i‖ ≤ Real.exp g) (hh:0 ≤ h)
    {X:I→ MvPolynomial V ℂ} (hx:∀ i,‖X i‖ ≤ Real.exp h) :
    ‖C b + ∑ i,C (a i) * X i‖ ≤ Real.exp (h + g):= by
  rw [add_comm h,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  rw [add_mul,Finset.sum_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_C]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hh)
  · refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_mul_le ..).trans ?_
    rw [norm_C]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
theorem ArithApprox.affine {D d H}
    (ha:ArithApprox views model h p D d H)
    (a:J→ I→ qbar) (b:J→ qbar)
    (hh:0 ≤ h) (hg:0 ≤ g)
    (hai:∀ j i,IsIntegral ℤ (a j i)) (hbi:∀ j,IsIntegral ℤ (b j))
    (hsize:∀ (σ:qbar →+* ℂ) j,‖σ (b j)‖ + ∑ i,‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel:∀ σ t,views σ t→ ∀ X,model t X →
      model' t (fun j => C (σ (b j)) + ∑ i,C (σ (a j i)) * X i)) :
    ArithApprox views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i,C (algebraMap qbar ℂ (a j i)) * D i) d
      (fun j => C (b j) + ∑ i,C (a j i) * H i) where
  ne:= ha.ne
  integral_den:= ha.integral_den
  house_den σ:= (ha.house_den σ).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hg))
  integral j c:= by
    classical
    rw [coeff_add_apply,coeff_C_apply,coeff_sum_apply,mul_add,Finset.mul_sum]
    apply IsIntegral.add
    · split
      · exact ha.integral_den.mul (hbi j)
      · rw [mul_zero]; exact isIntegral_zero
    · refine IsIntegral.sum _ fun i _ => ?_
      rw [coeff_C_mul_apply,mul_left_comm]
      exact (hai j i).mul (ha.integral i c)
  house σ j:= by
    simp only [map_add,map_sum,map_mul,map_C]
    exact house_affine _ _ (hsize σ j) hh (ha.house σ)
  high j:= by
    simp only [map_add,map_sum,map_mul,map_C]
    exact error_affine _ _ (hsize _ j) ha.high
  low σ t hv:= by
    obtain ⟨X,hm,he⟩:= ha.low σ t hv
    refine ⟨_,hmodel σ t hv X hm,fun j => ?_⟩
    simp only [map_add,map_sum,map_mul,map_C]
    exact error_affine _ _ (hsize σ j) he
theorem Deform.affine {T} (ha:Deform views model h p T)
    (a:J→ I→ qbar) (b:J→ qbar)
    (hh:0 ≤ h) (hg:0 ≤ g)
    (hai:∀ j i,IsIntegral ℤ (a j i)) (hbi:∀ j,IsIntegral ℤ (b j))
    (hsize:∀ (σ:qbar →+* ℂ) j,‖σ (b j)‖ + ∑ i,‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel:∀ σ t,views σ t→ ∀ X,model t X →
      model' t (fun j => C (σ (b j)) + ∑ i,C (σ (a j i)) * X i)) :
    Deform views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i,C (algebraMap qbar ℂ (a j i)) * T i):= by
  obtain ⟨D,h0,hD⟩:= ha
  refine ⟨fun j => Polynomial.C (C (algebraMap qbar ℂ (b j))) +
    ∑ i,Polynomial.C (C (algebraMap qbar ℂ (a j i))) * D i,?_,?_⟩
  · simp [Polynomial.eval_finsetSum,h0]
  · intro z hz
    obtain ⟨d,H,ha⟩:= hD z hz
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_finsetSum,
      Polynomial.eval_mul]
    exact ⟨_,_,ha.affine a b hh hg hai hbi hsize hmodel⟩
end Affine
end OAT.CurvePeriods.Boost
end
end
end

-- CurvePeriods.Boost.Spec
section
section
noncomputable section
namespace OAT.CurvePeriods
open NumberField OAT.Arith
variable {K:Type} [Field K] [NumberField K] {i:RootI K}
  {n:Type} [Fintype n] [DecidableEq n]
  {cmp:Comparison K n} {S:Marks K}
public def KeyData.views (D:KeyData i cmp S) (σ:qbar →+* ℂ)
    (t:InfinitePlace K × S):Prop :=
  RootI.Good σ ∧ t.1 = i.move D.star σ
namespace Boost
open Filter MvPolynomial Pace OAT.Tensor.Dual
open Real (exp)
open scoped OAT.MvPolynomialNorm
variable {L:ℕ}
public def budget (p:Pace L):ℝ:= (L:ℝ)^100 * p.light
public def height (p:Pace L):ℝ:= lam L ^ 3 * p.N
public def precision (p:Pace L):ℝ:= (m L:ℝ)^10 * p.N
public structure SmallProbe (p:Pace L) {I:Type} [Fintype I] {k:ℕ}
    (f:(Fin k→ I)→ ℤ):Prop where
  pos:0 < k
  card:(Fintype.card I:ℝ) ≤ exp (budget p)
  bound w:|(f w:ℝ)| ≤ exp (budget p * k)
public structure SmallFamily (p:Pace L) {I Param:Type}
    (A:I→ MvPolynomial Param (MvPolynomial (Vars L) ℂ)):Prop where
  norm z:‖A z‖ ≤ exp (budget p)
  integer z:A z ∈ coeffsSubring _ (coeffsSubring _ ⊥)
public structure Works (D:KeyData i cmp S) (hi lo:ℕ) (p:Pace L):Prop where
  boost (e:n ↪ Lane L)
    {I:Type} [Fintype I] {k:ℕ} {f:(Fin k→ I)→ ℤ}
    (hf:SmallProbe p f)
    {Param:Type} {A E:I→ MvPolynomial Param (MvPolynomial (Vars L) ℂ)}
    (hA:SmallFamily p A) (hE:SmallFamily p E)
    (model:InfinitePlace K × S→ (I→ MvPolynomial (Vars L) ℂ)→ Prop)
    (hdeform:∀ q:Param→ qbar,(∀ a,IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a:ℂ)) (A z))))
    {j:ℕ} {β:Vars L →₀ ℕ}
    (hmin:lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax:∑ l,laneMass p.w β l ≤ (m L:ℝ)^2 * k * p.N)
    (hne:∃ a,coeff β (coeff a (splitDot f j A E)) ≠ 0) :
    ∃ t X E' j' β',
      model t (fun z => pump e (fun _ => D.Low lo t) (X z)) ∧
      coeff β' (splitDot f j' X E') ≠ 0 ∧
      (j':ℝ) ≤ j + k / (m L:ℝ) ∧
      SameGrade e β β' ∧
      charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * blockMass e p.w β
public class Results:Prop where
  works {K:Type} [Field K] [NumberField K] {i:RootI K}
    {n:Type} [Fintype n] [DecidableEq n]
    {cmp:Comparison K n} {S:Marks K}
    (D:KeyData i cmp S) {hi lo:ℕ} (hhi:0 < hi) (hlo:0 < lo) :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,
      (∀ j,∃ X,D.Sample (p.w j) X)→ Works D hi lo p
end Boost
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Bridge.Clock
section
section
noncomputable section
namespace OAT.CurvePeriods
public structure Clock (I C Y:Type) where
  scalar:I→ ℕ
  total:I→ ℕ
namespace Clock
public abbrev Alphabet (I C Y:Type):= (C ⊕ Y) × I
public abbrev Mon (I C Y:Type):= Alphabet I C Y →₀ ℕ
variable {I C Y:Type}
open Classical in
public def totalGrade (i:I):Mon I C Y →+ ℕ :=
  Finsupp.weight (fun x ↦ if x.2 = i then 1 else 0)
public def grade (i:I):Option C→ (Mon I C Y →+ ℕ)
  | none => totalGrade i
  | some c => ⟨⟨fun d ↦ d (.inl c,i),rfl⟩,fun _ _ ↦ rfl⟩
public def InFlag (i:I) (c:C):Alphabet I C Y→ Prop
  | (.inl c',j) => j = i ∧ c' = c
  | (.inr _,j) => j = i
open Classical in
public def flag (i:I) (c:C):Mon I C Y →+ ℕ :=
  Finsupp.weight (fun x ↦ if InFlag i c x then 1 else 0)
theorem grade_mono (i:I) (c:Option C):Monotone (grade (Y:= Y) i c):= by
  rintro d e h
  obtain ⟨a,rfl⟩:= le_iff_exists_add.mp h
  simp
@[simp] theorem grade_none (i:I):(grade (Y:= Y) (C:= C) i none) = totalGrade i:= rfl
@[simp] theorem grade_some (i:I) (c:C) (d:Mon I C Y) :
    grade i (some c) d = d (.inl c,i):= rfl
theorem totalGrade_single (i:I) (x:Alphabet I C Y) [Decidable (x.2 = i)] :
    totalGrade i (Finsupp.single x 1) = if x.2 = i then 1 else 0:= by
  simp [totalGrade,Finsupp.weight_single]
theorem flag_single (i:I) (c:C) (x:Alphabet I C Y) [Decidable (InFlag i c x)] :
    flag i c (Finsupp.single x 1) = if InFlag i c x then 1 else 0:= by
  simp [flag,Finsupp.weight_single]
section
variable [Fintype I] [Fintype C] [Fintype Y]
theorem totalGrade_eq_sum (i:I) (d:Mon I C Y) :
    totalGrade i d = ∑ x,d (x,i):= by
  classical
  rw [totalGrade,Finsupp.weight_apply,Finsupp.sum_fintype,Fintype.sum_prod_type_right,
      Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · simp
theorem flag_eq_sum (i:I) (c:C) (d:Mon I C Y) :
    flag i c d = d (.inl c,i) + ∑ y,d (.inr y,i):= by
  classical
  rw [flag,Finsupp.weight_apply,Finsupp.sum_fintype,Fintype.sum_prod_type_right,
      Finset.sum_eq_single i]
  · simp [Fintype.sum_sum_type,InFlag]
  · intro j _ hj; simp [Fintype.sum_sum_type,InFlag,hj]
  · simp
  · simp
end
variable (k:Clock I C Y)
public def cap (i:I):Option C→ ℕ
  | none => k.total i
  | some _ => k.scalar i
public def Allows (d:Mon I C Y):Prop :=
  ∀ i c,grade i c d ≤ k.cap i c
public structure Idx where
  val:Mon I C Y
  mem:k.Allows val
theorem Idx.ext {k:Clock I C Y} {x y:k.Idx} (h:x.val = y.val):x = y:= by cases x; cases y; simp_all
public def order [Fintype I]:ℕ :=
  ∑ i,k.total i
variable {k}
theorem Allows.mono {d e:Mon I C Y} (h:k.Allows e) (hle:d ≤ e):k.Allows d :=
  fun i c ↦ (grade_mono i c hle).trans (h i c)
namespace Idx
public instance:Zero k.Idx :=
  ⟨⟨0,fun _ _ ↦ by rw [map_zero]; exact Nat.zero_le _⟩⟩
@[simp] theorem val_zero:(0:k.Idx).val = 0:= rfl
theorem val_injective:Function.Injective (val (k:= k)) :=
  fun _ _ ↦ Idx.ext
public instance:Inhabited k.Idx:= ⟨0⟩
public instance [DecidableEq I] [DecidableEq C] [DecidableEq Y]:DecidableEq k.Idx :=
  val_injective.decidableEq
theorem scalar_le (d:k.Idx) (i:I) (c:C):d.val (.inl c,i) ≤ k.scalar i :=
  d.mem i (some c)
theorem total_le (d:k.Idx) (i:I):totalGrade i d.val ≤ k.total i :=
  d.mem i none
variable [Fintype I] [Fintype C] [Fintype Y]
theorem degree_le (d:k.Idx):d.val.degree ≤ k.order:= by
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro i _
  rw [← totalGrade_eq_sum]
  exact d.total_le i
public def toMon (k:Clock I C Y):k.Idx ↪ PolyAction.Mon (Alphabet I C Y) k.order :=
  ⟨fun d ↦ ⟨d.val,d.degree_le⟩,fun _ _ h ↦ val_injective (congrArg PolyAction.Mon.val h)⟩
public instance:Fintype k.Idx :=
  Fintype.ofInjective _ (toMon k).injective
theorem card_le (k:Clock I C Y) :
    Fintype.card k.Idx ≤ (k.order + 1) ^ Fintype.card (Alphabet I C Y) :=
  (Fintype.card_le_of_embedding (toMon k)).trans (PolyAction.Mon.card_le ..)
end Idx
variable {R S:Type*}
section
variable [CommSemiring R]
public structure Upper (M:Matrix (Alphabet I C Y) (Alphabet I C Y) R):Prop where
  sample:∀ x y,x.2 ≠ y.2→ M x y = 0
  scalar:∀ x i c [Decidable (x = (.inl c,i))],
    M x (.inl c,i) = if x = (.inl c,i) then 1 else 0
open scoped Matrix
namespace Upper
variable {M N:Matrix (Alphabet I C Y) (Alphabet I C Y) R}
theorem sample_eq (h:Upper M) {x y} (hxy:M x y ≠ 0):x.2 = y.2 :=
  by_contra fun he ↦ hxy (h.sample _ _ he)
theorem scalar_eq (h:Upper M) {x i c} (hxc:M x (.inl c,i) ≠ 0) :
    x = (.inl c,i):= by
  classical
  by_contra he
  exact hxc ((h.scalar ..).trans (if_neg he))
theorem one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    Upper (1:Matrix (Alphabet I C Y) (Alphabet I C Y) R) where
  sample x y h:= by
    have:x ≠ y:= fun e ↦ h (congrArg _ e)
    simp [this]
  scalar x i c:= by
    intro inst
    simp [Matrix.one_apply]
theorem map [CommSemiring S] (h:Upper M) (f:R →+* S) :
    Upper (M.map f) where
  sample x y hxy:= by simp [h.sample _ _ hxy]
  scalar x i c:= by intro inst; rw [Matrix.map_apply,h.scalar,apply_ite f,map_one,map_zero]
theorem of_blocks [DecidableEq I] [DecidableEq C]
    (D:I→ Matrix C Y R) (G:I→ Matrix Y Y R) :
    Upper (Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 (D i) 0 (G i))) where
  sample x y h:= by rw [Matrix.blockDiagonal_apply,if_neg h]
  scalar x i c:= by
    intro inst
    rw [Matrix.blockDiagonal_apply]
    rcases x with ⟨c' | y,j⟩
    · by_cases h:j = i <;> simp [h,Matrix.one_apply]
    · simp
variable [Fintype I] [Fintype C] [Fintype Y]
theorem mul (hM:Upper M) (hN:Upper N):Upper (M * N) where
  sample x y h:= by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hx:x.2 = z.2
    · rw [hN.sample _ _ (hx ▸ h),mul_zero]
    · rw [hM.sample _ _ hx,zero_mul]
  scalar x i c:= by
    intro inst
    classical
    rw [Matrix.mul_apply,Finset.sum_eq_single (.inl c,i)]
    · rw [hN.scalar,if_pos rfl,mul_one,hM.scalar]
    · intro y _ hy; rw [hN.scalar,if_neg hy,mul_zero]
    · simp
theorem mulVec_eq (h:Upper M) {v:Alphabet I C Y→ R}
    (hv:∀ y i,v (.inr y,i) = 0):M *ᵥ v = v:= by
  classical
  funext x
  change ∑ z,M x z * v z = _
  rw [Finset.sum_eq_single x]
  · rcases x with ⟨c | y,i⟩
    · rw [h.scalar,if_pos rfl,one_mul]
    · rw [hv,mul_zero]
  · rintro ⟨c | y,i⟩ _ hne
    · rw [h.scalar,if_neg (Ne.symm hne),zero_mul]
    · rw [hv,mul_zero]
  · simp
end Upper
open Classical in
public def yMat (C:Type) (M:I→ Matrix Y Y R):Matrix (Alphabet I C Y) (Alphabet I C Y) R :=
  Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 0 0 (M i))
theorem yMat_eq [iI:DecidableEq I] [iC:DecidableEq C] (M:I→ Matrix Y Y R) :
    yMat C M = Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 0 0 (M i)):= by
  unfold yMat
  congr!
theorem yMat_upper (M:I→ Matrix Y Y R) :
    Upper (yMat C M):= by
  classical
  rw [yMat_eq]
  exact Upper.of_blocks _ _
theorem yMat_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    yMat C (fun _:I ↦ (1:Matrix Y Y R)) = 1:= by
  simp only [yMat_eq,Matrix.fromBlocks_one]
  exact Matrix.blockDiagonal_one
theorem yMat_map [CommSemiring S] (M:I→ Matrix Y Y R) (f:R →+* S) :
    (yMat C M).map f = yMat C (fun i ↦ (M i).map f):= by
  classical
  simp only [yMat_eq,Matrix.blockDiagonal_map _ f (map_zero f),Matrix.fromBlocks_map,
    Matrix.map_one _ (map_zero f) (map_one f),Matrix.map_zero _ (map_zero f)]
variable [Fintype I] [Fintype C] [Fintype Y]
theorem yMat_mul (M N:I→ Matrix Y Y R) :
    yMat C (fun i ↦ M i * N i) = yMat C M * yMat C N:= by
  classical
  simp [yMat_eq,← Matrix.blockDiagonal_mul,Matrix.fromBlocks_multiply]
variable (k)
public def aff (M:Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v:Alphabet I C Y→ R):Matrix k.Idx k.Idx R :=
  (PolyAction.subMat Idx.val Idx.val (PolyAction.affine M v)).transpose
open Classical in
public def shift (v:Alphabet I C Y→ R):Matrix k.Idx k.Idx R:= k.aff 1 v
public def yLift (M:I→ Matrix Y Y R):Matrix k.Idx k.Idx R:= k.aff (yMat C M) 0
theorem shift_eq [DecidableEq I] [DecidableEq C] [DecidableEq Y] (v:Alphabet I C Y→ R) :
    k.shift v = k.aff 1 v:= by
  unfold shift
  congr!
end
end Clock
section
variable {m n k R S:Type*}
public def Routed [Zero R] (p:m→ n→ Prop) (M:Matrix m n R):Prop :=
  ∀ ⦃x y⦄,M x y ≠ 0→ p x y
namespace Routed
variable {p:m→ n→ Prop} {M N:Matrix m n R}
section
variable [Zero R]
theorem zero:Routed p (0:Matrix m n R) :=
  fun _ _ h ↦ (h rfl).elim
theorem eq_zero (h:Routed p M) {x y} (hxy:¬ p x y):M x y = 0 :=
  by_contra fun hn ↦ hxy (h hn)
theorem mono (h:Routed p M) {q:m→ n→ Prop} (hle:∀ ⦃x y⦄,p x y→ q x y) :
    Routed q M :=
  fun _ _ hn ↦ hle (h hn)
theorem one [One R] [DecidableEq m] {p:m→ m→ Prop} (hp:∀ x,p x x) :
    Routed p (1:Matrix m m R):= by
  intro x y hne
  by_cases h:x = y
  · rw [h]; apply hp
  · exact (hne (by simp [h])).elim
theorem map [Zero S] (h:Routed p M) (f:R→ S) (hf:f 0 = 0) :
    Routed p (M.map f):= by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.map_apply,h.eq_zero hxy,hf])
end
theorem add [AddZeroClass R] (h:Routed p M) (h':Routed p N) :
    Routed p (M + N):= by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.add_apply,h.eq_zero hxy,h'.eq_zero hxy,add_zero])
theorem sum [AddCommMonoid R] {ι:Type*} {s:Finset ι} {f:ι→ Matrix m n R}
    (h:∀ i ∈ s,Routed p (f i)):Routed p (∑ i ∈ s,f i) :=
  Finset.sum_induction _ (Routed p) (fun _ _ ↦ add) zero h
theorem smul [Semiring R] (h:Routed p M) (a:R):Routed p (a • M):= by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.smul_apply,h.eq_zero hxy,smul_zero])
theorem mul [Semiring R] [Fintype n] {q:n→ k→ Prop} {r:m→ k→ Prop}
    {N:Matrix n k R} (h:Routed p M) (h':Routed q N)
    (hcomp:∀ ⦃x y z⦄,p x y→ q y z→ r x z) :
    Routed r (M * N):= by
  intro x z hne
  by_contra hxz
  apply hne
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hxy:p x y
  · have hyz:¬q y z:= fun hyz ↦ hxz (hcomp hxy hyz)
    rw [h'.eq_zero hyz,mul_zero]
  · rw [h.eq_zero hxy,zero_mul]
end Routed
end
namespace Clock
variable {I C Y:Type} {k k' k'':Clock I C Y} {R:Type*}
public def RiseOK (k' k:Clock I C Y) (d e:Mon I C Y):Prop :=
  ∀ i c,grade i c d + k.cap i c ≤ grade i c e + k'.cap i c
public def RiseRel (d:k'.Idx) (e:k.Idx):Prop :=
  RiseOK k' k d.val e.val
public def DropRel (q:I→ ℕ) (d:k'.Idx) (e:k.Idx):Prop :=
  ∀ i c,flag i c e.val ≤ flag i c d.val + q i
theorem RiseOK.trans {d e f:Mon I C Y}
    (h:RiseOK k'' k' d e) (h':RiseOK k' k e f):RiseOK k'' k d f:= by
  intro i c
  specialize h i c
  specialize h' i c
  omega
theorem RiseOK.allows {d e:Mon I C Y}
    (h:RiseOK k' k d e) (he:k.Allows e):k'.Allows d:= by
  intro i c
  specialize h i c
  specialize he i c
  omega
theorem RiseOK.add_iff {d e f:Mon I C Y} :
    RiseOK k' k (d + f) (e + f) ↔ RiseOK k' k d e:= by
  unfold RiseOK
  simp only [map_add]
  apply forall₂_congr
  intro i c
  omega
theorem RiseRel.trans {d:k''.Idx} {e:k'.Idx} {f:k.Idx}
    (h:RiseRel d e) (h':RiseRel e f):RiseRel d f :=
  RiseOK.trans h h'
theorem RiseRel.refl (d:k.Idx):RiseRel d d :=
  fun _ _ ↦ le_rfl
variable {q r:I→ ℕ}
theorem DropRel.trans {d:k''.Idx} {e:k'.Idx} {f:k.Idx}
    (h:DropRel q d e) (h':DropRel r e f):DropRel (q + r) d f:= by
  intro i c
  rw [Pi.add_apply,← add_assoc]
  exact (h' i c).trans (Nat.add_le_add_right (h i c) _)
theorem DropRel.refl (d:k.Idx):DropRel q d d :=
  fun _ _ ↦ Nat.le_add_right _ _
theorem DropRel.mono {d:k'.Idx} {e:k.Idx}
    (h:DropRel q d e) (hle:q ≤ r):DropRel r d e :=
  fun i c ↦ (h i c).trans (Nat.add_le_add_left (hle i) _)
variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R]
public structure Filtered (q:I→ ℕ) (M:Matrix k'.Idx k.Idx R):Prop where
  rise:Routed RiseRel M
  drop (u:Alphabet I C Y→ R) :
    Routed (DropRel q) (k'.shift u * M * k.shift (-u))
namespace Filtered
variable {M N:Matrix k'.Idx k.Idx R}
theorem mono (h:Filtered q M) (hle:q ≤ r):Filtered r M :=
  ⟨h.rise,fun u ↦ (h.drop u).mono fun _ _ hd ↦ hd.mono hle⟩
theorem zero:Filtered q (0:Matrix k'.Idx k.Idx R) :=
  ⟨.zero,fun _ ↦ by rw [Matrix.mul_zero,Matrix.zero_mul]; exact .zero⟩
theorem add (h:Filtered q M) (h':Filtered q N):Filtered q (M + N) where
  rise:= h.rise.add h'.rise
  drop u:= by
    rw [Matrix.mul_add,Matrix.add_mul]
    exact (h.drop u).add (h'.drop u)
theorem smul (h:Filtered q M) (a:R):Filtered q (a • M) where
  rise:= h.rise.smul a
  drop u:= by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact (h.drop u).smul a
theorem sum {ι:Type*} {s:Finset ι} {f:ι→ Matrix k'.Idx k.Idx R}
    (h:∀ i ∈ s,Filtered q (f i)):Filtered q (∑ i ∈ s,f i) :=
  Finset.sum_induction _ (Filtered q) (fun _ _ ↦ add) zero h
end Filtered
public def filteredSubmodule (k' k:Clock I C Y) (R:Type*) [CommRing R] (q:I→ ℕ) :
    Submodule R (Matrix k'.Idx k.Idx R) where
  carrier:= {M | Filtered q M}
  zero_mem':= Filtered.zero
  add_mem':= Filtered.add
  smul_mem' a _ h:= Filtered.smul h a
@[simp] theorem mem_filteredSubmodule {M:Matrix k'.Idx k.Idx R} :
    M ∈ filteredSubmodule k' k R q ↔ Filtered q M :=
  Iff.rfl
end Clock
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Seed.Shape
section
section
noncomputable section
namespace OAT.CurvePeriods
public structure Shape where
  W:Type
  A:Type
  B:Type
  C:Type
  [finW:Fintype W]
  [finA:Fintype A]
  [finB:Fintype B]
  [finC:Fintype C]
namespace Shape
public instance (z:Shape):Fintype z.W:= z.finW
public instance (z:Shape):Fintype z.A:= z.finA
public instance (z:Shape):Fintype z.B:= z.finB
public instance (z:Shape):Fintype z.C:= z.finC
public abbrev Idx (X:Shape):= X.W × X.A × X.B × X.C
public abbrev Param (X Y:Shape) :=
  X.W × Y.W ⊕ X.A × Y.A ⊕ X.B × Y.B ⊕ X.C × Y.C
public abbrev Local (X Y:Shape) (R:Type):= X.Param Y→ R
variable {X Y Z X' Y' Z':Shape} {R S:Type}
namespace Local
public def mk (w:X.W→ Y.W→ R) (a:X.A→ Y.A→ R) (b:X.B→ Y.B→ R) (c:X.C→ Y.C→ R) :
    X.Local Y R :=
  Sum.elim (Function.uncurry w) <| Sum.elim (Function.uncurry a) <|
    Sum.elim (Function.uncurry b) (Function.uncurry c)
public def w (p:X.Local Y R) (i:X.W) (j:Y.W):R :=
  p (.inl (i,j))
public def a (p:X.Local Y R) (i:X.A) (j:Y.A):R :=
  p (.inr (.inl (i,j)))
public def b (p:X.Local Y R) (i:X.B) (j:Y.B):R :=
  p (.inr (.inr (.inl (i,j))))
public def c (p:X.Local Y R) (i:X.C) (j:Y.C):R :=
  p (.inr (.inr (.inr (i,j))))
section
variable (w:X.W→ Y.W→ R) (a:X.A→ Y.A→ R) (b:X.B→ Y.B→ R) (c:X.C→ Y.C→ R)
@[simp] theorem w_mk:(mk w a b c).w = w:= rfl
@[simp] theorem a_mk:(mk w a b c).a = a:= rfl
@[simp] theorem b_mk:(mk w a b c).b = b:= rfl
@[simp] theorem c_mk:(mk w a b c).c = c:= rfl
end
end Local
section act
variable [CommSemiring R]
public def Local.kernel (p:X.Local Y R) (x:X.Idx) (y:Y.Idx):R :=
  p.w x.1 y.1 * p.a x.2.1 y.2.1 * p.b x.2.2.1 y.2.2.1 * p.c x.2.2.2 y.2.2.2
public def act (p:X.Local Y R) (T:X.Idx→ R) (y:Y.Idx):R :=
  ∑ x,T x * p.kernel x y
public def Res (T:X.Idx→ R) (U:Y.Idx→ R):Prop :=
  ∃ p:X.Local Y R,U = act p T
section map
variable [CommSemiring S] (f:R →+* S) (p:X.Local Y R) (T:X.Idx→ R)
theorem map_kernel (x y):f (p.kernel x y) = Local.kernel (f ∘ p) x y:= by
  simp only [Local.kernel,map_mul]
  rfl
theorem map_act (y):f (act p T y) = act (f ∘ p) (f ∘ T) y:= by
  simp only [act,map_sum,map_mul,map_kernel,Function.comp_apply]
theorem Res.map {T:X.Idx→ R} {U:Y.Idx→ R} (h:Res T U) :
    Res (f ∘ T) (f ∘ U):= by
  obtain ⟨q,rfl⟩:= h
  exact ⟨_,funext (map_act f q T)⟩
end map
public def Local.thenMap (p:X.Local Y R) (q:Y.Local Z R):X.Local Z R :=
  .mk
    (fun i k => ∑ j,p.w i j * q.w j k)
    (fun i k => ∑ j,p.a i j * q.a j k)
    (fun i k => ∑ j,p.b i j * q.b j k)
    (fun i k => ∑ j,p.c i j * q.c j k)
private theorem pair_factor {I J:Type} [Fintype I] [Fintype J] (f:I→ R) (g:J→ R) :
    (∑ i,f i) * ∑ j,g j = ∑ p:I × J,f p.1 * g p.2:= by
  rw [Fintype.sum_prod_type,Fintype.sum_mul_sum]
theorem Local.kernel_thenMap (p:X.Local Y R) (q:Y.Local Z R)
    (x:X.Idx) (z:Z.Idx) :
    (p.thenMap q).kernel x z = ∑ y,p.kernel x y * q.kernel y z:= by
  simp only [kernel,thenMap,w_mk,a_mk,b_mk,c_mk]
  rw [mul_assoc,mul_assoc,pair_factor,pair_factor,pair_factor]
  refine Finset.sum_congr rfl fun y _ => ?_
  ac_rfl
theorem act_thenMap (p:X.Local Y R) (q:Y.Local Z R) (T:X.Idx→ R) :
    act (p.thenMap q) T = act q (act p T):= by
  funext z
  simp only [act,Local.kernel_thenMap,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm
theorem Res.trans {T:X.Idx→ R} {U:Y.Idx→ R} {V:Z.Idx→ R}
    (h:Res T U) (h':Res U V):Res T V:= by
  obtain ⟨p,rfl⟩:= h
  obtain ⟨q,rfl⟩:= h'
  exact ⟨_,(act_thenMap p q T).symm⟩
open Classical in
theorem res_select (T:X.Idx→ R)
    (w:Y.W→ X.W) (kw:Y.W→ R)
    (a:Y.A→ X.A) (ka:Y.A→ R)
    (b:Y.B→ X.B) (kb:Y.B→ R)
    (c:Y.C→ X.C) (kc:Y.C→ R) :
    Res T (fun y:Y.Idx =>
      T (w y.1,a y.2.1,b y.2.2.1,c y.2.2.2) *
        (kw y.1 * ka y.2.1 * kb y.2.2.1 * kc y.2.2.2)):= by
  let p:X.Local Y R:= .mk
    (fun i j => if i = w j then kw j else 0)
    (fun i j => if i = a j then ka j else 0)
    (fun i j => if i = b j then kb j else 0)
    (fun i j => if i = c j then kc j else 0)
  refine ⟨p,funext fun y => Eq.symm ?_⟩
  simp [act,Fintype.sum_prod_type,Local.kernel,p,ite_mul,mul_ite]
theorem res_pull {T:X.Idx→ R} {U:Y.Idx→ R}
    (w:Y.W→ X.W) (a:Y.A→ X.A) (b:Y.B→ X.B) (c:Y.C→ X.C)
    (h:∀ y:Y.Idx,U y = T (w y.1,a y.2.1,b y.2.2.1,c y.2.2.2)):Res T U:= by
  rw [show U = _ from funext h]
  simpa only [mul_one] using
    res_select T (Y:= Y) w (fun _ => 1) a (fun _ => 1) b (fun _ => 1) c (fun _ => 1)
theorem res_refl (T:X.Idx→ R):Res T T :=
  res_pull id id id id (fun _ => rfl)
end act
public abbrev prod (X Y:Shape):Shape :=
  ⟨X.W × Y.W,X.A × Y.A,X.B × Y.B,X.C × Y.C⟩
public def split (X Y:Shape):(X.prod Y).Idx ≃ X.Idx × Y.Idx where
  toFun z :=
    ((z.1.1,z.2.1.1,z.2.2.1.1,z.2.2.2.1),
     (z.1.2,z.2.1.2,z.2.2.1.2,z.2.2.2.2))
  invFun p :=
    ((p.1.1,p.2.1),(p.1.2.1,p.2.2.1),(p.1.2.2.1,p.2.2.2.1),(p.1.2.2.2,p.2.2.2.2))
  left_inv _:= rfl
  right_inv _:= rfl
public def pair (x:X.Idx) (y:Y.Idx):(X.prod Y).Idx :=
  (split X Y).symm (x,y)
public def tmul [Mul R] (T:X.Idx→ R) (U:Y.Idx→ R) (z:(X.prod Y).Idx):R :=
  T (split X Y z).1 * U (split X Y z).2
@[simp] theorem tmul_pair [Mul R] (T:X.Idx→ R) (U:Y.Idx→ R) (x y) :
    tmul T U (pair x y) = T x * U y:= rfl
theorem sum_pair [AddCommMonoid R] (f:(X.prod Y).Idx→ R) :
    ∑ z,f z = ∑ x,∑ y,f (pair x y):= by
  rw [← (split X Y).symm.sum_comp f,Fintype.sum_prod_type]
  rfl
theorem card_prod_idx (X Y:Shape) :
    Fintype.card (X.prod Y).Idx = Fintype.card X.Idx * Fintype.card Y.Idx:= by
  rw [Fintype.card_congr (split X Y),Fintype.card_prod]
section
variable [CommSemiring R]
public def Local.parallel (p:X.Local X' R) (q:Y.Local Y' R) :
    (X.prod Y).Local (X'.prod Y') R :=
  .mk
    (fun i j => p.w i.1 j.1 * q.w i.2 j.2)
    (fun i j => p.a i.1 j.1 * q.a i.2 j.2)
    (fun i j => p.b i.1 j.1 * q.b i.2 j.2)
    (fun i j => p.c i.1 j.1 * q.c i.2 j.2)
theorem Local.kernel_parallel (p:X.Local X' R) (q:Y.Local Y' R) (x y x' y') :
    (p.parallel q).kernel (pair x y) (pair x' y') = p.kernel x x' * q.kernel y y':= by
  simp only [kernel,parallel,w_mk,a_mk,b_mk,c_mk]
  ac_rfl
theorem pair_induction {motive:(X.prod Y).Idx→ Prop} (z) (h:∀ x y,motive (pair x y)) :
    motive z :=
  h (split X Y z).1 (split X Y z).2
theorem act_parallel (p:X.Local X' R) (q:Y.Local Y' R)
    (T:X.Idx→ R) (U:Y.Idx→ R) :
    act (p.parallel q) (tmul T U) = tmul (act p T) (act q U):= by
  funext z
  induction z using pair_induction with
  | _ x y =>
    rw [tmul_pair]
    unfold act
    rw [Fintype.sum_mul_sum,sum_pair]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [tmul_pair,Local.kernel_parallel]
    ac_rfl
theorem Res.prod {T:X.Idx→ R} {U:Y.Idx→ R}
    {T':X'.Idx→ R} {U':Y'.Idx→ R}
    (h:Res T T') (k:Res U U') :
    Res (tmul T U) (tmul T' U'):= by
  obtain ⟨p,rfl⟩:= h
  obtain ⟨q,rfl⟩:= k
  exact ⟨_,(act_parallel p q T U).symm⟩
variable (T:X.Idx→ R) (U:Y.Idx→ R) (V:Z.Idx→ R)
theorem res_comm:Res (tmul T U) (tmul U T) :=
  res_pull Prod.swap Prod.swap Prod.swap Prod.swap
    (fun _ => mul_comm _ _)
theorem res_assoc:Res (tmul (tmul T U) V) (tmul T (tmul U V)) :=
  res_pull
    (fun x => ((x.1,x.2.1),x.2.2))
    (fun x => ((x.1,x.2.1),x.2.2))
    (fun x => ((x.1,x.2.1),x.2.2))
    (fun x => ((x.1,x.2.1),x.2.2))
    (fun _ => (mul_assoc _ _ _).symm)
theorem res_assoc':Res (tmul T (tmul U V)) (tmul (tmul T U) V) :=
  res_pull
    (fun x => (x.1.1,x.1.2,x.2))
    (fun x => (x.1.1,x.1.2,x.2))
    (fun x => (x.1.1,x.1.2,x.2))
    (fun x => (x.1.1,x.1.2,x.2))
    (fun _ => mul_assoc _ _ _)
theorem map_tmul [CommSemiring S] (f:R →+* S) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext (fun _ => map_mul f _ _)
end
public abbrev unitFmt:Shape:= ⟨Unit,Unit,Unit,Unit⟩
theorem card_unitFmt:Fintype.card unitFmt.Idx = 1:= by
  change Fintype.card (Unit × Unit × Unit × Unit) = _
  simp
section
variable [CommSemiring R] (T:X.Idx→ R)
public def one:unitFmt.Idx→ R:= fun _ => 1
theorem res_unit:Res (tmul T one) T :=
  res_pull (fun x => (x,())) (fun x => (x,())) (fun x => (x,())) (fun x => (x,()))
    (fun _ => (mul_one _).symm)
theorem res_unit':Res T (tmul T one) :=
  res_pull Prod.fst Prod.fst Prod.fst Prod.fst
    (fun _ => mul_one _)
end
section pi
variable {I:Type} [Fintype I] [DecidableEq I]
public abbrev pi (D:I→ Shape):Shape where
  W:= ∀ i,(D i).W
  A:= ∀ i,(D i).A
  B:= ∀ i,(D i).B
  C:= ∀ i,(D i).C
public def splitPi (D:I→ Shape):(pi D).Idx ≃ (∀ i,(D i).Idx) where
  toFun z i:= (z.1 i,z.2.1 i,z.2.2.1 i,z.2.2.2 i)
  invFun z :=
    (fun i => (z i).1,fun i => (z i).2.1,fun i => (z i).2.2.1,fun i => (z i).2.2.2)
  left_inv _:= rfl
  right_inv _:= rfl
theorem card_pi_idx (D:I→ Shape) :
    Fintype.card (pi D).Idx = ∏ i,Fintype.card (D i).Idx:= by
  rw [Fintype.card_congr (splitPi D),Fintype.card_pi]
variable [CommSemiring R] {D D':I→ Shape}
public def tpi (T:∀ i,(D i).Idx→ R) (z:(pi D).Idx):R :=
  ∏ i,T i (splitPi D z i)
public def Local.prodPi (p:∀ i,(D i).Local (D' i) R):(pi D).Local (pi D') R :=
  .mk
    (fun x y => ∏ i,(p i).w (x i) (y i))
    (fun x y => ∏ i,(p i).a (x i) (y i))
    (fun x y => ∏ i,(p i).b (x i) (y i))
    (fun x y => ∏ i,(p i).c (x i) (y i))
theorem Local.kernel_prodPi (p:∀ i,(D i).Local (D' i) R)
    (x:(pi D).Idx) (y:(pi D').Idx) :
    (prodPi p).kernel x y = ∏ i,(p i).kernel (splitPi _ x i) (splitPi _ y i):= by
  simp only [kernel,Finset.prod_mul_distrib]; rfl
theorem act_prodPi (p:∀ i,(D i).Local (D' i) R)
    (T:∀ i,(D i).Idx→ R) :
    act (Local.prodPi p) (tpi T) = tpi (fun i => act (p i) (T i)):= by
  funext y
  simp only [tpi,act,Local.kernel_prodPi]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (splitPi D) _ _ (fun x => ?_)
  exact Finset.prod_mul_distrib.symm
theorem res_pi {T:∀ i,(D i).Idx→ R} {T':∀ i,(D' i).Idx→ R}
    (h:∀ i,Res (T i) (T' i)) :
    Res (tpi T) (tpi T'):= by
  choose p hp using h
  rw [show T' = _ from funext hp,← act_prodPi]
  exact ⟨_,rfl⟩
theorem map_tpi [CommSemiring S] (f:R →+* S) (T:∀ i,(D i).Idx→ R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext (fun _ => map_prod f _ _)
end pi
end Shape
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Seed.Basic
section
section
noncomputable section
namespace OAT.CurvePeriods.Seed
open Pace
public structure Simplex (d:Type) [Fintype d] (n:ℕ) where
  val:d→ ℕ
  bound:∑ j,val j ≤ n
theorem Simplex.ext {d:Type} [Fintype d] {n:ℕ} {x y:Simplex d n} (h:x.val = y.val):x = y:= by cases x; cases y; simp_all
namespace Simplex
variable {d:Type} [Fintype d] {n:ℕ}
theorem le (x:Simplex d n) (j):x.val j ≤ n:= by
  apply le_trans _ x.bound
  exact Finset.single_le_sum (f:= x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
public instance:Nonempty (Simplex d n) :=
  ⟨⟨(fun _ => 0),by simp⟩⟩
public instance:Fintype (Simplex d n):= by
  classical
  let f (x:Simplex d n) (j:d):Fin (n+1):= ⟨x.val j,Nat.lt_succ_of_le (x.le j)⟩
  exact Fintype.ofInjective f fun x y h =>
    Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))
theorem card (d:Type) [Fintype d] (n:ℕ) :
    Fintype.card (Simplex d n) = (n + Fintype.card d).choose (Fintype.card d):= by
  classical
  let e:Simplex d n ≃ {f:Option d→ ℕ // ∑ j,f j = n}:= {
    toFun x:= ⟨fun s => Option.elim s (n - ∑ j,x.val j) x.val,by
      simpa [Fintype.sum_option] using (Nat.sub_add_cancel x.bound)⟩
    invFun y:= ⟨(fun j => y.val (some j)),by
      have:= y.2
      rw [Fintype.sum_option] at this
      omega⟩
    left_inv x:= rfl
    right_inv y:= by
      apply Subtype.ext
      funext j
      cases j with
      | none =>
        change n - ∑ j,y.val (some j) = y.val none
        have:= y.2
        rw [Fintype.sum_option] at this
        omega
      | some _ => rfl
  }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype _ _).symm),
    Sym.card_sym_eq_choose,Fintype.card_option,
    show Fintype.card d + 1 + n - 1 = n + Fintype.card d by omega]
  exact Nat.choose_symm_add
end Simplex
public structure Orders (growth extra:ℕ) where
  deriv:ℕ
  mul:ℕ
  deriv_le:deriv ≤ growth
  mul_le:mul ≤ deriv + extra
theorem Orders.ext {g e:ℕ} {x y:Orders g e} (hd:x.deriv = y.deriv) (hm:x.mul = y.mul):x = y:= by cases x; cases y; simp_all
namespace Orders
variable {g e:ℕ}
public instance:Nonempty (Orders g e) :=
  ⟨⟨0,0,Nat.zero_le _,Nat.zero_le _⟩⟩
public def bound:Orders g e ↪ Fin (g+1) × Fin (g+e+1) where
  toFun t :=
    (⟨t.deriv,Nat.lt_succ_of_le t.deriv_le⟩,
     ⟨t.mul,Nat.lt_succ_of_le (t.mul_le.trans (Nat.add_le_add_right t.deriv_le e))⟩)
  inj' _ _ h :=
    Orders.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
public instance:Fintype (Orders g e):= by
  classical
  exact Fintype.ofInjective _ Orders.bound.injective
end Orders
public def pascal {R:Type} [CommSemiring R] (x:R) (k i:ℕ):R :=
  (i.choose k:R) * x ^ (i-k)
public def op {R:Type} [CommSemiring R] (x:R) (a b k i:ℕ):R :=
  if b ≤ k then
    ((k-b+a).choose a:R) * pascal x (k-b+a) i
  else 0
variable {L:ℕ}
public def extra (p:Pace L) (i:Samples L):ℕ :=
  p.D i / 2 ^ (L ^ 2)
public def growth (p:Pace L) (s:ℕ) (i:Samples L):ℕ :=
  extra p i + s * (p.D i / (2 ^ (L ^ 2)) ^ 2)
public def Dplus (p:Pace L) (i:Samples L):ℕ :=
  p.D i + extra p i
public abbrev Cells (L:ℕ):= Fin (m L)
public abbrev Offset (L s:ℕ) :=
  Lane L→ ↥(Set.Icc (-(K L s:ℤ)) (K L s:ℤ))
public def Offset.zero (L s:ℕ):Offset L s :=
  fun _ => ⟨0,neg_nonpos.mpr (Int.natCast_nonneg _),Int.natCast_nonneg _⟩
public abbrev CellOps (p:Pace L) (s:ℕ) :=
  Offset L s × (∀ i:Samples L,Orders (growth p s i) (extra p i))
public abbrev scalarShape (p:Pace L) (s:ℕ):Shape where
  W:= Unit
  A:= Cells L→ ∀ i,Fin (p.D i)
  B:= Cells L→ CellOps p s
  C:= Cells L→ ∀ i,Fin (Dplus p i)
theorem scalar_nonempty (p:Pace L) (s:ℕ) :
    Nonempty (scalarShape p s).Idx :=
  ⟨((),fun _ i => ⟨0,p.D_pos i⟩,
    fun _ => (Offset.zero L s,Classical.ofNonempty),
    fun _ i => ⟨0,lt_of_lt_of_le (p.D_pos i) (Nat.le_add_right ..)⟩)⟩
public def step {R:Type} [CommRing R] {s:ℕ} (x:Vars L→ R)
    (z:Offset L s) (i:Samples L):R :=
  ∑ l,((z l).val:R) * x (l,i)
public def scalarAt {R:Type} [CommRing R] (p:Pace L) (s:ℕ) (x:Vars L→ R)
    (e:(scalarShape p s).Idx):R :=
  let input:= e.2.1
  let off:= fun c => (e.2.2.1 c).1
  let ord:= fun c => (e.2.2.1 c).2
  let output:= e.2.2.2
  ∏ c:Cells L,∏ i:Samples L,
    op (step x (off c) i) (ord c i).deriv (ord c i).mul
      (output c i).val (input c i).val
public def scalar (p:Pace L) (s:ℕ):(scalarShape p s).Idx→ MvPolynomial (Vars L) ℂ :=
  scalarAt p s MvPolynomial.X
theorem map_op {R S:Type} [CommSemiring R] [CommSemiring S]
    (f:R →+* S) (x:R) (a b k i:ℕ) :
    f (op x a b k i) = op (f x) a b k i:= by
  simp [op,pascal,apply_ite f]
theorem map_scalarAt {R S:Type} [CommRing R] [CommRing S]
    (f:R →+* S) (p:Pace L) (s:ℕ) (x:Vars L→ R)
    (e:(scalarShape p s).Idx) :
    f (scalarAt p s x e) = scalarAt p s (f ∘ x) e:= by
  simp [scalarAt,step,map_op]
public def slowLen (p:Pace L) (i:Samples L):ℕ :=
  m L ^ 100 * p.D i
public def slowGrowth (p:Pace L) (i:Samples L):ℕ :=
  slowLen p i / (2 ^ (L ^ 2)) ^ 5
public abbrev SlowMono (p:Pace L) (d:Type) [Fintype d] :=
  ∀ i:Samples L,Simplex d (slowLen p i)
public abbrev SlowOps (p:Pace L) (d:Type) [Fintype d] :=
  ∀ i:Samples L,Simplex d (slowGrowth p i) × Simplex d (slowGrowth p i)
public def slow {R:Type} [CommSemiring R] {p:Pace L} {d:Type} [Fintype d]
    (b:SlowOps p d) (k i:SlowMono p d):R :=
  ∏ s:Samples L,∏ j:d,op 0 ((b s).1.val j) ((b s).2.val j) ((k s).val j) ((i s).val j)
public structure Bundle where
  A:Type
  W:Type
  [finA:Fintype A]
  [finW:Fintype W]
  [neA:Nonempty A]
  [neW:Nonempty W]
namespace Bundle
public instance (z:Bundle):Fintype z.A:= z.finA
public instance (z:Bundle):Fintype z.W:= z.finW
public instance (z:Bundle):Nonempty z.A:= z.neA
public instance (z:Bundle):Nonempty z.W:= z.neW
public def Small (b:Bundle) (p:Pace L):Prop :=
  (Fintype.card b.A:ℝ) * Fintype.card b.W ≤ Real.exp (p.light / 100)
variable (b:Bundle) (p:Pace L) (d:Type) [Fintype d]
public abbrev shape:Shape where
  W:= b.W
  A:= SlowMono p d × b.A
  B:= SlowOps p d × b.A × b.A
  C:= SlowMono p d × b.A × b.W
theorem nonempty:Nonempty (b.shape p d).Idx :=
  inferInstanceAs (Nonempty (b.W × (SlowMono p d × b.A) ×
    (SlowOps p d × b.A × b.A) × SlowMono p d × b.A × b.W))
open Classical in
public def tensorOver (R:Type) [CommSemiring R] (e:(b.shape p d).Idx):R :=
  let i:= e.2.1
  let a:= e.2.2.1
  let k:= e.2.2.2
  if i.2 = a.2.1 ∧ a.2.2 = k.2.1 ∧ e.1 = k.2.2 then slow a.1 k.1 i.1 else 0
public def tensor:(b.shape p d).Idx→ ℂ :=
  b.tensorOver p d ℂ
theorem map_tensorOver {R S:Type} [CommSemiring R] [CommSemiring S]
    (f:R →+* S) (e) :
    f (b.tensorOver p d R e) = b.tensorOver p d S e:= by
  simp [tensorOver,apply_ite f,slow,map_op]
end Bundle
end OAT.CurvePeriods.Seed
end
end
end

-- CurvePeriods.Bridge.Exchange
section
section
noncomputable section
namespace OAT.CurvePeriods
open scoped Matrix Matrix.Norms.Operator OAT.MvPolynomialNorm
public structure Clock.Gauge (I C Y:Type) (R:Type*)
    [Fintype I] [Fintype C] [Fintype Y]
    [DecidableEq I] [DecidableEq C] [DecidableEq Y] [CommRing R] where
  g:(k:Clock I C Y)→ Matrix k.Idx k.Idx R
  back:(k:Clock I C Y)→ Matrix k.Idx k.Idx R
  g_back k:g k * back k = 1
  back_g k:back k * g k = 1
  comm_shift k {v:Clock.Alphabet I C Y→ R} (hv:∀ y i,v (.inr y,i) = 0) :
    g k * k.shift v = k.shift v * g k
  conj {a b:Clock I C Y} {q:I→ ℕ} {F:Matrix b.Idx a.Idx R} :
    Clock.Filtered q F→ Clock.Filtered q (g b * F * back a)
  back_conj {a b:Clock I C Y} {q:I→ ℕ} {F:Matrix b.Idx a.Idx R} :
    Clock.Filtered q F→ Clock.Filtered q (back b * F * g a)
namespace Bridge
open Pace Seed
open scoped Kronecker
section
variable {m n v k l h R S:Type*}
public def cut (A:Matrix (m × k) (n × l) R) (i:k) (j:l):Matrix m n R :=
  A.submatrix (·,i) (·,j)
@[simp] theorem cut_apply (A:Matrix (m × k) (n × l) R) (i j x y) :
    cut A i j x y = A (x,i) (y,j):= rfl
theorem cut_ext {A B:Matrix (m × k) (n × l) R}
    (he:∀ i j,cut A i j = cut B i j):A = B :=
  Matrix.ext fun (x,i) (y,j) ↦ congrArg (fun T ↦ T x y) (he i j)
theorem cut_map (A:Matrix (m × k) (n × l) R) (f:R→ S) (i j) :
    cut (A.map f) i j = (cut A i j).map f:= rfl
theorem cut_zero [Zero R] (i:k) (j:l) :
    cut (0:Matrix (m × k) (n × l) R) i j = 0:= rfl
theorem cut_add [Add R] (A B:Matrix (m × k) (n × l) R) (i j) :
    cut (A + B) i j = cut A i j + cut B i j:= rfl
theorem cut_sum [AddCommMonoid R] {ι:Type*} (s:Finset ι) (A:ι→ Matrix (m × k) (n × l) R)
    (i j) :
    cut (∑ t ∈ s,A t) i j = ∑ t ∈ s,cut (A t) i j :=
  Matrix.ext fun x y ↦ by simp [Matrix.sum_apply]
theorem cut_one [Zero R] [One R] [DecidableEq m] [DecidableEq k] (i j:k) :
    cut (1:Matrix (m × k) (m × k) R) i j = if i = j then 1 else 0:= by
  apply Matrix.ext
  intro x y
  by_cases hij:i = j <;> simp [hij,Matrix.one_apply]
theorem cut_blockDiagonal [Zero R] [DecidableEq k] (A:k→ Matrix m n R) (i j) :
    cut (Matrix.blockDiagonal A) i j = if i = j then A i else 0:= by
  apply Matrix.ext
  intro x y
  rw [cut_apply,Matrix.blockDiagonal_apply]
  split <;> rfl
theorem cut_kronecker [CommSemiring R] (A:Matrix m n R) (B:Matrix k l R) (i j) :
    cut (A ⊗ₖ B) i j = (B i j) • A :=
  Matrix.ext fun x y ↦ mul_comm (A x y) (B i j)
variable [Semiring R] [Fintype n]
theorem cut_mul [Fintype l] (A:Matrix (m × k) (n × l) R) (B:Matrix (n × l) (v × h) R) (i j) :
    cut (A * B) i j = ∑ t,cut A i t * cut B t j:= by
  apply Matrix.ext
  intro x y
  simp only [cut_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type_right]
theorem cut_diag_mul [Fintype k] [DecidableEq k] (A:k→ Matrix m n R)
    (B:Matrix (n × k) (v × h) R) (i j) :
    cut (Matrix.blockDiagonal A * B) i j = A i * cut B i j:= by
  rw [cut_mul,Finset.sum_eq_single i]
  · rw [cut_blockDiagonal,if_pos rfl]
  · intro t _ ht; rw [cut_blockDiagonal,if_neg (Ne.symm ht),Matrix.zero_mul]
  · simp
theorem cut_mul_diag [Fintype l] [DecidableEq l] (A:Matrix (m × k) (n × l) R)
    (B:l→ Matrix n v R) (i j) :
    cut (A * Matrix.blockDiagonal B) i j = cut A i j * B j:= by
  rw [cut_mul,Finset.sum_eq_single j]
  · rw [cut_blockDiagonal,if_pos rfl]
  · intro t _ ht; rw [cut_blockDiagonal,if_neg ht,Matrix.mul_zero]
  · simp
end
section
variable {m n k l R S:Type} {r s:ℝ}
public def Factors [Semiring R] (r:ℝ) (A:Matrix m n R):Prop :=
  ∃ (d:Type) (_:Fintype d),(Fintype.card d:ℝ) ≤ r ∧
    ∃ (U:Matrix m d R) (V:Matrix d n R),U * V = A
namespace Factors
section
variable [Semiring R] {A B:Matrix m n R}
theorem mono (h:Factors r A) (hle:r ≤ s):Factors s A :=
  let ⟨d,f,hd,hA⟩:= h; ⟨d,f,hd.trans hle,hA⟩
theorem rows [Fintype m] (A:Matrix m n R):Factors (Fintype.card m) A:= by
  classical exact ⟨m,inferInstance,le_rfl,1,A,Matrix.one_mul _⟩
theorem cols [Fintype n] (A:Matrix m n R):Factors (Fintype.card n) A:= by
  classical exact ⟨n,inferInstance,le_rfl,A,1,Matrix.mul_one _⟩
theorem zero:Factors 0 (0:Matrix m n R) :=
  ⟨Empty,inferInstance,by simp,0,0,Matrix.zero_mul _⟩
theorem mul_left [Fintype m] (h:Factors r A) (B:Matrix k m R) :
    Factors r (B * A):= by
  obtain ⟨d,f,hd,U,V,rfl⟩:= h
  exact ⟨d,f,hd,B * U,V,Matrix.mul_assoc ..⟩
theorem mul_right [Fintype n] (h:Factors r A) (B:Matrix n k R) :
    Factors r (A * B):= by
  obtain ⟨d,f,hd,U,V,rfl⟩:= h
  exact ⟨d,f,hd,U,V * B,(Matrix.mul_assoc ..).symm⟩
theorem submatrix (h:Factors r A) (i:k→ m) (j:l→ n) :
    Factors r (A.submatrix i j):= by
  obtain ⟨d,f,hd,U,V,rfl⟩:= h
  exact ⟨d,f,hd,_,_,Matrix.submatrix_mul_equiv U V i (Equiv.refl d) j⟩
theorem map [Semiring S] (h:Factors r A) (g:R →+* S) :
    Factors r (A.map g):= by
  obtain ⟨d,f,hd,U,V,rfl⟩:= h
  exact ⟨d,f,hd,_,_,Matrix.map_mul.symm⟩
theorem add (h:Factors r A) (h':Factors s B) :
    Factors (r + s) (A + B):= by
  obtain ⟨d,f,hd,U,V,rfl⟩:= h
  obtain ⟨d',f',hd',U',V',rfl⟩:= h'
  refine ⟨d ⊕ d',inferInstance,?_,_,_,Matrix.fromCols_mul_fromRows ..⟩
  rw [Fintype.card_sum,Nat.cast_add]
  exact add_le_add hd hd'
end
theorem kronecker [CommSemiring R] {A:Matrix m n R} {B:Matrix k l R}
    (h:Factors r A) (h':Factors s B) :
    Factors (r * s) (A ⊗ₖ B):= by
  obtain ⟨d,f,hd,U,V,rfl⟩:= h
  obtain ⟨d',f',hd',U',V',rfl⟩:= h'
  refine ⟨d × d',inferInstance,?_,_,_,(Matrix.mul_kronecker_mul ..).symm⟩
  rw [Fintype.card_prod,Nat.cast_mul]
  exact mul_le_mul hd hd' (by positivity) ((Nat.cast_nonneg _).trans hd)
end Factors
end
section
open MvPolynomial
variable {m n V:Type*} {b b':ℝ} {d d':qbar}
public structure Den (b:ℝ) (d:qbar):Prop where
  ne:d ≠ 0
  integral:IsIntegral ℤ d
  house:∀ σ:qbar →+* ℂ,‖σ d‖ ≤ Real.exp b
public def ints (V:Type*):Subring (MvPolynomial V qbar) :=
  coeffsSubring V (integralClosure ℤ qbar).toSubring
theorem mem_ints {p:MvPolynomial V qbar} :
    p ∈ ints V ↔ ∀ e,IsIntegral ℤ (coeff e p):= Iff.rfl
public def Clears (d:qbar) (A:Matrix m n (MvPolynomial V qbar)):Prop :=
  ∀ i j,C d * A i j ∈ ints V
public def House [Fintype m] [Fintype n] (b:ℝ) (A:Matrix m n (MvPolynomial V qbar)):Prop :=
  ∀ σ:qbar →+* ℂ,‖A.map (map σ)‖ ≤ Real.exp b
public structure Budget [Fintype m] [Fintype n] (b:ℝ) (d:qbar)
    (A:Matrix m n (MvPolynomial V qbar)):Prop where
  den:Den b d
  clears:Clears d A
  house:House b A
public def GateHeight [Fintype m] [Fintype n] (b:ℝ) (A:Matrix m n (MvPolynomial V qbar)):Prop :=
  ∃ d,Budget b d A
namespace Den
theorem mono (h:Den b d) (hle:b ≤ b'):Den b' d :=
  ⟨h.ne,h.integral,fun σ ↦ (h.house σ).trans (Real.exp_le_exp.mpr hle)⟩
theorem one:Den 0 1 :=
  ⟨one_ne_zero,isIntegral_one,fun σ ↦ by simp⟩
theorem mul (h:Den b d) (h':Den b' d'):Den (b + b') (d * d') where
  ne:= mul_ne_zero h.ne h'.ne
  integral:= h.integral.mul h'.integral
  house σ:= by
    rw [map_mul,norm_mul,Real.exp_add]
    exact mul_le_mul (h.house σ) (h'.house σ) (norm_nonneg _) (Real.exp_pos _).le
theorem pow (h:Den b d) (e:ℕ):Den (e * b) (d ^ e):= by
  induction e with
  | zero => simpa using Den.one
  | succ e ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h
end Den
end
variable {L:ℕ}
public def M (p:Pace L):ℕ:= ⌊lam L ^ 20 * (p.N:ℝ)⌋₊
public abbrev Buffer (p:Pace L):= Fin (M p)
public abbrev StageClock (L:ℕ) (Y:Type):= Clock (Samples L) (Cells L) Y
public def aMask (p:Pace L) (Y:Type):StageClock L Y where
  scalar i:= p.D i - 1
  total i:= slowLen p i + m L * p.D i
public def cMask (p:Pace L) (Y:Type):StageClock L Y where
  scalar i:= Dplus p i - 1
  total i:= slowLen p i + 3 * m L * p.D i
public def added (p:Pace L) (i:Samples L):ℕ:= ⌊lam L ^ 4 * (p.D i:ℝ)⌋₊
public def gateBudget (p:Pace L):ℝ:= lam L ^ 6 * (p.N:ℝ)
public def gateError (p:Pace L):ℝ:= Real.exp (-((m L:ℝ) ^ 30 * p.N))
public abbrev Poly (L:ℕ):= MvPolynomial (Vars L) ℂ
public abbrev ArithPoly (L:ℕ):= MvPolynomial (Vars L) qbar
public abbrev StageGauge (L:ℕ) (Y:Type) [Fintype Y] [DecidableEq Y] :=
  Clock.Gauge (Samples L) (Cells L) Y (Poly L)
section
variable {Y:Type} [Fintype Y] [DecidableEq Y]
public structure GaugeBound (p:Pace L) (k:StageClock L Y) (G:StageGauge L Y):Prop where
  norm_g:‖G.g k‖ ≤ Real.exp p.light
  norm_back:‖G.back k‖ ≤ Real.exp p.light
  deg_g:∀ i j,(G.g k i j).totalDegree ≤ p.N
  deg_back:∀ i j,(G.back k i j).totalDegree ≤ p.N
end
public abbrev Jump (L s:ℕ) (n:Type) :=
  Cells L→ n→ ↥(Set.Icc (-(K L s:ℤ)) (K L s:ℤ))
open MvPolynomial in
public def vector {n Y:Type} [Fintype n] (e:n ↪ Lane L) (T:Matrix n n ℂ)
    {s:ℕ} (z:Jump L s n) :
    Clock.Alphabet (Samples L) (Cells L) Y→ Poly L
  | (.inl c,i) => ∑ j,((z c j).val:Poly L) * ∑ l,C (T j l) * X (e l,i)
  | (.inr _,_) => 0
public structure Tiles where
  P:Type
  D:Type
  Start:Type
  [finP:Fintype P]
  [finD:Fintype D]
  [finStart:Fintype Start]
  [decP:DecidableEq P]
  [decD:DecidableEq D]
  [neD:Nonempty D]
  [neStart:Nonempty Start]
  start:Start ↪ P
  score:P→ ℂ
  inj:Function.Injective (score ∘ start)
namespace Tiles
public instance (z:Tiles):Fintype z.P:= z.finP
public instance (z:Tiles):Fintype z.D:= z.finD
public instance (z:Tiles):Fintype z.Start:= z.finStart
public instance (z:Tiles):DecidableEq z.P:= z.decP
public instance (z:Tiles):DecidableEq z.D:= z.decD
public instance (z:Tiles):Nonempty z.D:= z.neD
public instance (z:Tiles):Nonempty z.Start:= z.neStart
variable (t:Tiles)
public instance:Nonempty t.P:= Nonempty.map t.start inferInstance
public structure Good (L:ℕ):Prop where
  payload:Fintype.card t.P ≤ 2 ^ H L
  coarse:Fintype.card t.D ≤ 2 ^ (m L * L ^ 40)
  full:(Fintype.card t.P:ℝ) ≤ (Fintype.card t.Start:ℝ) * (1 + lam L ^ 50)
public abbrev Pos:= t.P × t.D
public abbrev Track:= t.D × t.P
variable (p:Pace L)
public abbrev Head:= t.P × Buffer p
public abbrev Slot:= t.Head p × t.Track
public abbrev GateIdx (Y:Type):= (aMask p Y).Idx × t.Slot p
variable {p} in
public def pos (x:t.Slot p):t.Pos:= (x.1.1,x.2.1)
public def swap:Equiv.Perm (t.Slot p) where
  toFun x:= ((x.2.2,x.1.2),x.2.1,x.1.1)
  invFun x:= ((x.2.2,x.1.2),x.2.1,x.1.1)
public def swapMat (R:Type*) [Zero R] [One R]:Matrix (t.Slot p) (t.Slot p) R :=
  (1:Matrix (t.Slot p) (t.Slot p) R).submatrix id (t.swap p)
theorem swapMat_apply (R:Type*) [Zero R] [One R] (x y) :
    t.swapMat p R x y = if x = t.swap p y then 1 else 0 :=
  Matrix.one_apply
end Tiles
variable {n τ:Type} [Fintype n]
section
variable (t:Tiles) (p:Pace L) {Y:Type} [Fintype Y] [DecidableEq Y]
public def gauged (G:t.Pos→ StageGauge L Y)
    (X:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) :
    Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L) :=
  Matrix.blockDiagonal (fun x ↦ (G (t.pos x)).g _) *
  X *
  Matrix.blockDiagonal (fun x ↦ (G (t.pos x)).back _)
public def ideal (G:t.Pos→ StageGauge L Y) (X:Matrix (t.Slot p) (t.Slot p) ℂ) :
    Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L) :=
  gauged t p G (1 ⊗ₖ X.map MvPolynomial.C)
public def Displaces (G:t.Pos→ StageGauge L Y) (x x':t.Pos)
    (e:n ↪ Lane L) (T:Matrix n n ℂ) {s:ℕ} (z:Jump L s n):Prop :=
  (G x).g (aMask p Y) = (G x').g (aMask p Y) * (aMask p Y).shift (vector e T z)
variable {t} (e:n ↪ Lane L) (s:ℕ)
public def LowExchange (lo:Matrix n n ℂ) (move:Jump L s n→ t.Start→ t.P)
    (target:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)):Prop :=
  ∃ (G:t.Pos→ StageGauge L Y),∃ F B,
    (∀ z a d,∃ z':Jump L (s + 1) n,
      Displaces t p G (t.start a,d) (move z a,d) e lo z') ∧
    (∀ i j,Clock.Filtered (added p) (cut F i j)) ∧
    Factors (Real.exp (-100 * (R L:ℝ)) * Fintype.card (t.GateIdx p Y)) B ∧
    ‖target - (gauged t p G F + B)‖ ≤ gateError p
variable (t Y)
public structure Exchange (hi:Matrix n n ℂ) where
  G:t.Pos→ StageGauge L Y
  move:Jump L s n→ t.Start→ t.P
  X:Matrix (t.Slot p) (t.Slot p) ℂ
  gate:Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)
  boundsA x:GaugeBound p (aMask p Y) (G x)
  boundsC x:GaugeBound p (cMask p Y) (G x)
  score_move z:∃ c:ℂ,∀ a,t.score (move z a) = t.score (t.start a) + c
  displaces z a d:Displaces t p G (t.start a,d) (move z a,d) e hi z
  fault:‖X - t.swapMat p ℂ‖ ≤ Real.exp (-(M p:ℝ))
  height:GateHeight (gateBudget p) gate
  high:‖gate.map (MvPolynomial.map (algebraMap qbar ℂ)) - ideal t p G X‖ ≤ gateError p
variable {t p Y e s}
public def Exchange.Low {hi:Matrix n n ℂ} (E:Exchange t p Y e s hi)
    (views:(qbar →+* ℂ)→ τ→ Prop) (lo:τ→ Matrix n n ℂ):Prop :=
  ∀ σ v,views σ v →
    LowExchange p e s (lo v) E.move (E.gate.map (MvPolynomial.map σ))
end
open Filter
public def AdmitsSwap (Y:Type) [Fintype Y] [DecidableEq Y]
    (views:(qbar →+* ℂ)→ τ→ Prop) (hi:Matrix n n ℂ) (lo:τ→ Matrix n n ℂ):Prop :=
  ∀ᶠ L in atTop,∀ s < depth L,
    ∃ t:Tiles,t.Good L ∧
      ∀ᶠ p in fast L,∀ e:n ↪ Lane L,
        ∃ E:Exchange t p Y e s hi,E.Low views lo
end Bridge
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Seed.ShapePrice
section
section
noncomputable section
namespace OAT.CurvePeriods.Shape
open OAT.Tensor (bits Plane Layout TP IsTarget)
public def angleBudget (L:ℕ):= min (Pace.bend L) 1
theorem angleBudget_nonneg (L:ℕ):0 ≤ angleBudget L:= by
  unfold angleBudget Pace.bend
  positivity
theorem angleBudget_le (L:ℕ):angleBudget L ≤ 1 :=
  min_le_right ..
public def point (x y:ℝ):Plane:= WithLp.toLp 2 ![x,y]
private theorem dist_sq_point (x y x' y':ℝ) :
    dist (point x y) (point x' y') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2:= by
  rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_two]
  simp [point,Real.dist_eq]
public def aX (L:ℕ):= (401 - (21 - angleBudget L)^2) / 40
public def siteA (L:ℕ):Plane :=
  point (aX L) (Real.sqrt (1 - aX L ^ 2))
public def siteW:Plane:= point (-20) 0
public def siteB:Plane:= point 0 0
public def siteC:Plane:= point 20 0
theorem dist_WB:dist siteW siteB = 20:= by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW,siteB,dist_sq_point]
  norm_num
theorem dist_BC:dist siteB siteC = 20:= by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteB,siteC,dist_sq_point]
  norm_num
theorem dist_WC:dist siteW siteC = 40:= by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW,siteC,dist_sq_point]
  norm_num
section
variable (L:ℕ)
private theorem aX_sq:0 ≤ 1 - aX L ^ 2:= by
  have lo:-1 ≤ aX L:= by
    unfold aX
    nlinarith [angleBudget_nonneg L,angleBudget_le L]
  have hi:aX L ≤ 1:= by
    unfold aX
    nlinarith [angleBudget_nonneg L,angleBudget_le L]
  nlinarith
private theorem dist_sq_A (x:ℝ) :
    dist (siteA L) (point x 0) ^ 2 = x^2 - 2*x*aX L + 1:= by
  rw [siteA,dist_sq_point,sub_zero,Real.sq_sqrt (aX_sq L)]
  ring
theorem dist_AB:dist (siteA L) siteB = 1:= by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [siteB,dist_sq_A]
  ring
theorem dist_AC:dist (siteA L) siteC = 21 - angleBudget L:= by
  apply (sq_eq_sq₀ dist_nonneg (by linarith [angleBudget_le L])).mp
  rw [siteC,dist_sq_A,aX]
  ring
theorem dist_WA_le:dist siteW (siteA L) ≤ 19 + 1.11 * Pace.bend L:= by
  have hg:= angleBudget_nonneg L
  calc dist siteW (siteA L)
    _ ≤ 19 + 1.11 * angleBudget L:= by
      apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_comm,siteW,dist_sq_A,aX]
      linarith [sq_nonneg (angleBudget L)]
    _ ≤ _:= by
      have gle:angleBudget L ≤ Pace.bend L:= min_le_left ..
      linarith
end
variable {X Y Z X' Y':Shape} {I:Type}
public def Deg (T:X.Idx→ ℂ) (U:Y.Idx→ ℂ):Prop :=
  U ∈ closure {U' | Res T U'}
variable {T:X.Idx→ ℂ} {U:Y.Idx→ ℂ} {V:Z.Idx→ ℂ}
theorem Res.deg (h:Res T U):Deg T U :=
  subset_closure h
theorem deg_refl (T:X.Idx→ ℂ):Deg T T :=
  (res_refl T).deg
theorem continuous_act (p:X.Local Y ℂ):Continuous (act p):= by
  unfold act
  fun_prop
theorem Deg.trans (h:Deg T U) (k:Deg U V):Deg T V:= by
  refine closure_minimal ?_ isClosed_closure k
  rintro _ ⟨q,rfl⟩
  exact map_mem_closure (continuous_act q) h (fun _ h' => Res.trans h' ⟨q,rfl⟩)
theorem Deg.prod {T':X'.Idx→ ℂ} {U':Y'.Idx→ ℂ}
    (h:Deg T T') (k:Deg U U'):Deg (tmul T U) (tmul T' U'):= by
  have mem:(T',U') ∈ closure ({A | Res T A} ×ˢ {B | Res U B}):= by
    rw [closure_prod_eq]
    exact ⟨h,k⟩
  refine map_mem_closure (f:= fun x => tmul x.1 x.2) ?_ mem ?_
  · unfold tmul
    fun_prop
  · intro p hp
    exact Res.prod (T':= p.1) (U':= p.2) hp.1 hp.2
variable [Fintype I] [DecidableEq I] {D D':I→ Shape}
theorem deg_pi {t:∀ i,(D i).Idx→ ℂ} {t':∀ i,(D' i).Idx→ ℂ}
    (h:∀ i,Deg (t i) (t' i)):Deg (tpi t) (tpi t'):= by
  have mem:t' ∈ closure (Set.univ.pi fun i => {x | Res (t i) x}):= by
    rw [closure_pi_set]
    exact fun i _ => h i
  refine map_mem_closure (f:= tpi) ?_ mem (t:= {x | Res (tpi t) x})
    (fun _ hw => res_pi fun i => hw i (Set.mem_univ i))
  unfold tpi
  fun_prop
public def layout (L:ℕ) (X:Shape):Layout Plane X.Idx :=
  (Layout.atom siteW X.W).prod <| (Layout.atom (siteA L) X.A).prod <|
    (Layout.atom siteB X.B).prod (Layout.atom siteC X.C)
public def Price (L:ℕ) (T:X.Idx→ ℂ) (cost:ℝ):Prop :=
  TP (layout L X) T cost
public def gather (X:Shape):ℝ :=
  20 * bits X.W + bits X.A + 20 * bits X.C
public structure Passive (L:ℕ) (T:X.Idx→ ℂ) (size cost:ℝ):Prop where
  card:(Fintype.card X.Idx:ℝ) ≤ Real.exp size
  norm (x):‖T x‖ ≤ Real.exp size
  integer (x):T x ∈ (⊥:Subring ℂ)
  price:Price L T cost
public def Starts (L:ℕ) (T:X.Idx→ ℂ) (size loss:ℝ):Prop :=
  ∃ (K:Shape) (cat:K.Idx→ ℂ) (c:ℝ),Passive L cat size c ∧
  ∃ (Y:Shape) (U:Y.Idx→ ℂ),
    (Fintype.card Y.Idx:ℝ) ≤ Real.exp size ∧
    IsTarget (layout L Y) U Y.gather ∧
    X.gather + c - loss ≤ Y.gather ∧
    Deg (tmul T cat) U
theorem layout_rel (L:ℕ) (X:Shape) (s:Plane) (x y:X.Idx) :
    (layout L X).rel s x y ↔
      (s = siteW→ x.1 = y.1) ∧
      (s = siteA L→ x.2.1 = y.2.1) ∧
      (s = siteB→ x.2.2.1 = y.2.2.1) ∧
      (s = siteC→ x.2.2.2 = y.2.2.2) :=
  Iff.rfl
theorem supp_layout (L:ℕ) (X:Shape) :
    (layout L X).supp ⊆ {siteW,siteA L,siteB,siteC}:= by
  rintro s ⟨x,y,h⟩
  by_contra hn
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hn
  exact h (by simp [layout_rel,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2])
theorem layout_split (L:ℕ) (X Y:Shape) (s:Plane) (x y:(X.prod Y).Idx) :
    (layout L (X.prod Y)).rel s x y ↔
      ((layout L X).prod (layout L Y)).rel s (split X Y x) (split X Y y):= by
  simp only [Layout.rel_prod,layout_rel,split,Equiv.coe_fn_mk]
  simp only [Prod.ext_iff,forall_and]
  apply iff_of_eq
  ac_rfl
theorem layout_splitPi (L:ℕ) (D:I→ Shape) (s:Plane) (x y:(pi D).Idx) :
    (layout L (pi D)).rel s x y ↔
      (Layout.pi fun i => layout L (D i)).rel s (splitPi D x) (splitPi D y):= by
  simp only [Layout.rel_pi,layout_rel,splitPi,Equiv.coe_fn_mk,forall_and]
  simp only [funext_iff]
  exact and_congr forall_comm (and_congr forall_comm (and_congr forall_comm forall_comm))
section
variable (WA WB AB BC:Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]
public abbrev mesh:Shape where
  W:= WA × WB
  A:= WA × AB
  B:= AB × WB × BC
  C:= BC
open Classical in
public def meshTensorOver (R:Type) [Zero R] [One R] (x:(mesh WA WB AB BC).Idx):R :=
  if x.1.1 = x.2.1.1 ∧ x.1.2 = x.2.2.1.2.1 ∧ x.2.1.2 = x.2.2.1.1 ∧ x.2.2.1.2.2 = x.2.2.2
    then 1 else 0
public def meshTensor:(mesh WA WB AB BC).Idx→ ℂ :=
  meshTensorOver WA WB AB BC ℂ
theorem map_meshTensorOver {R S:Type} [CommSemiring R] [CommSemiring S]
    (f:R →+* S) (x) :
    f (meshTensorOver WA WB AB BC R x) = meshTensorOver WA WB AB BC S x:= by
  simp [meshTensorOver,apply_ite f]
end
end OAT.CurvePeriods.Shape
end
end
end

-- CurvePeriods.Bridge.Spec
section
section
noncomputable section
namespace OAT.CurvePeriods.Bridge
open Filter Pace Seed Shape
variable {L:ℕ} {n τ:Type} [Fintype n]
section
variable (p:Pace L) (s:ℕ) (Y:Type) [Fintype Y] (b:Bundle)
public abbrev stockShape:Shape:= (scalarShape p s).prod (b.shape p Y)
public def stock:(stockShape p s Y b).Idx→ MvPolynomial (Vars L) ℂ :=
  tmul (scalar p s) (MvPolynomial.C ∘ b.tensor p Y)
public def regularCost:ℝ :=
  (b.shape p Y).gather + (L:ℝ) ^ 10
public def thinCost:ℝ :=
  (b.shape p Y).gather + (scalarShape p s).gather - R L
variable (e:n ↪ Lane L)
public def LowModel (T:Matrix n n ℂ)
    (X:(stockShape p s Y b).Idx→ MvPolynomial (Vars L) ℂ):Prop :=
  ∃ reg thin,X = reg + thin ∧
    (∃ (S:Shape) (f:S.Idx→ ℂ),Passive L f p.light (regularCost p Y b) ∧
      Res (tmul (pump e (fun _ ↦ T) ∘ scalar p (s + 1)) (MvPolynomial.C ∘ f)) reg) ∧
    (∃ (S:Shape) (f:S.Idx→ ℂ),Passive L f p.light (thinCost p s Y b) ∧
      Res (MvPolynomial.C ∘ f) thin)
public def BridgeStep (views:(qbar →+* ℂ)→ τ→ Prop)
    (hi:Matrix n n ℂ) (lo:τ→ Matrix n n ℂ):Prop :=
  Boost.Deform views (fun v ↦ LowModel p s Y b e (lo v))
    (lam L ^ 4 * p.N) ((m L:ℝ) ^ 20 * p.N)
    (pump e (fun _ ↦ hi) ∘ stock p s Y b)
end
public def AdmitsBridge (Y:Type) [Fintype Y] (views:(qbar →+* ℂ)→ τ→ Prop)
    (hi:Matrix n n ℂ) (lo:τ→ Matrix n n ℂ):Prop :=
  ∀ᶠ L in atTop,∀ᶠ p in fast L,∀ s < depth L,
    ∃ b:Bundle,b.Small p ∧
      ∀ e:n ↪ Lane L,BridgeStep p s Y b e views hi lo
public def SwapToBridge:Prop :=
  ∀ {n τ Y:Type} [Fintype n] [Fintype Y] [DecidableEq Y]
    {views:(qbar →+* ℂ)→ τ→ Prop} {hi:Matrix n n ℂ} {lo:τ→ Matrix n n ℂ},
    AdmitsSwap Y views hi lo→ AdmitsBridge Y views hi lo
end OAT.CurvePeriods.Bridge
end
end
end

-- CurvePeriods.Jets.Spec
section
section
namespace OAT.CurvePeriods
open OAT.Arith MvPolynomial
open Real (exp)
public class JetEstimate:Prop where
  detect {K:Type} [Field K] [NumberField K] {n:Type} [Fintype n] [DecidableEq n]
      {i:RootI K} {cmp:Comparison K n} {S:Marks K} (D:KeyData i cmp S)
      (H:ℕ) (hH:0 < H) :
    ∃ C:ℝ,0 < C ∧
    ∀ (m:ℕ) (δ:ℝ),0 < δ →
    ∃ c:ℝ,0 < c ∧ c ≤ 1 ∧ ∃ B:ℝ,1 ≤ B ∧
    ∀ (w:Fin m→ ℕ) (U:Fin m→ Matrix n n K),
      (∀ j,D.Sample (w j) (U j)) →
      (∀ j,B ≤ w j) →
      (∀ j k,j < k→ B * w j ≤ (w k:ℝ)) →
    ∀ {ℓ:Type} [Fintype ℓ] (e:n ↪ ℓ) (β:ℓ × Fin m →₀ ℕ) (G:ℝ),
      G = blockMass e w β →
      B ≤ G →
      (∀ j,B * w j ≤ G) →
    ∀ f:MvPolynomial (ℓ × Fin m) ℂ,
      coeff β f ≠ 0 →
      (∀ d,∃ z:ℤ,coeff d f = z) →
      (∀ d,‖coeff d f‖ ≤ exp (c * G)) →
    ∃ d,SameGrade e β d ∧ laneMass w d (e D.k) ≤ δ * G ∧
      exp (-C * G) ≤ ‖coeff d (pump e (fun j ↦ D.HighX H (U j)) f)‖
end OAT.CurvePeriods
end
end

-- CurvePeriods.Seed.Spec
section
section
noncomputable section
namespace OAT.CurvePeriods.Seed
open Filter Pace Shape
open scoped OAT.MvPolynomialNorm
variable {L:ℕ}
public structure Controlled (p:Pace L) {I:Type} (t:I→ MvPolynomial (Vars L) ℂ):Prop where
  norm (z):‖t z‖ ≤ Real.exp p.light
  integer (z):t z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range
  mass (z) (d):d ∈ (t z).support →
    ∑ l,∑ i,(p.w i:ℝ) * d (l,i) ≤ (m L:ℝ)^2 * p.N
public structure Works (p:Pace L) (d:Type) [Fintype d]:Prop where
  bundle (b:Bundle) (hb:b.Small p) :
    Passive L (b.tensor p d) p.light (b.shape p d).gather
  bundleStart (b:Bundle) (hb:b.Small p) :
    Starts L (b.tensor p d) p.light ((L:ℝ)^10)
  card (s:ℕ) (hs:s ≤ depth L) :
    (Fintype.card (scalarShape p s).Idx:ℝ) ≤ Real.exp p.light
  controlled (s:ℕ) (hs:s ≤ depth L) :
    Controlled p (scalar p s)
  scalarStart :
    ∃ x,Starts L (MvPolynomial.eval x ∘ scalar p 0) p.light (0.60 * R L)
  finish (s:ℕ) (hs:s ≤ depth L) (heavy:Finset (Lane L)) (hh:heavy.card ≤ L^3) :
    ∃ trim:(scalarShape p s).Idx→ MvPolynomial (Vars L) ℂ,Controlled p trim ∧
      (∀ z β,β ∈ (scalar p s z - trim z).support →
        lam L * p.N ≤ ∑ l ∈ heavyᶜ,∑ i,(p.w i:ℝ) * β (l,i)) ∧
      (∀ x,Price L (MvPolynomial.eval x ∘ trim)
        ((scalarShape p s).gather - 0.85 * R L))
public class Results:Prop where
  works (d:Type) [Fintype d] :
    ∀ᶠ L:ℕ in atTop,∀ᶠ p in fast L,Works p d
theorem scalarShape_gather (p:Pace L) (s:ℕ) :
    (scalarShape p s).gather = (scalarShape p 0).gather :=
  rfl
theorem eval_scalar (p:Pace L) (s:ℕ) (x:Vars L→ ℂ) (z) :
    MvPolynomial.eval x (scalar p s z) = scalarAt p s x z:= by
  rw [scalar,map_scalarAt]
  simp [Function.comp_def]
end OAT.CurvePeriods.Seed
end
end
end

-- Curves.Basic
section
section
namespace OAT.Curves
public abbrev U (S:Finset ℂ):Set ℂ:= (S:Set ℂ)ᶜ
@[simp] lemma mem_U {S:Finset ℂ} {z:ℂ}:z ∈ U S ↔ z ∉ S:= Iff.rfl
lemma isOpen_U (S:Finset ℂ):IsOpen (U S):= S.finite_toSet.isClosed.isOpen_compl
public abbrev πpath {X:Type*} [TopologicalSpace X]:= (Path.Homotopic.Quotient (X:= X))
end OAT.Curves
end
end

-- Groups.Group.Relations
section
noncomputable section
namespace OAT.Groups
open Matrix MvPolynomial
variable {n:Type*} [DecidableEq n] [Fintype n]
variable {R S:Type*} [CommRing R] [CommRing S]
public def glEntries (g:GL n R):Bool × n × n→ R
  | (false,i,j) => g.val i j
  | (true,i,j) => (g⁻¹).val i j
@[simp] lemma glEntries_false (g:GL n R) (i j:n):glEntries g (false,i,j) = g.val i j:= rfl
@[simp] lemma glEntries_true (g:GL n R) (i j:n) :
    glEntries g (true,i,j) = (g⁻¹).val i j:= rfl
lemma glEntries_map (φ:R →+* S) (g:GL n R) :
    glEntries (GeneralLinearGroup.map φ g) = φ ∘ glEntries g:= by
  funext ⟨b,i,j⟩
  cases b <;> rfl
lemma aeval_glEntries_map {K:Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ:R →ₐ[K] S) (g:GL n R) (p:MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p):= by
  rw [glEntries_map,comp_aeval_apply]
  rfl
lemma aeval_glEntries_map_int (φ:R →+* S) (g:GL n R)
    (p:MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p
public def GLRelations (K:Type*) [CommRing K] [Algebra K ℂ] (s:Set (GL n ℂ)) :
    Ideal (MvPolynomial (Bool × n × n) K) where
  carrier:= {p | ∀ g ∈ s,aeval (glEntries g) p = 0}
  add_mem' ha hb g hg:= by rw [_root_.map_add,ha g hg,hb g hg,add_zero]
  zero_mem' g _:= _root_.map_zero _
  smul_mem' p _ h g hg:= by rw [smul_eq_mul,_root_.map_mul,h g hg,mul_zero]
lemma mem_GLRelations {K:Type*} [CommRing K] [Algebra K ℂ] {s:Set (GL n ℂ)}
    {p:MvPolynomial (Bool × n × n) K} :
    p ∈ GLRelations K s ↔ ∀ g ∈ s,aeval (glEntries g) p = 0:= .rfl
lemma comap_GLRelations (K L:Type*) [CommRing K] [CommRing L]
    [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (s:Set (GL n ℂ)) :
    (GLRelations L s).comap (MvPolynomial.map (algebraMap K L)) = GLRelations K s:= by
  ext p
  simp only [Ideal.mem_comap,mem_GLRelations,aeval_def,eval₂_map,
    IsScalarTower.algebraMap_eq K L ℂ]
public def IsModelPoint (s:Set (GL n ℂ)) (x:GL n R):Prop :=
  ∀ p ∈ GLRelations ℤ s,aeval (glEntries x) p = 0
lemma isModelPoint_of_mem {s:Set (GL n ℂ)} {x:GL n ℂ} (hx:x ∈ s) :
    IsModelPoint s x :=
  fun _ hp => mem_GLRelations.mp hp x hx
lemma IsModelPoint.map {s:Set (GL n ℂ)} {x:GL n R} (hx:IsModelPoint s x) (f:R →+* S) :
    IsModelPoint s (GeneralLinearGroup.map f x):= by
  intro p hp
  rw [aeval_glEntries_map_int,hx p hp,_root_.map_zero]
lemma IsModelPoint.of_map {s:Set (GL n ℂ)} {x:GL n R} (f:R →+* S) (hf:Function.Injective f)
    (hx:IsModelPoint s (GeneralLinearGroup.map f x)):IsModelPoint s x:= by
  intro p hp
  apply hf
  rw [← aeval_glEntries_map_int,hx p hp,_root_.map_zero]
section
variable (n R)
public def glVars (b:Bool):Matrix n n (MvPolynomial (Bool × n × n) R) :=
  of fun i j => X (b,i,j)
variable {n} [Algebra R ℂ]
lemma glVars_mul_mem_GLRelations (s:Set (GL n ℂ)) (b:Bool) (i j:n) :
    (glVars n R b * glVars n R (!b) - 1) i j ∈ GLRelations R s:= by
  intro g _
  cases b
  · have h:= congrArg (fun x:Matrix n n ℂ => x i j) g.mul_inv
    simpa [mul_apply,glVars,one_apply,sub_eq_zero] using h
  · have h:= congrArg (fun x:Matrix n n ℂ => x i j) g.inv_mul
    simpa [mul_apply,glVars,one_apply,sub_eq_zero] using h
end
lemma isRadical_GLRelations [Algebra R ℂ] (s:Set (GL n ℂ)) :
    (GLRelations R s).IsRadical:= by
  rintro p ⟨k,h⟩ g hg
  specialize h g hg
  rw [_root_.map_pow] at h
  by_contra h'
  exact pow_ne_zero _ h' h
end OAT.Groups
end
end

-- Shared.JetMat
section
section
noncomputable section
namespace OAT
open scoped Kronecker
variable {α β γ R S:Type*}
section jetMat
open PowerSeries
variable [Semiring R]
public def jetMat (n:ℕ) (f:Matrix α β R⟦X⟧):Matrix (α × Fin n) (β × Fin n) R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j.1 * X ^ (j.2:ℕ)))
variable (n:ℕ) (f:Matrix α β R⟦X⟧)
theorem jetMat_apply (i j):jetMat n f i j =
    if (j.2:ℕ) ≤ i.2 then coeff ((i.2:ℕ) - j.2) (f i.1 j.1) else 0 :=
  coeff_mul_X_pow' ..
theorem jetMat_apply' (i j) :
    jetMat n f i j = coeff i.2 (f i.1 j.1 * X ^ (j.2:ℕ)):= rfl
@[simp] theorem jetMat_zero:jetMat n (0:Matrix α β R⟦X⟧) = 0:= by
  ext
  simp [jetMat]
theorem jetMat_add (g):jetMat n (f + g) = jetMat n f + jetMat n g:= by
  ext
  simp [jetMat,add_mul]
theorem jetMat_map [Semiring S] (φ:R →+* S) :
    jetMat n (f.map (PowerSeries.map φ)) = (jetMat n f).map φ:= by
  ext
  simp [jetMat_apply,apply_ite φ]
theorem jetMat_C (g:Matrix α β R) :
    jetMat n (g.map PowerSeries.C) = g ⊗ₖ 1:= by
  ext
  simp [jetMat,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,Matrix.one_apply,
    Fin.ext_iff]
@[simp] theorem jetMat_one [DecidableEq α] :
    jetMat n (1:Matrix α α R⟦X⟧) = 1:= by
  simpa [Matrix.one_kronecker_one] using jetMat_C n (1:Matrix α α R)
theorem coeff_mul_jet (i:Fin n) (p q:R⟦X⟧) :
    coeff i (p * q) =
      ∑ j:Fin n,coeff i (p * X ^ (j:ℕ)) * coeff j q:= by
  rw [coeff_mul,← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff i (p * X ^ j) * coeff j q)]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono i.isLt) ?_ ?_
  · intro j hj
    have hij:¬ j ≤ i.val:= by simpa using (Finset.mem_sdiff.mp hj).2
    rw [coeff_mul_X_pow',if_neg hij,zero_mul]
  · intro j hj
    rw [coeff_mul_X_pow',if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl
theorem jetMat_mul [Fintype β] (g:Matrix β γ R⟦X⟧) :
    jetMat n (f * g) = jetMat n f * jetMat n g:= by
  ext
  simp only [jetMat_apply',Matrix.mul_apply,Finset.sum_mul,map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,coeff_mul_jet n]
public def jetCols (n:ℕ) (f:Matrix α β R⟦X⟧):Matrix (α × Fin n) β R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j))
@[simp] theorem jetCols_apply (i j) :
    jetCols n f i j = coeff i.2 (f i.1 j):= rfl
theorem jetCols_mul [Fintype β] (g:Matrix β γ R⟦X⟧) :
    jetCols n (f * g) = jetMat n f * jetCols n g:= by
  ext
  simp only [jetCols_apply,jetMat_apply',Matrix.mul_apply,map_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => coeff_mul_jet ..
theorem jetMat_submatrix {ι κ:Type*} (a:ι→ α) (b:κ→ β) :
    jetMat n (f.submatrix a b) =
      (jetMat n f).submatrix (Prod.map a id) (Prod.map b id):= rfl
theorem jetMat_eq_of_coeff_eq (g)
    (h:∀ i j,∀ k < n,coeff k (f i j) = coeff k (g i j)) :
    jetMat n f = jetMat n g:= by
  ext i j
  rw [jetMat_apply,jetMat_apply,h _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)]
theorem jetMat_submatrix_of_le {m:ℕ} (h:n ≤ m) :
    (jetMat m f).submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h)) =
      jetMat n f:= rfl
end jetMat
section translateMat
variable [CommSemiring R]
open Polynomial
public def translateMat (m n:ℕ) (a:R):Matrix (Fin m) (Fin n) R :=
  Matrix.of (fun i j => (taylor a (X ^ (j:ℕ))).coeff i)
variable (m n:ℕ) (a:R)
theorem translateMat_apply (i j) :
    translateMat m n a i j = j.val.choose i.val * a ^ (j.val - i.val):= by
  rw [translateMat,Matrix.of_apply,taylor_coeff,← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial,eval_monomial,mul_one]
theorem translateMat_zero_apply (i j) :
    translateMat m n (0:R) i j = if i.val = j.val then 1 else 0:= by
  simp [translateMat,coeff_X_pow]
@[simp] theorem translateMat_zero:translateMat m m (0:R) = 1:= by
  ext
  simp [translateMat_zero_apply,Matrix.one_apply,Fin.ext_iff]
theorem translateMat_map [CommSemiring S] (φ:R →+* S) :
    translateMat m n (φ a) = (translateMat m n a).map φ:= by
  ext
  simp [translateMat_apply]
theorem coeff_taylor_eq_sum_translateMat (p:R[X]) (hp:p.natDegree < n) (i:Fin m) :
    (taylor a p).coeff i = ∑ j,translateMat m n a i j * p.coeff j.val:= by
  have H:= p.as_sum_range_C_mul_X_pow' hp
  rw [← Fin.sum_univ_eq_sum_range] at H
  conv_lhs => rw [H,map_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_mul,taylor_C,coeff_C_mul,mul_comm]
  rfl
theorem translateMat_mul {ℓ m n:ℕ} (h:n ≤ m) (a b:R) :
    translateMat ℓ m a * translateMat m n b = translateMat ℓ n (a + b):= by
  ext i j
  symm
  rw [Matrix.mul_apply]
  rw [translateMat,Matrix.of_apply,← taylor_taylor]
  rw [coeff_taylor_eq_sum_translateMat ℓ m]
  · rfl
  · rw [natDegree_taylor]
    exact (natDegree_X_pow_le j.val).trans_lt (j.isLt.trans_le h)
theorem translateMat_zero_mul {ℓ m n:ℕ} (h:ℓ ≤ m) (a:R) :
    translateMat ℓ m (0:R) * translateMat m n a = translateMat ℓ n a:= by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.castLE h i)]
  · rw [translateMat_zero_apply,if_pos (by rfl),one_mul]
    rfl
  · intro k _ hk
    rw [translateMat_zero_apply,if_neg (fun h => hk (Fin.ext h.symm)),zero_mul]
  · simp
end translateMat
end OAT
end
end
end

-- Shared.Matrix.BlockUnitriangular
section
section
namespace Matrix
variable {m n α β R S:Type*}
public def BlockStrictTriangular [Zero R] [Preorder α] (M:Matrix m m R) (b:m→ α):Prop :=
  ∀ ⦃i j⦄,¬ b i < b j→ M i j = 0
public def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M:Matrix m m R) (b:m→ α):Prop :=
  ∀ ⦃i j⦄,¬ b i < b j→ M i j = (1:Matrix m m R) i j
section Depth
variable [Preorder α]
open scoped Classical in
public noncomputable def blockDepth [Fintype m] (b:m→ α) (i:m):ℕ :=
  Finset.card {j | b j < b i}
theorem blockDepth_lt_card [Fintype m] (b:m→ α) (i:m):blockDepth b i < Fintype.card m:= by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _,fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
theorem blockDepth_lt [Fintype m] {b:m→ α} {i j:m} (h:b i < b j) :
    blockDepth b i < blockDepth b j:= by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_,fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2
end Depth
section Strict
variable {b:m→ α} {M N:Matrix m m R} {i j:m}
theorem blockStrictTriangular_zero [Preorder α] [Zero R] :
    BlockStrictTriangular (0:Matrix m m R) b:= fun _ _ _ => rfl
namespace BlockStrictTriangular
section
variable [Preorder α] [Zero R]
theorem lt (h:M.BlockStrictTriangular b) (hij:M i j ≠ 0):b i < b j :=
  of_not_not fun hb => hij (h hb)
theorem blockTriangular (h:M.BlockStrictTriangular b):M.BlockTriangular b :=
  fun _ _ hij => h hij.not_gt
theorem mono [Preorder β] {c:m→ β} (h:M.BlockStrictTriangular b)
    (hc:∀ ⦃i j⦄,b i < b j→ c i < c j):M.BlockStrictTriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h:M.BlockStrictTriangular b) :
    M.transpose.BlockStrictTriangular (OrderDual.toDual ∘ b):= fun _ _ hij => h hij
protected theorem submatrix (h:M.BlockStrictTriangular b) (f:n→ m) :
    (M.submatrix f f).BlockStrictTriangular (b ∘ f):= fun _ _ hij => h hij
protected theorem map [Zero S] {F:Type*} [FunLike F R S] [ZeroHomClass F R S]
    (h:M.BlockStrictTriangular b) (f:F):(M.map f).BlockStrictTriangular b :=
  fun _ _ hij => by rw [map_apply,h hij,map_zero]
protected theorem smul [SMulZeroClass S R] (h:M.BlockStrictTriangular b) (a:S) :
    (a • M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [smul_apply,h hij,smul_zero]
end
protected theorem add [Preorder α] [AddZeroClass R] (h:M.BlockStrictTriangular b)
    (k:N.BlockStrictTriangular b):(M + N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [add_apply,h hij,k hij,add_zero]
protected theorem neg [Preorder α] [NegZeroClass R] (h:M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply,h hij,neg_zero]
protected theorem sub [Preorder α] [SubNegZeroMonoid R] (h:M.BlockStrictTriangular b)
    (k:N.BlockStrictTriangular b):(M - N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [sub_apply,h hij,k hij,sub_eq_add_neg,neg_zero,add_zero]
protected theorem sum {ι:Type*} [Preorder α] [AddCommMonoid R] {s:Finset ι}
    {f:ι→ Matrix m m R} (h:∀ i ∈ s,(f i).BlockStrictTriangular b) :
    (∑ i ∈ s,f i).BlockStrictTriangular b:= by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij
section
variable [Fintype m] [NonUnitalNonAssocSemiring R]
theorem mul_of_le [Preorder α] (h:M.BlockStrictTriangular b)
    (k:∀ ⦃i j⦄,N i j ≠ 0→ b i ≤ b j) :
    (M * N).BlockStrictTriangular b:= by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))
protected theorem mul [Preorder α] (h:M.BlockStrictTriangular b)
    (k:N.BlockStrictTriangular b):(M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le
theorem mul_blockTriangular [LinearOrder α] (h:M.BlockStrictTriangular b)
    (k:N.BlockTriangular b):(M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => le_of_not_gt fun hij => hn (k hij)
theorem blockTriangular_mul [LinearOrder α] (h:N.BlockStrictTriangular b)
    (k:M.BlockTriangular b):(M * N).BlockStrictTriangular b:= by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  have hm:b i ≤ b l:= le_of_not_gt fun hi => left_ne_zero_of_mul hne (k hi)
  exact hij (hm.trans_lt (h.lt (right_ne_zero_of_mul hne)))
end
variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]
protected theorem pow (h:M.BlockStrictTriangular b) (k:ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b:= by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem depth_add_length_le {l:List (Matrix m m R)}
    (h:∀ M ∈ l,M.BlockStrictTriangular b) (hne:l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j:= by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl,_⟩:= hne
    simp
  | cons M l ih =>
    rw [List.prod_cons,mul_apply] at hne
    obtain ⟨k,_,hk⟩:= Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi:= blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj:= ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega
theorem prod_eq_zero {l:List (Matrix m m R)}
    (h:∀ M ∈ l,M.BlockStrictTriangular b) (hlen:Fintype.card m ≤ l.length):l.prod = 0:= by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))
theorem pow_card_eq_zero (h:M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0:= by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b:= b) (by simpa using fun _ => h) (by simp)
theorem isNilpotent (h:M.BlockStrictTriangular b):IsNilpotent M :=
  ⟨_,h.pow_card_eq_zero⟩
end BlockStrictTriangular
end Strict
section Unit
variable [DecidableEq m] [Preorder α] {b:m→ α} {M N:Matrix m m R} {i j:m}
theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1:Matrix m m R) b:= fun _ _ _ => rfl
theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b:= by
  simp only [BlockUnitriangular,BlockStrictTriangular,sub_apply,sub_eq_zero]
namespace BlockUnitriangular
theorem sub_one [AddGroup R] [One R] (h:M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b:= blockUnitriangular_iff.mp h
section
variable [Zero R] [One R]
protected theorem diag (h:M.BlockUnitriangular b) (i:m):M i i = 1:= by
  rw [h (lt_irrefl _),one_apply_eq]
theorem eq_zero (h:M.BlockUnitriangular b) (hne:i ≠ j) (hij:¬ b i < b j):M i j = 0:= by
  rw [h hij,one_apply_ne hne]
theorem lt (h:M.BlockUnitriangular b) (hne:i ≠ j) (hij:M i j ≠ 0):b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)
theorem le (h:M.BlockUnitriangular b) (hij:M i j ≠ 0):b i ≤ b j:= by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le
theorem mk (hd:∀ i,M i i = 1) (hlt:∀ ⦃i j⦄,i ≠ j→ M i j ≠ 0→ b i < b j) :
    M.BlockUnitriangular b:= by
  intro i j hij
  rw [one_apply]
  split_ifs with hij'
  · subst j; exact hd _
  · exact of_not_not fun h => hij (hlt hij' h)
theorem blockTriangular (h:M.BlockUnitriangular b):M.BlockTriangular b :=
  fun _ _ hij => h.eq_zero (fun e => hij.ne' (congrArg b e)) hij.not_gt
theorem mono [Preorder β] {c:m→ β} (h:M.BlockUnitriangular b)
    (hc:∀ ⦃i j⦄,b i < b j→ c i < c j):M.BlockUnitriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h:M.BlockUnitriangular b) :
    M.transpose.BlockUnitriangular (OrderDual.toDual ∘ b) :=
  mk h.diag fun _ _ hne hij => h.lt hne.symm hij
protected theorem submatrix [DecidableEq n] (h:M.BlockUnitriangular b)
    {f:n→ m} (hf:Function.Injective f) :
    (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  mk (fun _ => h.diag _) fun _ _ hne hij => h.lt (hf.ne hne) hij
protected theorem map [Zero S] [One S] {F:Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h:M.BlockUnitriangular b) (f:F):(M.map f).BlockUnitriangular b:= by
  intro i j hij
  rw [map_apply,h hij,one_apply,one_apply]
  split <;> simp
protected theorem fromBlocks [DecidableEq n] {c:n→ α} {P:Matrix n n R}
    (h:M.BlockUnitriangular b) (k:P.BlockUnitriangular c) :
    (M.fromBlocks 0 0 P).BlockUnitriangular (Sum.elim b c):= by
  rintro (i|i) (j|j) hij <;> simp only [Sum.elim_inl,Sum.elim_inr] at hij
  · simp [h hij,one_apply]
  · simp
  · simp
  · simp [k hij,one_apply]
end
open scoped Kronecker in
protected theorem kronecker [DecidableEq n] [Preorder β] [MulZeroOneClass R]
    {c:n→ β} {P:Matrix n n R}
    (h:M.BlockUnitriangular b) (k:P.BlockUnitriangular c) :
    (M ⊗ₖ P).BlockUnitriangular (Prod.map b c):= by
  refine mk (by simp [kroneckerMap_apply,h.diag,k.diag]) ?_
  rintro ⟨i,j⟩ ⟨l,p⟩ hne hij
  have hM:M i l ≠ 0:= left_ne_zero_of_mul hij
  have hP:P j p ≠ 0:= right_ne_zero_of_mul hij
  refine lt_of_le_not_ge ⟨h.le hM,k.le hP⟩ fun hle => hne (Prod.ext ?_ ?_)
  · exact of_not_not fun hn => (h.lt hn hM).not_ge hle.1
  · exact of_not_not fun hn => (k.lt hn hP).not_ge hle.2
theorem add [AddZeroClass R] [One R] (h:M.BlockUnitriangular b)
    (k:N.BlockStrictTriangular b):(M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply,h hij,k hij,add_zero]
variable [Fintype m]
protected theorem mul [NonAssocSemiring R] (h:M.BlockUnitriangular b)
    (k:N.BlockUnitriangular b):(M * N).BlockUnitriangular b:= by
  intro i j hij
  rw [mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag,k hij,one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))
protected theorem pow [Semiring R] (h:M.BlockUnitriangular b) (k:ℕ) :
    (M ^ k).BlockUnitriangular b:= by
  induction k with
  | zero => rw [pow_zero]; exact blockUnitriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul h
protected theorem list_prod [Semiring R] {l:List (Matrix m m R)}
    (h:∀ M ∈ l,M.BlockUnitriangular b):l.prod.BlockUnitriangular b:= by
  induction l with
  | nil => exact blockUnitriangular_one
  | cons M l ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)
section
variable [Ring R]
theorem isUnit (h:M.BlockUnitriangular b):IsUnit M:= by
  simpa using h.sub_one.isNilpotent.isUnit_one_add
theorem left_inverse_eq (h:M.BlockUnitriangular b) (k:N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1),(1 - M) ^ i:= by
  have hw:(1 - M).BlockStrictTriangular b:= by simpa using h.sub_one.neg
  have he:= mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel,pow_succ,hw.pow_card_eq_zero,zero_mul,sub_zero] at he
  exact left_inv_eq_right_inv k he
theorem left_inverse (h:M.BlockUnitriangular b) (k:N * M = 1) :
    N.BlockUnitriangular b:= by
  have hw:(1 - M).BlockStrictTriangular b:= by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k,Finset.sum_range_succ',pow_zero,add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)
end
variable [CommRing R]
protected theorem det (h:M.BlockUnitriangular b):M.det = 1:= by
  have h':= h.mono (@blockDepth_lt _ _ _ _ b)
  rw [h'.blockTriangular.det]
  apply Finset.prod_eq_one
  intro a _
  have he:M.toSquareBlock (blockDepth b) a = 1:= by
    ext i j
    have hb:blockDepth b i = blockDepth b j:= i.prop.trans j.prop.symm
    change M i j = _
    simp only [h' (not_lt_of_ge hb.ge),one_apply,Subtype.val_inj]
  rw [he,det_one]
theorem inv_mul (h:M.BlockUnitriangular b):M⁻¹ * M = 1:= nonsing_inv_mul _ (by simp [h.det])
theorem mul_inv (h:M.BlockUnitriangular b):M * M⁻¹ = 1:= mul_nonsing_inv _ (by simp [h.det])
protected theorem inv (h:M.BlockUnitriangular b):M⁻¹.BlockUnitriangular b :=
  h.left_inverse h.inv_mul
protected theorem conj [LinearOrder β] {c:m→ β} (h:M.BlockUnitriangular c)
    (k:N.BlockTriangular c) (hu:IsUnit N) :
    (N * M * N⁻¹).BlockUnitriangular c:= by
  let:= hu.invertible
  have hinv:= blockTriangular_inv_of_blockTriangular k
  rw [blockUnitriangular_iff]
  simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,mul_inv_of_invertible] using
    (h.sub_one.blockTriangular_mul k).mul_blockTriangular hinv
end BlockUnitriangular
end Unit
end Matrix
end
end

-- Shared.TaylorSeries
section
section
noncomputable section
namespace OAT
open Filter PowerSeries Metric
open scoped Topology
public def taylorSeries (x:ℂ) (f:ℂ→ ℂ):PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial
variable {x:ℂ} {f g:ℂ→ ℂ} {ι:Type*}
lemma coeff_taylorSeries (x f) (n:ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..
@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x:= by
  rw [← coeff_zero_eq_constantCoeff,coeff_taylorSeries]
  simp
@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x:= by
  simp [coeff_taylorSeries]
lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n:ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f):= by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_congr (h:f =ᶠ[𝓝 x] g):taylorSeries x f = taylorSeries x g:= by
  ext
  rw [coeff_taylorSeries,coeff_taylorSeries,h.iteratedDeriv_eq]
@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c:= by
  ext n
  cases n <;> simp [coeff_taylorSeries,coeff_C,iteratedDeriv_const]
@[simp] lemma taylorSeries_zero (x):taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x):taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)
@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x:= by
  ext n
  rw [coeff_taylorSeries,iteratedDeriv_id,map_add,coeff_X,coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp
@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x:= taylorSeries_id x
lemma taylorSeries_smul (x) (c:ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f:= by
  ext
  simp [coeff_taylorSeries,iteratedDeriv_const_smul_field,mul_div_assoc]
lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f:= by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..
@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f:= by simpa using taylorSeries_smul x (-1) f
lemma taylorSeries_add (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g:= by
  ext
  simp only [coeff_taylorSeries,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,map_add,add_div]
lemma taylorSeries_sub (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g:= by
  rw [sub_eq_add_neg,sub_eq_add_neg,taylorSeries_add hf hg.neg,taylorSeries_neg]
@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X:= by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const,taylorSeries_id,
    taylorSeries_const,add_sub_cancel_right]
lemma taylorSeries_mul (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g:= by
  ext n
  rw [coeff_taylorSeries,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries,coeff_taylorSeries,Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_pow (hf:AnalyticAt ℂ f x) (n:ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n:= by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,taylorSeries_mul (hf.pow n) hf,ih,pow_succ]
lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f):= by
  ext n
  rw [coeff_taylorSeries,coeff_derivative,coeff_taylorSeries,iteratedDeriv_succ',
    Nat.factorial_succ,Nat.cast_mul,← Nat.cast_succ]
  field_simp
lemma taylorSeries_inv (hf:AnalyticAt ℂ f x) (hn:f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹:= by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf,← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h
lemma taylorSeries_div (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) (hn:g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹:= by
  rw [div_eq_mul_inv,taylorSeries_mul hf (hg.inv hn),taylorSeries_inv hg hn]
lemma taylorSeries_prod {s:Finset ι} {f:ι→ ℂ→ ℂ} (h:∀ i ∈ s,AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s,f i) = ∏ i ∈ s,taylorSeries x (f i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2),ih h.2]
lemma taylorSeries_sum {s:Finset ι} {f:ι→ ℂ→ ℂ} (h:∀ i ∈ s,AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s,f i) = ∑ i ∈ s,taylorSeries x (f i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2),ih h.2]
@[simp] lemma taylorSeries_fun_neg (x:ℂ) (f:ℂ→ ℂ) :
    taylorSeries x (fun z => -f z) = -taylorSeries x f :=
  taylorSeries_neg x f
lemma taylorSeries_fun_add {x:ℂ} {f g:ℂ→ ℂ}
    (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g :=
  taylorSeries_add hf hg
lemma taylorSeries_fun_sub {x:ℂ} {f g:ℂ→ ℂ}
    (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g :=
  taylorSeries_sub hf hg
lemma taylorSeries_fun_mul {x:ℂ} {f g:ℂ→ ℂ}
    (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g :=
  taylorSeries_mul hf hg
lemma taylorSeries_fun_pow {x:ℂ} {f:ℂ→ ℂ}
    (hf:AnalyticAt ℂ f x) (n:ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n :=
  taylorSeries_pow hf n
lemma taylorSeries_fun_inv {x:ℂ} {f:ℂ→ ℂ}
    (hf:AnalyticAt ℂ f x) (hn:f x ≠ 0) :
    taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ :=
  taylorSeries_inv hf hn
lemma taylorSeries_fun_div {x:ℂ} {f g:ℂ→ ℂ}
    (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) (hn:g x ≠ 0) :
    taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ :=
  taylorSeries_div hf hg hn
lemma taylorSeries_fun_prod {ι:Type*} {x:ℂ}
    {s:Finset ι} {f:ι→ ℂ→ ℂ} (h:∀ i ∈ s,AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∏ i ∈ s,f i z) = ∏ i ∈ s,taylorSeries x (f i):= by
  convert taylorSeries_prod h using 2
  funext z; simp
lemma taylorSeries_fun_sum {ι:Type*} {x:ℂ}
    {s:Finset ι} {f:ι→ ℂ→ ℂ} (h:∀ i ∈ s,AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s,f i z) = ∑ i ∈ s,taylorSeries x (f i):= by
  convert taylorSeries_sum h using 2
  funext z; simp
public def analyticAtSubalgebra (x:ℂ):Subalgebra ℂ (ℂ→ ℂ) where
  carrier:= {f | AnalyticAt ℂ f x}
  add_mem':= AnalyticAt.add
  mul_mem':= AnalyticAt.mul
  algebraMap_mem' _:= analyticAt_const
@[simp] lemma mem_analyticAtSubalgebra:f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x:= .rfl
public def taylorSeriesHom (x:ℂ):analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f:= taylorSeries x f
  map_one':= taylorSeries_one x
  map_zero':= taylorSeries_zero x
  map_mul' f g:= taylorSeries_mul f.2 g.2
  map_add' f g:= taylorSeries_add f.2 g.2
  commutes' r:= taylorSeries_const x r
lemma taylorSeriesHom_apply (x f):taylorSeriesHom x f = taylorSeries x f:= rfl
lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf:AnalyticAt ℂ f x) (n:ℕ) :
    (n:ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n,coeff i (taylorSeries x f) = 0:= by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf,coeff_taylorSeries,
    div_eq_zero_iff,Nat.factorial_ne_zero]
lemma order_taylorSeries (hf:AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x:= by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h),nat_le_order _ _⟩
lemma taylorSeries_eq_zero_iff (hf:AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0:= by
  rw [← order_eq_top,order_taylorSeries hf,analyticOrderAt_eq_top]
  rfl
lemma taylorSeries_eq_iff (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g:= by
  rw [← sub_eq_zero,← taylorSeries_sub hf hg,taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq,sub_eq_zero]
variable {r C₀:ℝ}
lemma norm_coeff_taylorSeries_le (hr:0 < r) (hf:DiffContOnCl ℂ f (ball x r))
    (hC:∀ z ∈ sphere x r,‖f z‖ ≤ C₀) (n:ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n:= by
  rw [coeff_taylorSeries,norm_div,Complex.norm_natCast,div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC
lemma hasSum_taylorSeries (hf:DifferentiableOn ℂ f (ball x r)) {z:ℂ} (hz:z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z):= by
  simpa [coeff_taylorSeries,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz
open scoped NNReal ENNReal
variable {a:ℕ→ ℂ}
lemma hasFPowerSeriesOnBall_of_hasSum {r:ℝ≥0} (hr:0 < r)
    (h:∀ z ∈ ball x (r:ℝ),HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r:= by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs':x + s ∈ ball x (r:ℝ):= by simpa [mem_ball,dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy':x + y ∈ ball x (r:ℝ):= by
      simpa [eball_coe,mem_ball,dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,add_sub_cancel_left]
      using h _ hy'
lemma analyticOnNhd_ball_of_hasSum
    (h:∀ z ∈ ball x r,HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r):= by
  intro z hz
  have hr:= pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])
lemma eventually_hasSum_taylorSeries (hf:AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x,HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z):= by
  obtain ⟨r,hr,ha⟩:= nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz
lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h:∀ᶠ z in 𝓝 x,HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x:= by
  obtain ⟨r,hr,h⟩:= nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt
lemma hasFPowerSeriesAt_taylorSeries (hf:AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)
lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p:FormalMultilinearSeries ℂ ℂ ℂ}
    (h:HasFPowerSeriesAt f p x) (n:ℕ) :
    coeff n (taylorSeries x f) = p.coeff n:= by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]
lemma analyticAt_of_eventually_hasSum
    (h:∀ᶠ z in 𝓝 x,HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x:= (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt
lemma coeff_taylorSeries_of_eventually_hasSum
    (h:∀ᶠ z in 𝓝 x,HasSum (fun n => a n * (z - x) ^ n) (f z)) (n:ℕ) :
    coeff n (taylorSeries x f) = a n:= by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]
lemma eventually_hasSum_iff {p:PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x,HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p:= by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf,rfl⟩
    exact eventually_hasSum_taylorSeries hf
lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f:= by
  ext; rw [coeff_taylorSeries,coeff_taylorSeries,iteratedDeriv_comp_const_add]
lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f:= by
  ext; rw [coeff_taylorSeries,coeff_taylorSeries,iteratedDeriv_comp_add_const]
lemma taylorSeries_zero_polynomial (p:Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p:= by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add,Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial),ip,iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    rw [taylorSeries_const_mul,taylorSeries_fun_pow (f:= fun z => z) analyticAt_id]
    simp
lemma taylorSeries_polynomial (x) (p:Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p:= by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm
private lemma split_center (hf:AnalyticAt ℂ f x) :
    ∃ h,AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z):= by
  have ha:AnalyticAt ℂ (fun z => f z - f x) x:= hf.sub analyticAt_const
  have ho:(1:ℕ) ≤ analyticOrderAt (fun z => f z - f x) x:= by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h,hh,eq⟩:= (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h,hh,?_⟩
  simpa [EventuallyEq,sub_eq_iff_eq_add'] using eq
lemma taylorSeries_comp (hf:AnalyticAt ℂ f (g x)) (hg:AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)):= by
  let b:= taylorSeries x g - C (g x)
  have b0:constantCoeff b = 0:= by simp [b]
  have hb:HasSubst b:= HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨h,hh,he⟩:= split_center hf
    have e1:taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h:= by
      have ha:AnalyticAt ℂ (fun z => z - g x) (g x):= analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he,taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const,taylorSeries_fun_mul ha hh,taylorSeries_fun_sub_center]
    have e2:taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g):= by
      have ha:AnalyticAt ℂ (fun z => g z - g x) x:= hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const,taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const,taylorSeries_const]
    have e3:((taylorSeries (g x) f).subst b:PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b:PowerSeries ℂ):= by
      rw [e1,subst_add hb,subst_mul hb,subst_C,subst_X hb]
      rfl
    rw [e2,e3,map_add,map_add,coeff_mul,coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,j⟩ hij
    have:i + j = n:= Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi:i = 0
    · simp [hi,b0]
    · rw [ih j (by omega) hh]
lemma taylorSeries_comp_zero (hf:AnalyticAt ℂ f 0) (hg:AnalyticAt ℂ g x)
    (h:g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g):= by
  rw [taylorSeries_comp (h.symm ▸ hf) hg,h,map_zero,sub_zero]
variable {R:Type*} [CommSemiring R] [Algebra R ℂ]
lemma taylorSeries_aeval_polynomial (hf:AnalyticAt ℂ f x) (p:Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p:= by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q),ip,iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul,taylorSeries_fun_pow hf,PowerSeries.algebraMap_apply]
lemma taylorSeries_aeval_mvPolynomial {f:ℂ→ ι→ ℂ}
    (hf:∀ i,AnalyticAt ℂ (fun z => f z i) x) (p:MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p:= by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q),ip,iq]
  | mul_X p i ih =>
    simp_rw [map_mul,MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i),ih]
end OAT
end
end
end

-- Curves.Punctured
section
section
noncomputable section
open Set Filter Path.Homotopic.Quotient
open scoped Topology
namespace OAT.Curves
namespace πpath
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z:X}
protected theorem ind {motive:πpath x y→ Prop}
    (mk:(p:Path x y)→ motive (mk p)) (p:πpath x y):motive p :=
  Path.Homotopic.Quotient.ind mk p
@[simp] lemma symm_refl (x:X):(refl x).symm = refl x:= rfl
@[simp] lemma symm_symm (p:πpath x y):p.symm.symm = p:= by
  induction p using πpath.ind with
  | mk p => exact congrArg mk p.symm_symm
@[simp] lemma symm_of_trans (p:πpath x y) (q:πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm:= by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (Path.trans_symm p q)
@[simp] lemma trans_symm_trans (p:πpath x y) (q:πpath x z) :
    p.trans (p.symm.trans q) = q:= by
  rw [← trans_assoc,trans_symm,refl_trans]
@[simp] lemma symm_trans_trans (p:πpath x y) (q:πpath y z) :
    p.symm.trans (p.trans q) = q:= by
  rw [← trans_assoc,symm_trans,refl_trans]
@[simp] lemma map_refl (x:X) (f:C(X,Y)) :
    (refl x).map f = refl (f x):= rfl
@[simp] lemma map_symm (p:πpath x y) (f:C(X,Y)) :
    p.symm.map f = (p.map f).symm:= by
  induction p using πpath.ind with
  | mk p => rfl
@[simp] lemma map_trans (p:πpath x y) (q:πpath y z) (f:C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f):= by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)
@[simp] lemma map_id (p:πpath x y) :
    p.map (.id X) = p:= by
  induction p using πpath.ind with
  | mk p => rfl
lemma cast_trans {x' y' z':X} (p:πpath x y) (q:πpath y z)
    (hx:x' = x) (hy:y' = y) (hz:z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz):= by
  subst x' y' z'; simp
lemma cast_symm {x' y':X} (p:πpath x y) (hx:x' = x) (hy:y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm:= by
  subst x' y'; simp
lemma trans_left_cancel (p:πpath x y) {q₁ q₂:πpath y z}
    (h:p.trans q₁ = p.trans q₂):q₁ = q₂:= by
  simpa using congrArg p.symm.trans h
lemma trans_right_cancel {p₁ p₂:πpath x y} (q:πpath y z)
    (h:p₁.trans q = p₂.trans q):p₁ = p₂:= by
  simpa using congrArg (·.trans q.symm) h
end πpath
section segments
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t:Set E}
lemma πpath.eq_of_segment {x y:s} (p q:Path x y)
    (h:∀ b,segment ℝ (p b:E) (q b:E) ⊆ s):mk p = mk q:= by
  let f (a b:unitInterval):E:= Path.segment (p b:E) (q b:E) a
  have hf (a b):f a b ∈ s:= by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f:= Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun:= fun (a,b) => ⟨f a b,hf a b⟩
    continuous_toFun:= ?_
    map_zero_left:= ?_
    map_one_left:= ?_
    prop':= ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f,Path.segment_apply,AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb,f]
lemma πpath.eq_of_convex {x y:s} {p q:Path x y}
    (ht:Convex ℝ t) (hts:t ⊆ s)
    (hp:∀ b,(p b:E) ∈ t)
    (hq:∀ b,(q b:E) ∈ t):mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts
lemma πpath.allEq_of_convex {x y:s} (hs:Convex ℝ s)
    (p q:πpath x y):p = q:= by
  induction p using πpath.ind with | mk p =>
    induction q using πpath.ind with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)
public def segPathRep (x y:s) (h:segment ℝ (x:E) y ⊆ s):Path x y where
  toFun b:= ⟨Path.segment (x:E) y b,h (Path.range_segment (x:E) y ▸ mem_range_self b)⟩
  continuous_toFun:= (Path.segment _ _).continuous.subtype_mk _
  source':= Subtype.ext (Path.source _)
  target':= Subtype.ext (Path.target _)
public def segPath (x y:s) (h:segment ℝ (x:E) y ⊆ s):πpath x y :=
  mk (segPathRep x y h)
variable {x y z:s}
lemma segPathRep_apply (h:segment ℝ (x:E) y ⊆ s) (b:unitInterval) :
    (segPathRep x y h b:E) = Path.segment (x:E) y b:= rfl
lemma segPathRep_mem (h:segment ℝ (x:E) y ⊆ s) (b:unitInterval) :
    (segPathRep x y h b:E) ∈ segment ℝ (x:E) y:= by
  rw [segPathRep_apply,← Path.range_segment]
  exact mem_range_self b
@[simp] lemma segPath_refl (x:s) (h:segment ℝ (x:E) x ⊆ s) :
    segPath x x h = refl x:= by
  apply congrArg mk
  ext b
  rw [segPathRep_apply,Path.segment_same]
  rfl
lemma segPath_symm (h:segment ℝ (x:E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]):= by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x:E) y)
lemma segPath_inclusion (hst:s ⊆ t) (h:segment ℝ (x:E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst):= rfl
lemma segPath_trans (ht:Convex ℝ t) (hts:t ⊆ s)
    (hx:(x:E) ∈ t) (hy:(y:E) ∈ t) (hz:(z:E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts):= by
  let X:t:= ⟨x,hx⟩
  let Y:t:= ⟨y,hy⟩
  let Z:t:= ⟨z,hz⟩
  let p:= segPath X Y (ht.segment_subset hx hy)
  let q:= segPath Y Z (ht.segment_subset hy hz)
  let r:= segPath X Z (ht.segment_subset hx hz)
  let i:= ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans,πpath.allEq_of_convex ht (p.trans q) r]
lemma segPath_cast (h:segment ℝ (x:E) y ⊆ s) {x' y':s}
    (hx:x' = x) (hy:y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]):= by
  subst x' y'; simp
lemma exists_open_convex_of_segment_subset (hs:IsOpen s) {a b:E}
    (h:segment ℝ a b ⊆ s) :
    ∃ t ⊆ s,IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t:= by
  have hc:IsCompact (segment ℝ a b):= Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩:= hc.exists_thickening_subset_open hs h
  exact ⟨_,hsub,Metric.isOpen_thickening,(convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩
lemma isOpen_segment_subset (hs:IsOpen s) :
    IsOpen {p:E × E | segment ℝ p.1 p.2 ⊆ s}:= by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t,hsub,ho,hc,ha,hb⟩:= exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub
lemma eventually_segment_subset (hs:IsOpen s) {a b:E}
    (h:segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b,segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)
end segments
variable (A:Finset ℂ)
lemma isPathConnected_U:IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
public instance U_pathConnectedSpace:PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)
public instance U_locPathConnectedSpace:LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace
open Classical in
public def toU (z:ℂ):U A :=
  if h:z ∈ U A then ⟨z,h⟩ else Classical.ofNonempty
variable {A}
lemma toU_of_mem {z:ℂ} (h:z ∈ U A):toU A z = ⟨z,h⟩:= dif_pos h
lemma coe_toU {z:ℂ} (h:z ∈ U A):(toU A z:ℂ) = z:= by rw [toU_of_mem h]
@[simp] lemma toU_coe (x:U A):toU A x = x:= toU_of_mem x.prop
lemma map_coe_nhds_U (x:U A) :
    map (fun y:U A => (y:ℂ)) (𝓝 x) = 𝓝 (x:ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)
lemma map_toU_nhds (x:U A) :
    map (toU A) (𝓝 (x:ℂ)) = 𝓝 x:= by
  rw [← map_coe_nhds_U,map_map]
  simp [Function.comp_def]
lemma tendsto_toU (x:U A):Tendsto (toU A) (𝓝 (x:ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le
lemma eventually_coe_toU (x:U A):∀ᶠ z in 𝓝 (x:ℂ),(toU A z:ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU
private def fallbackLeg (x:U A):πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)
open Classical in
public def direct (x y:U A):πpath x y :=
  if h:segment ℝ (x:ℂ) y ⊆ U A then segPath x y h
  else (fallbackLeg x).symm.trans (fallbackLeg y)
variable {x y z:U A}
lemma direct_eq (h:segment ℝ (x:ℂ) y ⊆ U A) :
    direct x y = segPath x y h:= dif_pos h
@[simp] lemma direct_refl (x:U A):direct x x = refl x:= by
  rw [direct_eq,segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop
lemma direct_symm (x y:U A):(direct x y).symm = direct y x:= by
  by_cases h:segment ℝ (x:ℂ) y ⊆ U A
  · rw [direct_eq h,direct_eq (by rwa [segment_symm]),segPath_symm]
  · unfold direct
    rw [dif_neg h,dif_neg (by rwa [segment_symm])]
    simp
lemma direct_trans {s:Set ℂ} (hs:Convex ℝ s) (hsU:s ⊆ U A)
    (hx:(x:ℂ) ∈ s) (hy:(y:ℂ) ∈ s) (hz:(z:ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z:= by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz
lemma direct_inclusion {B:Finset ℂ} (hAB:U A ⊆ U B)
    (h:segment ℝ (x:ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _:= by
  rw [direct_eq h,direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h
lemma direct_cast {x' y':U A} (hx:x' = x) (hy:y' = y) :
    (direct x y).cast hx hy = direct x' y':= by subst x' y'; simp
lemma eq_direct {s:Set ℂ} (hs:Convex ℝ s) (hsU:s ⊆ U A)
    {p:Path x y} (hp:∀ b,(p b:ℂ) ∈ s):mk p = direct x y:= by
  have hx:(x:ℂ) ∈ s:= p.source ▸ hp 0
  have hy:(y:ℂ) ∈ s:= p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)
lemma map_inclusion_eq_direct {s:Set ℂ} (hs:Convex ℝ s) (hsU:s ⊆ U A)
    {a b:s} (p:πpath a b):p.map (.inclusion hsU) = direct _ _:= by
  induction p using πpath.ind with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)
lemma eventually_segment_subset_U (x:U A) :
    ∀ᶠ y:U A in 𝓝 x,segment ℝ (x:ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)
lemma eventually_direct_trans (h:segment ℝ (x:ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y,(direct x y).trans (direct y z) = direct x z:= by
  obtain ⟨t,hsub,ho,hc,hx,hy⟩:= exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz
lemma eventually_direct_trans_left (h:segment ℝ (y:ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y,(direct x y).trans (direct y z) = direct x z:= by
  obtain ⟨t,hsub,ho,hc,hy,hz⟩:= exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz
lemma eventually_direct_square (h:segment ℝ (x:ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y),(direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2):= by
  obtain ⟨t,hsub,ho,hc,hx,hy⟩:= exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho':= ho.preimage (continuous_subtype_val (p:= (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x:= (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm
end OAT.Curves
end
end
end

-- Curves.Localization.Defs
section
noncomputable section
open Path.Homotopic.Quotient
namespace OAT.Curves.Kernel
variable {A:Finset ℂ}
public structure Geometry (A:Finset ℂ) (R:ℝ):Prop where
  large:100 ≤ R
  card_le:(A.card:ℝ) ≤ R
  norm_le {a:ℂ}:a ∈ A→ ‖a‖ ≤ R / 4
  sep {a b:ℂ}:a ∈ A→ b ∈ A→ a ≠ b→ 4 / R ≤ dist a b
public structure InCore (R:ℝ) (x:U A):Prop where
  norm_le:‖(x:ℂ)‖ ≤ R
  le_dist {a:ℂ}:a ∈ A→ 1 / R ≤ dist (x:ℂ) a
public def core (A:Finset ℂ) (R:ℝ):Set (U A):= {x | InCore R x}
public structure Edge (R:ℝ) (x y:U A):Prop where
  source:InCore R x
  target:InCore R y
  left {a:ℂ}:a ∈ A→ dist x y ≤ dist (x:ℂ) a / 2
  right {a:ℂ}:a ∈ A→ dist x y ≤ dist (y:ℂ) a / 2
public inductive Short (R:ℝ) {x:U A}:ℕ→ {y:U A}→ πpath x y→ Prop where
| refl (hx:InCore R x):Short R 0 (.refl x)
| step {n:ℕ} {y z:U A} {p:πpath x y} (hp:Short R n p) (h:Edge R y z) :
    Short R (n + 1) (p.trans (direct y z))
public def overhead (R:ℝ):ℝ:= R ^ 200
public def testRadius (R X:ℝ):ℝ:= Real.exp (overhead R * X)
section
variable {M:Type*}
public def Poly [AddCommMonoid M] [Module ℂ M] (n:ℕ) (P:ℂ→ M):Prop :=
  ∃ f:ℕ→ M,∀ z,P z = ∑ i ∈ Finset.range (n + 1),z ^ i • f i
public structure Extends [AddCommGroup M] [Module ℂ M] (K:Set (U A))
    (N:U A→ Seminorm ℂ M) (n:ℕ) (B:ℝ):Prop where
  sep {y}:y ∈ K→ ∀ m:M,N y m = 0→ m = 0
  poly {y}:y ∈ K→ ∀ m:M,∃ P:ℂ→ M,
    Poly n P ∧ P y = m ∧ ∀ z ∈ K,N z (P z) ≤ B * N y m
variable [NormedAddCommGroup M] [NormedSpace ℂ M] {x:U A}
public structure Test (R X:ℝ) (h:ℕ) (N:U A→ Seminorm ℂ M)
    (q:∀ y,πpath x y→ M):Prop where
  extn:Extends (core A (testRadius R X)) N h (Real.exp (X * h))
  analytic {y} (p:πpath x y) :
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y:ℂ)
  growth {n:ℕ} {y} {p:πpath x y}:Short (testRadius R X) n p →
    N y (q y p) ≤ Real.exp (X * h + (n:ℝ) * h / (overhead R * X))
end
public structure Packet (A:Finset ℂ) (R X:ℝ) (h:ℕ) where
  w:∀ x y:U A,πpath x y →₀ ℂ
  short {x y p}:p ∈ (w x y).support→ Short R ⌈overhead R * X ^ 2⌉₊ p
  diag {x:U A}:InCore R x→ w x x = Finsupp.single (.refl x) 1
  mass (x y:U A):∑ p ∈ (w x y).support,‖w x y p‖ ≤ Real.exp (overhead R * h)
  direct_lower {x y:U A}:InCore R x→ InCore R y→ dist x y ≤ 1 / overhead R →
    Real.exp (-overhead R * h) ≤ ‖w x y (direct x y)‖
  off_direct {x y:U A}:InCore R x→ InCore R y→ dist x y ≤ 1 / overhead R →
    ∀ s:Finset (πpath x y),direct x y ∉ s →
    ∑ p ∈ s,‖w x y p‖ ≤ Real.exp (-(h:ℝ)) * ‖w x y (direct x y)‖
  localize {M:Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x:U A} {N:U A→ Seminorm ℂ M} {q:∀ y,πpath x y→ M} :
    InCore R x→ Test R X h N q→ ∃ P:ℂ→ M,Poly ⌈overhead R * h⌉₊ P ∧ P x = q x (.refl x) ∧
      ∀ y,InCore R y →
        N y (P y - ∑ p ∈ (w x y).support,w x y p • q y p) ≤ Real.exp (-X * h)
public class KernelClaim:Prop where
  packet {A:Finset ℂ} {R X:ℝ} {h:ℕ} :
    Geometry A R→ 1 ≤ X→ 4 ≤ h→ Nonempty (Packet A R X h)
public def SeparatorClaim.{u}:Prop :=
  ∀ {A:Finset ℂ} {S:U A→ Type u}
    (T:∀ {x y},πpath x y→ S x ≃ S y),
    (∀ x,T (.refl x) = .refl _) →
    (∀ {x y z} (p:πpath x y) (q:πpath y z),T (p.trans q) = (T p).trans (T q)) →
    ∀ (x:U A) (s:S x),∃ F:∀ y,S y→ ℂ,
      F x s = 1 ∧ (∀ i,i ≠ s→ F x i = 0) ∧
      (∀ y i,AnalyticAt ℂ (fun z => F _ (T (direct y (toU A z)) i)) (y:ℂ)) ∧
      ∃ (d:ℕ) (B:ℝ),0 < B ∧ ∀ y i,‖F y i‖ ≤ B * (1 + ‖(y:ℂ)‖) ^ d
end OAT.Curves.Kernel
end
end

-- Curves.Continuation.Spec
section
noncomputable section
open Filter
open scoped Kronecker
namespace OAT.Curves.Continuation
open Kernel MatrixApprox
public structure System (A:Finset ℂ) (ι:Type*) [Fintype ι] [DecidableEq ι] where
  T:∀ {x y:U A},πpath x y→ Matrix ι ι ℂ
  refl (x):T (.refl x) = 1
  trans {x y z} (p:πpath x y) (q:πpath y z):T (p.trans q) = T q * T p
  analytic (x:U A) (i j:ι) :
    AnalyticAt ℂ (fun z => T (direct x (toU A z)) i j) (x:ℂ)
  analytic_rev (x:U A) (i j:ι) :
    AnalyticAt ℂ (fun z => T (direct (toU A z) x) i j) (x:ℂ)
variable {A:Finset ℂ} {ι ι' ι'':Type*} [Fintype ι] [DecidableEq ι]
public def System.H (s:System A ι) (x:U A):Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct x (toU A z)) i j)
public def System.I (s:System A ι) (x:U A):Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct (toU A z) x) i j)
public structure Chain (R δ:ℝ) (t:ℕ) (z:ℕ→ U A):Prop where
  inCore {i:ℕ} (hi:i ≤ t):InCore R (z i)
  dist_le {i:ℕ} (hi:i < t):dist (z i) (z (i+1)) ≤ δ
public def path:(t:ℕ)→ (z:ℕ→ U A)→ πpath (z 0) (z t)
  | 0,z => .refl (z 0)
  | t+1,z => (direct (z 0) (z 1)).trans (path t (fun i => z (i+1)))
public def len (m:ℕ):ℕ→ ℕ
  | 0 => m
  | t+1 => 2 * len m t
lemma len_eq (m t:ℕ):len m t = 2^t * m:= by
  induction t with
  | zero => simp [len]
  | succ t ih => rw [len,ih,pow_succ',mul_assoc]
public def tau {K:Type*} [CommRing K] (m:ℕ) :
    (t:ℕ)→ (ℕ→ K)→ Matrix (Fin m) (Fin (len m t)) K
  | 0,_ => (1:Matrix (Fin m) (Fin m) K)
  | t+1,z =>
    tau m t (fun i => z (i+1)) * translateMat (len m t) (len m (t+1)) (z 1 - z 0)
public def System.full (s:System A ι) (m t:ℕ) (z:ℕ→ U A) :
    Matrix (ι × Fin m) (ι × Fin (len m t)) ℂ :=
  jetMat m (s.I (z t)) *
    ((1:Matrix ι ι ℂ) ⊗ₖ tau m t (fun i => (z i:ℂ))) *
    jetMat (len m t) (s.H (z 0))
public def System.fullG (s:System A ι) (m t:ℕ) (z:ℕ→ U A)
    (a:Matrix ι ι' ℂ) (b:Matrix ι'' ι ℂ) :
    Matrix (ι'' × Fin m) (ι' × Fin (len m t)) ℂ :=
  (b ⊗ₖ (1:Matrix (Fin m) (Fin m) ℂ)) * s.full m t z *
    (a ⊗ₖ (1:Matrix (Fin (len m t)) (Fin (len m t)) ℂ))
variable {m n:ℕ} [Fintype ι'] [DecidableEq ι']
public def allowed (m n:ℕ) (S:Set (Matrix ι'' ι' ℂ)) :
    Submodule ℂ (Matrix (ι'' × Fin m) (ι' × Fin n) ℂ) :=
  Submodule.span ℂ {M | ∃ a ∈ S,∃ b:Matrix (Fin m) (Fin n) ℂ,M = a ⊗ₖ b}
public def cut {K:Type*} [CommSemiring K] (d:K)
    (M:Matrix (ι'' × Fin m) (ι' × Fin n) K) :
    Matrix (ι'' × Fin m) (ι' × Fin m) K :=
  M * ((1:Matrix ι' ι' K) ⊗ₖ translateMat n m d)
public def HasModel (h e r j:ℝ) (S:Set (Matrix ι'' ι' ℂ)) (d:ℂ)
    (g:Matrix ι'' ι' ℂ) (F:Matrix (ι'' × Fin m) (ι' × Fin n) ℂ):Prop :=
  MatSmall h F ∧
  MatSmall j (cut d F - g ⊗ₖ (1:Matrix (Fin m) (Fin m) ℂ)) ∧
  ∃ M ∈ allowed m n S,
    MatSmall h M ∧ MatSmall j (cut d M - g ⊗ₖ (1:Matrix (Fin m) (Fin m) ℂ)) ∧ Near r e F M
public def ContinuationClaim:Prop :=
  ∀ (R k:ℝ),100 ≤ R→ 1 ≤ k→ ∃ δ:ℝ,0 < δ ∧
    ∀ t:ℕ,∃ C:ℝ,1 ≤ C ∧
      ∀ᶠ X:ℝ in atTop,∀ (m:ℕ) (_:X^20 ≤ m)
        {A:Finset ℂ} (_:Geometry A R)
        {ι ι' ι'':Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        (s:System A ι) (z:ℕ→ U A) (_:Chain R δ t z)
        (a:Matrix ι ι' ℂ) (b:Matrix ι'' ι ℂ),
        (Fintype.card ι:ℝ) ≤ Real.exp (m / X^20) →
        (∀ {x y},Edge (Real.exp (X^20)) x y→ MatSmall (m / X^20) (s.T (direct x y))) →
        MatSmall (m / X^20) a →
        MatSmall (m / X^20) b →
        HasModel (C * m) (-X * m) (Fintype.card ι * (m:ℝ) / X) (-k * m)
          {g | ∃ p:πpath (z 0) (z t),Short (4 * R) ⌈X^20⌉₊ p ∧ g = b * s.T p * a}
          ((z 0:ℂ) - z t) (b * s.T (path t z) * a) (s.fullG m t z a b)
end OAT.Curves.Continuation
end
end

-- Arc.Defs
section
section
noncomputable section
namespace OAT.Arc
open Matrix Groups MatrixApprox
open scoped Kronecker MvPolynomialNorm
section Tensor
variable {R S:Type*} [CommSemiring R] [CommSemiring S]
variable {I J K I' J' K':Type*}
public def onLast (H:Type*) [DecidableEq H] (M:Matrix (J × K) (J' × K') R) :
    Matrix ((H × J) × K) ((H × J') × K') R :=
  reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm
    ((1:Matrix H H R) ⊗ₖ M)
public def onSides (B:Type*) [DecidableEq B] (M:Matrix (I × K) (I' × K') R) :
    Matrix ((I × B) × K) ((I' × B) × K') R :=
  reindex (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (onLast B M)
variable {J'' K'':Type*}
lemma onLast_apply [DecidableEq I] (M:Matrix (J × K) (J' × K') R)
    (i:(I × J) × K) (j:(I × J') × K') :
    onLast I M i j =
      if i.1.1 = j.1.1 then M (i.1.2,i.2) (j.1.2,j.2) else 0:= by
  simp [onLast,one_apply]
lemma onLast_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M:Matrix (J × K) (J' × K') R)
    (N:Matrix (J' × K') (J'' × K'') R) :
    onLast I (M * N) = onLast I M * onLast I N:= by
  simp [onLast,reindex_apply,submatrix_mul_equiv,← mul_kronecker_mul]
lemma map_onLast [DecidableEq I] (f:R →+* S)
    (M:Matrix (J × K) (J' × K') R) :
    (onLast I M).map f = onLast I (M.map f):= by
  ext
  simp [onLast_apply,apply_ite f]
lemma onLast_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onLast I (1:Matrix (J × K) (J × K) R) = 1:= by
  simp [onLast]
lemma onSides_apply [DecidableEq I] (M:Matrix (J × K) (J' × K') R)
    (i:(J × I) × K) (j:(J' × I) × K') :
    onSides I M i j =
      if i.1.2 = j.1.2 then M (i.1.1,i.2) (j.1.1,j.2) else 0:= by
  simp [onSides,onLast_apply]
lemma onSides_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M:Matrix (J × K) (J' × K') R)
    (N:Matrix (J' × K') (J'' × K'') R) :
    onSides I (M * N) = onSides I M * onSides I N:= by
  simp only [onSides,reindex_apply,submatrix_mul_equiv,onLast_mul]
lemma map_onSides [DecidableEq I] (f:R →+* S)
    (M:Matrix (J × K) (J' × K') R) :
    (onSides I M).map f = onSides I (M.map f):= by
  ext
  simp [onSides_apply,apply_ite f]
lemma onSides_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onSides I (1:Matrix (J × K) (J × K) R) = 1:= by
  rw [onSides,onLast_one,reindex_apply,submatrix_one_equiv]
end Tensor
variable {ι:Type} [DecidableEq ι] [Fintype ι]
public structure Endpoint (ι:Type) [DecidableEq ι] [Fintype ι] where
  period:GQ→ GL ι ℂ
  orient:GQ→ (n:ℕ)→ [NeZero n]→ GL ι (ZMod n)
public structure Transition (ι:Type) [DecidableEq ι] [Fintype ι] where
  K:IntermediateField ℚ ℂ
  valid:GQ→ Prop
  grade:ι→ ℕ
  src:Endpoint ι
  dst:Endpoint ι
  delta:qbar
  target:GL ι ℤ
  moves:GQ→ Set (GL ι ℤ)
public def Transition.dR (t:Transition ι) (σ:GQ) (g:GL ι ℤ):GL ι ℂ :=
  t.dst.period σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g *
    (t.src.period σ)⁻¹
public def Transition.step (t:Transition ι) (σ:GQ) (n:ℕ) [NeZero n] (g:GL ι ℤ) :
    GL ι (ZMod n) :=
  (t.dst.orient σ n)⁻¹ * GeneralLinearGroup.map (Int.castRingHom _) g *
    t.src.orient σ n
variable {J:Type} [Fintype J] [DecidableEq J]
public abbrev Poly (ι J:Type):= Matrix J J (MvPolynomial (Bool × ι × ι) ℤ)
public def run {R:Type} [CommRing R] (p:Poly ι J) (g:GL ι R):Matrix J J R :=
  p.map (MvPolynomial.aeval (glEntries g))
omit [Fintype J] [DecidableEq J] in
lemma map_run {R S:Type} [CommRing R] [CommRing S] (f:R →+* S)
    (p:Poly ι J) (g:GL ι R) :
    (run p g).map f = run p (GeneralLinearGroup.map f g):= by
  ext i j
  exact (aeval_glEntries_map_int f g _).symm
public structure Test (grade:ι→ ℕ) (d:ℕ) (p:Poly ι J):Prop where
  degree (i j):(p i j).totalDegree ≤ d
  norm (i j):‖p i j‖ ≤ Real.exp d
  card:(Fintype.card J:ℝ) ≤ Real.exp d
  one:run p (1:GL ι ℂ) = 1
  mul (g h:GL ι ℂ) :
    g.val.BlockUnitriangular grade→ h.val.BlockUnitriangular grade →
    run p (g * h) = run p g * run p h
public abbrev Hol (ι:Type) [DecidableEq ι] [Fintype ι]:= GL ι (PowerSeries qbar)
public structure Light (t:Transition ι) (c:ℕ) (h:Hol ι):Prop where
  upper:h.val.BlockUnitriangular t.grade
  constant:GeneralLinearGroup.map PowerSeries.constantCoeff h = 1
  inField (v) (j:ℕ) :
    qbar.val (PowerSeries.coeff j (glEntries h v)) ∈ t.K
  height (N:ℕ) :
    Arith.affineHeight (fun i:(Bool × ι × ι) × Fin N =>
      PowerSeries.coeff i.2 (glEntries h i.1)) ≤ (c:ℝ) * N
public abbrev Sheet (ι:Type) [DecidableEq ι] [Fintype ι] (n:ℕ) :=
  GL ι (ZMod n)
public def simultaneous (t:Transition ι) (σ:GQ) (n:ℕ) [NeZero n]
    (p:Poly ι J) (g:GL ι ℤ) :
    Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  Matrix.of fun (u',i') (u,i) =>
    if u' = t.step σ n g * u then run p (t.dR σ g) i' i else 0
public def IsSmall (b:ℕ) (g:GL ι ℤ):Prop:= ∀ v,(glEntries g v).natAbs ≤ b
variable {n m l:ℕ} [NeZero n]
public def sandwich (p:Poly ι J) (h h':Hol ι)
    (F:Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    Matrix ((Sheet ι n × J) × Fin m) ((Sheet ι n × J) × Fin l) qbar :=
  onLast (Sheet ι n) (jetMat m (run p h')) *
    onSides J F *
    onLast (Sheet ι n) (jetMat l (run p h))
lemma map_sandwich {S:Type} [CommRing S] (f:qbar →+* S)
    (p:Poly ι J) (h h':Hol ι)
    (F:Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    (sandwich p h h' F).map f =
      onLast (Sheet ι n) (jetMat m
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h'))) *
      onSides J (F.map f) *
      onLast (Sheet ι n) (jetMat l
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h))):= by
  simp only [sandwich,Matrix.map_mul,map_onLast,map_onSides,← map_run,jetMat_map]
public def emb (σ:GQ):qbar →+* ℂ:= qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
@[simp] lemma emb_apply (σ:GQ) (x:qbar):emb σ x = (σ x:ℂ):= rfl
public structure Realization (t:Transition ι) (h h':Hol ι)
    (k c n a m:ℕ) [NeZero n] where
  l:ℕ
  le:l ≤ c * m
  ge:m ≤ l
  F:Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar
  height :
    Arith.affineHeight (fun i:(Sheet ι n × Fin m) × (Sheet ι n × Fin l) =>
      F i.1 i.2) ≤ c * m * Real.log n
  invariant (σ:GK t.K) (u' b' u b) :
    (σ:GQ) (F (u',b') (u,b)) =
      F (t.dst.orient σ n * u',b') (t.src.orient σ n * u,b)
  model {J:Type} [Fintype J] [DecidableEq J] {p:Poly ι J} {d b:ℕ} (σ:GQ) :
    1 ≤ d→ (n * a)^c * d ≤ m→ Test t.grade d p→ t.valid σ→ 2 ≤ b→ b ≤ a →
      ∃ T,(σ = 1→ T = simultaneous t σ n p t.target) ∧
        Curves.Continuation.HasModel (c*m) (-(b*m))
          (Fintype.card (Sheet ι n × J) * (m:ℝ) / b) (-(k*m))
          (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g})
          (emb σ t.delta) T ((sandwich p h h' F).map (emb σ))
public def Available (t:Transition ι) (Q:Prop):Prop :=
  ∀ k:ℕ,∃ (c:ℕ) (h h':Hol ι),
    2 ≤ c ∧ Light t c h ∧ Light t c h' ∧
      ∀ {n a:ℕ} [NeZero n],2 ≤ n→ 2 ≤ a →
        ∃ b:ℕ,(Q→ b = 0) ∧ ∀ {m},(n * a)^c ≤ m→ b ≤ m →
          Nonempty (Realization t h h' k c n a m)
end OAT.Arc
end
end
end

-- Arc.Basic
section
section
noncomputable section
namespace OAT.Arc
open Matrix Groups MatrixApprox
open scoped MvPolynomialNorm
@[simp] lemma emb_one:emb 1 = algebraMap qbar ℂ:= rfl
@[simp] lemma emb_galOfEmbedding (σ:qbar →+* ℂ):emb (galOfEmbedding σ) = σ:= rfl
@[simp] lemma galOfEmbedding_emb (σ:GQ):galOfEmbedding (emb σ) = σ :=
  galOfEmbedding.apply_symm_apply _
variable {ι:Type} [DecidableEq ι] [Fintype ι]
variable {J:Type} [Fintype J] [DecidableEq J]
variable {t t':Transition ι} {h h':Hol ι}
variable {k c c' n a d m:ℕ} [NeZero n]
omit [Fintype J] in
@[simp] lemma run_one {R:Type} [CommRing R] (g:GL ι R) :
    run (1:Poly ι J) g = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
lemma test_one (grade:ι→ ℕ) (hc:(Fintype.card J:ℝ) ≤ Real.exp d) :
    Test grade d (1:Poly ι J) where
  degree:= by simp only [one_apply]; intros; split <;> simp
  norm i j:= by
    rw [one_apply]
    split
    · simp
    · simpa using Real.exp_nonneg d
  card:= hc
  one:= run_one _
  mul:= by simp
lemma sandwich_one {l:ℕ} (h h':Hol ι)
    (F:Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    sandwich (1:Poly ι J) h h' F = onSides J F:= by
  simp [sandwich,onLast_one]
theorem Realization.small (r:Realization t h h' k c n a m)
    (ha:2 ≤ a) (hm:(n * a)^c ≤ m) (σ:GQ) (hσ:t.valid σ) :
    MatSmall (c * m) (r.F.map (emb σ)):= by
  have htest:Test t.grade 1 (1:Poly ι Unit) :=
    test_one _ (by simp)
  obtain ⟨_,_,hs,_⟩:= r.model σ le_rfl (by rwa [mul_one]) htest hσ ha le_rfl
  rw [sandwich_one] at hs
  intro ⟨u,b⟩ ⟨u',b'⟩
  simpa only [map_apply,onSides_apply,ite_true] using hs ((u,()),b) ((u',()),b')
end OAT.Arc
end
end
end

-- CurvePeriods.Armory.Defs
section
section
noncomputable section
namespace OAT.CurvePeriods
open NumberField Arith
open scoped Matrix
section
variable {n m:Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
public structure Repeat (a:n→ ℕ) (b:m→ ℕ) where
  lift:∀ {R:Type} [CommRing R],Matrix n n R→ Matrix m m R
  entry (i j:m) :
    (∀ {R:Type} [CommRing R] (M:Matrix n n R),lift M i j = (1:Matrix m m R) i j) ∨
    (∃ k l,∀ {R:Type} [CommRing R] (M:Matrix n n R),lift M i j = M k l)
  lift_one {R:Type} [CommRing R]:lift (1:Matrix n n R) = 1
  lift_mul {R:Type} [CommRing R] (M N:Matrix n n R):lift (M * N) = lift M * lift N
  lift_injective {R:Type} [CommRing R]:Function.Injective (lift (R:= R))
  lift_tri {R:Type} [CommRing R] {M:Matrix n n R} :
    M.BlockUnitriangular a→ (lift M).BlockUnitriangular b
namespace Repeat
variable {a:n→ ℕ} {b:m→ ℕ} (r:Repeat a b) {R S:Type} [CommRing R] [CommRing S]
@[simp] lemma lift_one_mat:r.lift (1:Matrix n n R) = 1:= r.lift_one
lemma lift_map (M:Matrix n n R) {F:Type*} [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f:F) :
    r.lift (M.map f) = (r.lift M).map f:= by
  ext i j
  rw [Matrix.map_apply]
  obtain h|⟨k,l,h⟩:= r.entry i j
  · rw [h,h,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  · rw [h,h,Matrix.map_apply]
public def liftHom:Matrix n n R →* Matrix m m R where
  toFun:= r.lift
  map_one':= r.lift_one
  map_mul':= r.lift_mul
lemma isUnit_lift {M:Matrix n n R} (h:IsUnit M):IsUnit (r.lift M) :=
  h.map r.liftHom
lemma lift_inv {M:Matrix n n R} (h:IsUnit M):r.lift M⁻¹ = (r.lift M)⁻¹:= by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← r.lift_mul,Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h),r.lift_one]
public def liftGL:GL n R →* GL m R:= Units.map r.liftHom
@[simp] lemma coe_liftGL (M:GL n R) :
    (r.liftGL M:Matrix m m R) = r.lift (M:Matrix n n R):= rfl
lemma liftGL_injective:Function.Injective (r.liftGL (R:= R)):= by
  intro x y h
  replace h:= congrArg (fun z:GL m R => (z:Matrix m m R)) h
  exact Units.ext (r.lift_injective h)
end Repeat
end
variable (K n:Type) [Field K] [Fintype n] [DecidableEq n]
public structure Arm where
  cmp:Comparison K n
  grade:n→ ℕ
  tri (v):(cmp.mat v).BlockTriangular grade
  loop:InfinitePlace K→ Set (Matrix n n ℤ)
  loop_tri {v g}:g ∈ loop v→ g.BlockUnitriangular grade
  loop_inv {v g}:g ∈ loop v→ g⁻¹ ∈ loop v
  orient (v:InfinitePlace K) (σ:qbar →+* ℂ) (t:ℕ) [NeZero t] :
    Matrix n n (ZMod t)
  orient_unit (v σ t) [NeZero t]:IsUnit (orient v σ t)
  orient_high (v t) [NeZero t]:orient v (algebraMap qbar ℂ) t = 1
  units:Set (n→ ℤ)
  fixed {a}:a ∈ units→ ∀ v,cmp.mat v *ᵥ (fun j => (a j:ℂ)) = fun j => (a j:ℂ)
  orient_fixed {a}:a ∈ units→ ∀ v σ t [NeZero t],
    orient v σ t *ᵥ (fun j => (a j:ZMod t)) = fun j => (a j:ZMod t)
  span (v):Submodule.span ℤ {x:n→ ℤ |
      ∃ l:List (Matrix n n ℤ),(∀ g ∈ l,g ∈ loop v) ∧
      ∃ a ∈ units,l.prod *ᵥ a = x} = ⊤
variable {K n} {m:Type} [Fintype m] [DecidableEq m]
public structure ArmRepeat (A:Arm K n) (B:Arm K m) extends Repeat A.grade B.grade where
  lift_cmp (v M):lift (A.cmp.mat v * M * (A.cmp.mat v)⁻¹) =
    B.cmp.mat v * lift M * (B.cmp.mat v)⁻¹
  lift_orient (v σ t) [NeZero t] (M) :
    lift ((A.orient v σ t)⁻¹ * M * A.orient v σ t) =
      (B.orient v σ t)⁻¹ * lift M * B.orient v σ t
lemma Arm.conj_tri (A:Arm K n) (v:InfinitePlace K) {M:Matrix n n ℂ}
    (h:M.BlockUnitriangular A.grade) :
    (A.cmp.mat v * M * (A.cmp.mat v)⁻¹).BlockUnitriangular A.grade :=
  h.conj (A.tri v) (A.cmp.unit v)
public structure ArmClass where
  mem:∀ {K:Type} [Field K] [NumberField K],RootI K →
        ∀ {n:Type} [Fintype n] [DecidableEq n],Arm K n→ Prop
public def ArmClass.Le (P Q:ArmClass):Prop :=
  ∀ {K:Type} [Field K] [NumberField K] {i:RootI K}
    {n:Type} [Fintype n] [DecidableEq n] {A:Arm K n},
    P.mem i A→ Q.mem i A
variable [NumberField K]
public def Arm.Lifted (A:Arm K n) (P:ArmClass) (i:RootI K):Prop :=
  ∀ ⦃v g⦄,g ∈ A.loop v →
    ∃ (d:Type) (_:Fintype d) (_:DecidableEq d)
      (B:Arm K d) (_:P.mem i B) (r:ArmRepeat B A),
      ∃ g' ∈ B.loop v,r.lift g' = g
public def Comparison.entryField (c:Comparison K n) (i:RootI K) (v:InfinitePlace K) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (i.embedding v) ∪ {z | ∃ k l,c.mat v k l = z})
public def Generates (P:ArmClass) (z:ℂ):Prop :=
  ∃ k:IntermediateField ℚ ℂ,NumberField k ∧
    ∀ (K:Type) [Field K] [NumberField K] (i:RootI K) (v:InfinitePlace K)
      (f:k →+* K),(∀ x,i.embedding v (f x) = (x:ℂ)) →
      ∃ (d:Type) (_:Fintype d) (_:DecidableEq d)
        (A:Arm K d),P.mem i A ∧ z ∈ A.cmp.entryField i v
omit [DecidableEq n] in
lemma Comparison.entry_mem (c:Comparison K n) (i:RootI K) (v:InfinitePlace K) (k l:n) :
    c.mat v k l ∈ c.entryField i v :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨k,l,rfl⟩)
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Armory.ArcPrimitives
section
section
noncomputable section
namespace OAT.CurvePeriods
open NumberField Arith Arc Matrix
variable {K:Type} [Field K] [NumberField K]
variable {d:Type} [Fintype d] [DecidableEq d]
variable (i:RootI K) (A:Arm K d) (v:InfinitePlace K)
namespace Arm
public def embedded:IntermediateField ℚ ℂ :=
  (i.embedding v).toRatAlgHom.fieldRange
public instance:NumberField (embedded i v) :=
  .of_ringEquiv K _ (AlgEquiv.ofInjective _ (i.embedding v).toRatAlgHom.injective).toRingEquiv
public def endpoint:Endpoint d where
  period σ:= (A.cmp.unit (i.move v (emb σ))).unit
  orient σ n _:= (A.orient_unit v (emb σ) n).unit
public def transition (g:GL d ℤ):Transition d where
  K:= embedded i v
  valid σ:= RootI.Good (emb σ)
  grade:= A.grade
  src:= A.endpoint i v
  dst:= A.endpoint i v
  delta:= 0
  target:= g
  moves σ:= {g' | g'.val ∈ A.loop (i.move v (emb σ))}
variable (σ:GQ)
lemma endpoint_period :
    ((A.endpoint i v).period σ).val = A.cmp.mat (i.move v (emb σ)):= rfl
lemma endpoint_orient (n:ℕ) [NeZero n] :
    ((A.endpoint i v).orient σ n).val = A.orient v (emb σ) n:= rfl
lemma transition_dR (g g':GL d ℤ) :
    ((A.transition i v g).dR σ g').val =
      A.cmp.mat (i.move v (emb σ)) * g'.val.map (Int.castRingHom ℂ) *
        (A.cmp.mat (i.move v (emb σ)))⁻¹:= by
  rw [← endpoint_period]
  simp [Transition.dR,transition]
lemma transition_step (g g':GL d ℤ) (n:ℕ) [NeZero n] :
    ((A.transition i v g).step σ n g').val =
      (A.orient v (emb σ) n)⁻¹ * g'.val.map (Int.castRingHom _) *
        A.orient v (emb σ) n:= by
  rw [← endpoint_orient (i:= i)]
  simp [Transition.step,transition]
public instance (g:GL d ℤ):NumberField (A.transition i v g).K :=
  inferInstanceAs (NumberField (embedded i v))
end Arm
public def ArcPrimitives:ArmClass where
  mem i d _ _ A :=
    ∀ {v} {g:GL d ℤ},g.val ∈ A.loop v→ Available (A.transition i v g) False
public def ArcPrimitivesGenerate:Prop :=
  Curves.periodField ≤ IntermediateField.adjoin qbar {z | Generates ArcPrimitives z}
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Loop.Spec
section
section
noncomputable section
namespace OAT.CurvePeriods.Loop
open NumberField Arith Matrix Pace Bridge
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator
variable {K Y S:Type} [Field K] [NumberField K]
variable [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
variable {L V:ℕ} [NeZero V]
public abbrev State (p:Pace L) (Y S:Type) :=
  (aMask p Y).Idx × (S × Buffer p)
public def cost (p:Pace L):ℝ:= lam L ^ 7 * p.N
public def noise (p:Pace L):ℝ:= exp (-((lam L)⁻¹ ^ 3 * p.N))
public def allowance (p:Pace L) (i:Samples L):ℕ:= ⌊lam L ^ 7 * (p.D i:ℝ)⌋₊
variable (i:RootI K) (A:Arm K Y) (v:InfinitePlace K)
variable (p:Pace L) (f:GL Y (ZMod V) →* Equiv.Perm S)
public def dR (g:GL Y ℤ):Matrix Y Y ℂ :=
  A.cmp.mat v * g.val.map (Int.castRingHom _) * (A.cmp.mat v)⁻¹
public def action (g:GL Y ℤ) :
    Matrix (aMask p Y).Idx (aMask p Y).Idx ℂ :=
  (aMask p Y).yLift (fun _ => (dR A v g)ᵀ)
public def reduce (V:ℕ) (g:GL Y ℤ):GL Y (ZMod V) :=
  GeneralLinearGroup.map (Int.castRingHom _) g
public def step (V:ℕ) [NeZero V] (σ:qbar →+* ℂ) (g:GL Y ℤ) :
    GL Y (ZMod V) :=
  (A.orient_unit v σ V).unit⁻¹ * reduce V g * (A.orient_unit v σ V).unit
omit [NumberField K] in
theorem step_val (σ:qbar →+* ℂ) (g:GL Y ℤ) :
    (step A v V σ g).val =
      (A.orient v σ V)⁻¹ * g.val.map (Int.castRingHom _) * A.orient v σ V:= by
  simp [step,reduce]
omit [NumberField K] in
@[simp] theorem step_high (g:GL Y ℤ) :
    step A v V (algebraMap qbar ℂ) g = reduce V g:= by
  apply Units.ext
  simp [step_val,A.orient_high,reduce]
public def Allowed (h:ℕ) (g:GL Y ℤ):Prop :=
  g.val.BlockUnitriangular A.grade ∧ (∀ x y,(g.val x y).natAbs ≤ h)
public def highSpace (h:ℕ) (s t:S) :
    Submodule ℂ (Matrix (aMask p Y).Idx (aMask p Y).Idx ℂ) :=
  Submodule.span ℂ
    {M | ∃ z,Allowed A h z ∧ s = f (reduce V z) t ∧ M = action A v p z}
public def lowSpace (h:ℕ) (σ:qbar →+* ℂ) (s t:S) :
    Submodule ℂ (Matrix (aMask p Y).Idx (aMask p Y).Idx ℂ) :=
  Submodule.span ℂ
    {M | ∃ z,Allowed A h z ∧ s = f (step A v V σ z) t ∧
      ∃ P Q,Clock.Filtered (allowance p) P ∧ Clock.Filtered (allowance p) Q ∧
        M = P * action A (i.move v σ) p z * Q}
public def target (g:GL Y ℤ):Matrix (State p Y S) (State p Y S) ℂ :=
  action A v p g ⊗ₖ
    ((Matrix.of fun s t => if s = f (reduce V g) t then (1:ℂ) else 0) ⊗ₖ
      (1:Matrix (Buffer p) (Buffer p) ℂ))
public structure Gate (g:GL Y ℤ) (h:ℕ) where
  mat:Matrix (State p Y S) (State p Y S) qbar
  clears:∃ d,Den (cost p) d ∧ ∀ a b,IsIntegral ℤ (d * mat a b)
  house (σ:qbar →+* ℂ):‖mat.map σ‖ ≤ exp (cost p)
  model:Matrix (State p Y S) (State p Y S) ℂ
  high (s t):cut model s t ∈ highSpace A v p f h s.1 t.1
  fault:‖model - target A v p f g‖ ≤ exp (-5 * M p)
  precise:‖mat.map (algebraMap qbar ℂ) - model‖ ≤ noise p
  low (σ:qbar →+* ℂ) (hσ:RootI.Good σ) :
    ∃ N B,
      (∀ s t,cut N s t ∈ lowSpace i A v p f h σ s.1 t.1) ∧
      Factors (exp (-200 * R L) * Fintype.card (State p Y S)) B ∧
      ‖mat.map σ - (N + B)‖ ≤ noise p
variable {i A v p f} in
public def Gate.mono {g:GL Y ℤ} {h h':ℕ}
    (a:Gate i A v p f g h) (hle:h ≤ h') :
    Gate i A v p f g h' :=
  { a with
    high:= by
      intro s t
      refine Submodule.span_mono ?_ (a.high s t)
      rintro X ⟨z,⟨hz,hb⟩,hx⟩
      exact ⟨z,⟨hz,fun x y => (hb x y).trans hle⟩,hx⟩
    low:= by
      intro σ hσ
      obtain ⟨N,B,hN,hB⟩:= a.low σ hσ
      refine ⟨N,B,fun s t => Submodule.span_mono ?_ (hN s t),hB⟩
      rintro X ⟨z,⟨hz,hb⟩,hx⟩
      exact ⟨z,⟨hz,fun x y => (hb x y).trans hle⟩,hx⟩ }
open Filter in
public def Available (g:GL Y ℤ):Prop :=
  ∃ c:ℕ,
    ∀ᶠ L in atTop,∀ᶠ p in fast L,
      ∀ {V:ℕ} [NeZero V],2 ≤ V→ V ≤ Pace.K L (depth L) →
      ∀ {S:Type} [Fintype S] [DecidableEq S] (f:GL Y (ZMod V) →* Equiv.Perm S),
        (∀ s,Function.Injective (fun z => f z s)) →
          Nonempty (Gate i A v p f g (2 ^ (c * R L)))
public def GatePrimitives:ArmClass where
  mem {K} _ _ i d _ _ A :=
    ∀ {v} {g:GL d ℤ},g.val ∈ A.loop v →
      ∀ {Y:Type} [Fintype Y] [DecidableEq Y] {B:Arm K Y} (r:ArmRepeat A B),
        Available i B v (r.liftGL g)
variable {i A v}
theorem available_of_lifted (h:A.Lifted GatePrimitives i)
    {g:GL Y ℤ} (hg:g.val ∈ A.loop v):Available i A v g:= by
  obtain ⟨d,_,_,B,hB,r,M,hM,he⟩:= h hg
  let g':GL d ℤ:= (B.loop_tri hM).isUnit.unit
  rw [← show r.liftGL g' = g from Units.ext he]
  exact hB hM r
end OAT.CurvePeriods.Loop
end
end
end

-- CurvePeriods.Loop.Arc
section
section
namespace OAT.CurvePeriods.Loop
public def ArcLeGate:Prop:= ArcPrimitives.Le GatePrimitives
end OAT.CurvePeriods.Loop
end
end

-- CurvePeriods.Armory.Key
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith
public def KeyFromArm (P:ArmClass):Prop :=
  ∀ (K:Type) [Field K] [NumberField K] (i:RootI K)
    (n:Type) [Fintype n] [DecidableEq n] (A:Arm K n),A.Lifted P i →
    ∀ (d:Type) [Fintype d] [DecidableEq d] (cmp:Comparison K d),
      Projection A.cmp cmp→ Key i cmp
theorem Arm.Lifted.mono {P Q:ArmClass} (h:P.Le Q)
    {K:Type} [Field K] [NumberField K] {i:RootI K}
    {n:Type} [Fintype n] [DecidableEq n] {A:Arm K n} (hA:A.Lifted P i) :
    A.Lifted Q i:= by
  intro v g hg
  obtain ⟨d,fd,dd,B,hB,r,hr⟩:= hA hg
  exact ⟨d,fd,dd,B,h hB,r,hr⟩
theorem KeyFromArm.mono {P Q:ArmClass} (h:P.Le Q) (hQ:KeyFromArm Q) :
    KeyFromArm P :=
  fun K _ _ i n _ _ A hA => hQ K i n A (hA.mono h)
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Swap.Spec
section
section
noncomputable section
namespace OAT.CurvePeriods
public def GateKeyFromArm:Prop :=
  KeyFromArm Loop.GatePrimitives
end OAT.CurvePeriods
end
end
end

-- Arith.Geometry.Transference
section
section
noncomputable section
namespace OAT.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open scoped RealInnerProductSpace
namespace TransferProof
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section Blichfeldt
open MeasureTheory ZSpan
open scoped Pointwise
variable {ι:Type} [Fintype ι] [DecidableEq ι]
private theorem exists_short (e:OrthonormalBasis ι ℝ E) (b:Basis ι ℝ E)
    {r:ℝ} (hr:0 < r) (hd:|e.toBasis.det b| < r ^ finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b),x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E):= by
  borelize E
  let μ:Measure E:= Measure.addHaar
  have hm:MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p:Submodule ℤ E):VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p:Submodule ℤ E):MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt:μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis):= by
    rw [measure_fundamentalDomain b μ e.toBasis,μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x,y,hxy,h⟩:= exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_,⟨_,⟨s,hs,rfl⟩,rfl⟩,_,⟨t,ht,rfl⟩,he⟩:= Set.not_disjoint_iff.mp h
  refine ⟨_,(x-y).property,fun h => sub_ne_zero.mpr hxy (Subtype.ext h),?_⟩
  change y.val + r • t = x.val + r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub,smul_sub]; linear_combination (norm:= abel) -he,
      norm_smul,Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity),← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b:= ∑ _i:ι,(1:ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs:= hs i
  have ht:= ht i
  simp only [e.coe_toBasis_repr_apply,e.repr_apply_apply,Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs,abs_le,inner_sub_right]
  constructor <;> linarith
private theorem dual_basis (e:OrthonormalBasis ι ℝ E) (b:Basis ι ℝ E) :
    ∃ c:Basis ι ℝ E,(∀ i x,⟪c i,x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1:= by
  let D:E ≃ₗ[ℝ] StrongDual ℝ E:= (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c:= b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i:ι) (x:E):⟪c i,x⟫ = b.repr x i:= by
    change D (c i) x = _
    rw [Basis.map_apply,LinearEquiv.trans_apply,D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c,h,?_⟩
  have hd:(e.toBasis.toMatrix c).transpose * e.toBasis.toMatrix b = 1:= by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply,e.repr_apply_apply,real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner,h]
    simp [Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [← abs_mul,Basis.det_apply,Basis.det_apply,← Matrix.det_transpose,
    ← Matrix.det_mul,hd,Matrix.det_one,abs_one]
end Blichfeldt
private def Dual (Γ:Submodule ℤ E) (y:E):Prop :=
  ∀ z ∈ Γ,∃ n:ℤ,⟪y,z⟫ = n
private theorem short_dual [Nontrivial E] (Γ:Submodule ℤ E)
    (hspan:Submodule.span ℝ (Γ:Set E) = ⊤)
    {h:ℝ} (hh:0 < h) (hΓ:∀ x ∈ Γ,x ≠ 0→ 2 * finrank ℝ E < ‖x‖ * h) :
    ∃ y,Dual Γ y ∧ y ≠ 0 ∧ ‖y‖ ≤ h:= by
  have hn:(0:ℝ) < finrank ℝ E:= by exact_mod_cast Module.finrank_pos
  have:DiscreteTopology Γ:= by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2 * finrank ℝ E / h,by positivity,fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have:IsZLattice ℝ Γ:= ⟨hspan⟩
  let b:= Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a:= b.ofZLatticeBasis ℝ Γ
  let e:= stdOrthonormalBasis ℝ E
  let s:= √(finrank ℝ E)
  have hs:0 < s:= by positivity
  have hs':s ^ 2 = (finrank ℝ E:ℝ):= sq_sqrt hn.le
  have hd:(2*s/h) ^ finrank ℝ E ≤ |e.toBasis.det a|:= by
    by_contra! hh'
    obtain ⟨x,hx,hx0,hxn⟩:= exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm,div_mul_cancel₀ _ hh.ne',mul_assoc,← sq,hs']
  obtain ⟨c,hc,hcd⟩:= dual_basis e a
  have hd':|e.toBasis.det c| < (h/s) ^ finrank ℝ E:= by
    by_contra! hh'
    have:= mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd,← mul_pow,show h / s * (2*s/h) = 2 by field_simp] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y,hy,hy0,hyn⟩:= exists_short _ _ (by positivity) hd'
  refine ⟨y,?_,hy0,hyn.trans (div_mul_cancel₀ _ hs.ne').le⟩
  obtain ⟨m,rfl⟩:= (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z:Γ,∃ n:ℤ,⟪∑ i,m i • c i,(z:E)⟫ = n from
    fun z hz => this ⟨z,hz⟩
  intro z
  use ∑ i,m i * b.repr z i
  rw [sum_inner,Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hc,
    b.ofZLatticeBasis_repr_apply ℝ,Int.cast_mul]
omit [FiniteDimensional ℝ E] in
private theorem primitive (Γ:Submodule ℤ E) (hs:Submodule.span ℝ (Γ:Set E) = ⊤)
    {y:E} (hd:Dual Γ y) (hy:y ≠ 0) :
    ∃ w,Dual Γ w ∧ ‖w‖ ≤ ‖y‖ ∧ ∃ z ∈ Γ,⟪w,z⟫ = 1:= by
  let f:= innerₛₗ ℝ y
  let H:= ((f.toAddMonoidHom).comp Γ.toAddSubgroup.subtype).range.comap (Int.castAddHom ℝ)
  obtain ⟨d,hd'⟩:= IsAddCyclic.exists_generator (α:= H)
  obtain ⟨z,hz⟩:= d.property
  change ⟪y,(z:E)⟫ = d.val at hz
  have ha (x:E) (hx:x ∈ Γ):∃ m:ℤ,⟪y,x⟫ = m * (d.val:ℝ):= by
    obtain ⟨n,hn⟩:= hd x hx
    obtain ⟨m,hm⟩:= hd' ⟨n,⟨⟨x,hx⟩,hn⟩⟩
    refine ⟨m,hn.trans ?_⟩
    have hm':n = m * d.val:= congrArg Subtype.val hm.symm
    exact_mod_cast hm'
  have hd0:d.val ≠ 0:= by
    intro h
    have:Submodule.span ℝ (Γ:Set E) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun x hx => by
        obtain ⟨m,hm⟩:= ha x hx
        exact show ⟪y,x⟫ = 0 by simp [hm,h]
    exact hy (inner_self_eq_zero.mp (@this y (by simp [hs])))
  have hd1:1 ≤ |(d.val:ℝ)|:= by exact_mod_cast (show 1 ≤ |d.val| by have:= abs_pos.mpr hd0; omega)
  have hd2:(d.val:ℝ) ≠ 0:= by exact_mod_cast hd0
  refine ⟨(d.val:ℝ)⁻¹ • y,?_,?_,z,z.property,by
    rw [real_inner_smul_left,hz,inv_mul_cancel₀ hd2]⟩
  · intro x hx
    obtain ⟨m,hm⟩:= ha x hx
    exact ⟨m,by rw [real_inner_smul_left,hm]; field_simp⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd1)
open Submodule
private def Near (r:ℝ):= ∃ n:ℤ,|r-n| ≤ 1/8
private def Hyp (n:ℕ) (h:ℝ) (Γ:Submodule ℤ E) (x:E) :=
  ∀ y,Dual Γ y→ ‖y‖^2 ≤ n * h^2→ Near ⟪y,x⟫
private def Claim (h:ℝ) (n:ℕ):Prop :=
  ∀ {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F],finrank ℝ F = n →
  ∀ (Λ:Submodule ℤ F) (u:F),Hyp n h Λ u →
  ∃ z ∈ Λ,‖u-z‖^2 * h^2 ≤ (n:ℝ)^3
variable {n:ℕ} {h:ℝ} {Γ:Submodule ℤ E} {x:E}
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem short_sq (hh:0 < h) {w:E} (hw:‖w‖ ≤ h) :
    ‖w‖^2 ≤ (↑(n+1:ℕ):ℝ) * h^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (le_mul_of_one_le_left (by positivity) (by simp))
omit [FiniteDimensional ℝ E] in
private theorem combine (hh:0 < h) {w:E} (hw:w ≠ 0)
    (ho:‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2 * h^2 ≤ (n:ℝ)^3)
    (hi:|⟪w,x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2 * h^2 ≤ (↑(n+1:ℕ):ℝ)^3:= by
  have hpos:= norm_pos_iff.mpr hw
  have hl:‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n + 1:= by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton,RCLike.ofReal_real_eq_id,norm_smul,
      Real.norm_eq_abs,abs_div,id_eq,abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w),add_mul,← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith
private theorem near_small {r:ℝ} (hn:Near r) (hb:|r| ≤ 1/2):|r| ≤ 1/8:= by
  obtain ⟨m,hm⟩:= hn
  have h:|m| < 1:= by
    have:|(m:ℝ)| < 1:= by rw [abs_le] at hb hm; rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have hm0:m = 0:= by rw [abs_lt] at h; omega
  simpa [hm0] using hm
private theorem project (hh:0 < h) (ih:Claim h n) (hn:finrank ℝ E = n+1)
    (hx:Hyp (n+1) h Γ x) {w:E} (hw:w ≠ 0)
    (he:(w ∈ Γ ∧ ‖w‖ * h ≤ 2 * (n+1)) ∨ (∀ z ∈ Γ,⟪w,z⟫ = 0)) :
    ∃ z ∈ Γ,‖x-z‖^2 * h^2 ≤ (↑(n+1:ℕ):ℝ)^3:= by
  have hpos:= norm_pos_iff.mpr hw
  have:Fact (finrank ℝ E = n+1):= ⟨hn⟩
  let W:= (ℝ ∙ w)ᗮ
  let P:= W.orthogonalProjectionOnto
  let Λ:= Γ.map (P.toLinearMap.restrictScalars ℤ)
  have h₁:Hyp n h Λ (P x):= by
    intro u hu hn
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply hx u.val _ (hn.trans (by gcongr; omega))
    intro z hz
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hu _ ⟨_,hz,rfl⟩
  obtain ⟨_,⟨z,hz,rfl⟩,hb⟩:= ih (finrank_orthogonal_span_singleton hw) _ _ h₁
  change ‖P x - P z‖^2 * _ ≤ _ at hb
  rcases he with ⟨hwΓ,hwh⟩ | he
  · let r:= ⟪w,x-z⟫ / ‖w‖^2
    refine ⟨_,Γ.add_mem hz (Γ.smul_mem (round r) hwΓ),combine hh hw ?_ ?_⟩
    · rwa [map_sub,map_add,map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,smul_zero,add_zero]
    · have hr:r * ‖w‖^2 = ⟪w,x-z⟫:= div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub,inner_sub_right,← hr,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,
        real_inner_self_eq_norm_sq,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r:ℝ)| * (‖w‖ * h) * ‖w‖:= by ring
        _ ≤ 1/2 * (2 * (n+1)) * ‖w‖:= by gcongr; exact abs_sub_round r
        _ = _:= by ring
  · refine ⟨_,hz,combine hh hw (by rwa [map_sub]) ?_⟩
    rw [inner_sub_right,he _ hz,sub_zero]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by simp))
    by_contra! hbig
    have hne:⟪w,x⟫ ≠ 0:= by intro h; rw [h,abs_zero,zero_mul] at hbig; exact hpos.asymm hbig
    let t:= 1/2 / ⟪w,x⟫
    have hd:Dual Γ (t • w):= fun u hu =>
      ⟨0,by rw [real_inner_smul_left,he _ hu,mul_zero,Int.cast_zero]⟩
    have hs:‖t • w‖ ≤ h:= by
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
      field_simp
      linarith
    have hnear:= hx _ hd (short_sq hh hs)
    rw [real_inner_smul_left,div_mul_cancel₀ _ hne] at hnear
    have:= near_small hnear (by norm_num)
    norm_num at this
omit [FiniteDimensional ℝ E] in
private theorem residue (hh:0 < h) (hx:Hyp (n+1) h Γ x)
    {w:E} (hw:Dual Γ w) (hd:|⟪w,x⟫| ≤ 1/8) :
    |⟪w,x⟫| * h ≤ ‖w‖:= by
  by_contra! hbig
  have hd0:0 < |⟪w,x⟫|:= pos_of_mul_pos_left ((norm_nonneg _).trans_lt hbig) hh.le
  let m:= ⌈1/4 / |⟪w,x⟫|⌉
  have hm:1/4 ≤ m * |⟪w,x⟫|:= (div_le_iff₀ hd0).mp (Int.le_ceil _)
  have hm':m * |⟪w,x⟫| ≤ 1/2:= by
    have:((m:ℝ)-1) * |⟪w,x⟫| < 1/4 :=
      (lt_div_iff₀ hd0).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
    linarith
  have hm0:0 < (m:ℝ):= pos_of_mul_pos_left (by linarith:0 < m * |⟪w,x⟫|) hd0.le
  have hd:Dual Γ ((m:ℝ) • w):= by
    intro z hz
    obtain ⟨k,hk⟩:= hw z hz
    use m*k
    rw [real_inner_smul_left,hk,Int.cast_mul]
  have hs:‖(m:ℝ) • w‖ ≤ h:= by
    rw [norm_smul,Real.norm_of_nonneg hm0.le]
    linarith [mul_le_mul_of_nonneg_left hbig.le hm0.le,
      mul_le_mul_of_nonneg_right hm' hh.le]
  have hb:= near_small (hx _ hd (short_sq hh hs))
  rw [real_inner_smul_left,abs_mul,abs_of_pos hm0] at hb
  linarith [hb hm']
private theorem interpolate {t a d:ℝ} (ht:0 ≤ t) (ht':t ≤ 1)
    (hd:|d| ≤ 1/8) (h₁:Near (a + t*d)) (h₂:Near (a + (t-1)*d)):Near a:= by
  obtain ⟨m,hm⟩:= h₁
  have hk:|a+(t-1)*d-m| ≤ 1/8:= near_small (by
      obtain ⟨k,hk⟩:= h₂
      exact ⟨k-m,by rwa [Int.cast_sub,sub_sub_sub_cancel_right]⟩)
    (by rw [abs_le] at *; constructor <;> linarith)
  use m
  rcases le_total d 0 with h|h <;> rw [abs_le] at * <;>
    constructor <;> nlinarith
omit [FiniteDimensional ℝ E] in
private theorem restrict (hx:Hyp (n+1) h Γ x)
    {w z:E} (hw:Dual Γ w) (hs:‖w‖ ≤ h) (hd:|⟪w,x⟫| ≤ 1/8)
    (hz:z ∈ Γ) (ho:⟪w,z⟫ = 1) :
    let W:= (ℝ ∙ w)ᗮ
    Hyp n h (Γ.comap (W.subtype.restrictScalars ℤ)) (W.orthogonalProjectionOnto x):= by
  intro W u hu hn
  have step (s:ℝ) (k:ℤ) (hk:⟪(u:E),z⟫ + s = k) (hs':|s| ≤ 1) :
      Near (⟪(u:E),x⟫ + s*⟪w,x⟫):= by
    rw [← real_inner_smul_left,← inner_add_left]
    apply hx
    · intro v hv
      obtain ⟨m,hm⟩:= hw v hv
      have hv':v - m • z ∈ W:= mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hm,ho]
        ring)
      obtain ⟨l,hl⟩:= hu ⟨_,hv'⟩ (Γ.sub_mem hv (Γ.smul_mem m hz))
      change ⟪(u:E),v - m • z⟫ = _ at hl
      rw [inner_sub_right,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right] at hl
      use l + k*m
      rw [inner_add_left,real_inner_smul_left,hm,Int.cast_add,Int.cast_mul,← hl,← hk]
      ring
    · have hsw:‖s • w‖ ≤ h:= by
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hs
      have:⟪w,(u:E)⟫ = 0:= mem_orthogonal_singleton_iff_inner_right.mp u.property
      rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm w,this,
        mul_zero,mul_zero,add_zero,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hsw 2)
  let k:= ⌈⟪(u:E),z⟫⌉
  let t:= k - ⟪(u:E),z⟫
  have ht:0 ≤ t:= sub_nonneg.mpr (Int.le_ceil _)
  have ht':t ≤ 1:= sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact interpolate ht ht' hd
    (step _ k (by dsimp [t]; ring) (by rwa [abs_of_nonneg ht]))
    (step _ (k-1) (by dsimp [t]; push_cast; ring) (by rw [abs_le]; constructor <;> linarith))
private theorem main (hh:0 < h) (N:ℕ):Claim h N:= by
  induction N with
  | zero =>
      intro E _ _ _ hn Γ x hx
      have:Subsingleton E:= Module.finrank_zero_iff.mp hn
      exact ⟨0,Γ.zero_mem,by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
      intro E _ _ _ hn Γ x hx
      have:Fact (finrank ℝ E = n+1):= ⟨hn⟩
      have:Nontrivial E:= Module.finrank_pos_iff.mp (by rw [hn]; omega)
      by_cases hopen:Submodule.span ℝ (Γ:Set E) ≠ ⊤
      · have horth:= mt orthogonal_eq_bot_iff.mp hopen
        obtain ⟨w,hw,hw0⟩:= exists_mem_ne_zero_of_ne_bot horth
        exact project hh ih hn hx hw0 (.inr fun z hz => by
          rw [real_inner_comm]; exact hw z (subset_span hz))
      rw [not_ne_iff] at hopen
      by_cases hΓ:∀ u ∈ Γ,u ≠ 0→ 2 * finrank ℝ E < ‖u‖ * h
      swap
      · push Not at hΓ
        obtain ⟨u,hu,hu0,hs⟩:= hΓ
        exact project hh ih hn hx hu0 (.inl ⟨hu,by simpa [hn] using hs⟩)
      obtain ⟨y,hd,hy,hys⟩:= short_dual Γ hopen hh hΓ
      obtain ⟨w,hw,hws,z,hz,ho⟩:= primitive Γ hopen hd hy
      have hw0:w ≠ 0:= by rintro rfl; simp at ho
      have hs:= hws.trans hys
      obtain ⟨m,hm⟩:= hx w hw (short_sq hh hs)
      let x':= x - m • z
      have hd:|⟪w,x'⟫| ≤ 1/8:= by
        dsimp [x']
        rwa [inner_sub_right,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,ho,mul_one]
      have hx':Hyp (n+1) h Γ x':= by
        intro u hu hs
        obtain ⟨k,hk⟩:= hx _ hu hs
        obtain ⟨l,hl⟩:= hu _ (Γ.smul_mem m hz)
        exact ⟨k-l,by dsimp [x']; rwa [inner_sub_right,hl,Int.cast_sub,
          sub_sub_sub_cancel_right]⟩
      obtain ⟨u,hu,hb⟩:= ih (finrank_orthogonal_span_singleton hw0) _ _
        (restrict hx' hw hs hd hz ho)
      refine ⟨m • z + (u:E),Γ.add_mem (Γ.smul_mem m hz) hu,?_⟩
      rw [← sub_sub]
      apply combine hh hw0
      · rwa [map_sub,orthogonalProjectionOnto_mem_subspace_eq_self]
      · rw [inner_sub_right,mem_orthogonal_singleton_iff_inner_right.mp u.property,sub_zero]
        exact (residue hh hx' hw hd).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
private theorem euclidean (Γ:Submodule ℤ E) (x:E) (H:ℝ) (hH:0 < H)
    (hx:∀ y,‖y‖ ≤ H→ Dual Γ y→ Near ⟪y,x⟫) :
    ∃ z ∈ Γ,‖z-x‖ ≤ (finrank ℝ E:ℝ)^2 / H:= by
  cases subsingleton_or_nontrivial E
  · exact ⟨0,Γ.zero_mem,by rw [Subsingleton.elim x 0,sub_zero,norm_zero]; positivity⟩
  let n:ℝ:= finrank ℝ E
  have hn:0 < n:= Nat.cast_pos.mpr Module.finrank_pos
  let h:= H / √n
  have he:n * h^2 = H^2:= by
    rw [div_pow,sq_sqrt hn.le]
    field_simp
  have hx':Hyp (finrank ℝ E) h Γ x:= fun y hd hs =>
    hx y ((sq_le_sq₀ (norm_nonneg _) hH.le).mp (hs.trans_eq he)) hd
  obtain ⟨z,hz,hs⟩:= main (by positivity:0 < h) _ rfl Γ x hx'
  refine ⟨z,hz,?_⟩
  change ‖z-x‖ ≤ n^2 / H
  rw [norm_sub_rev,le_div_iff₀ hH,← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow,← he]
  change _ ≤ n^3 at hs
  linear_combination n * hs
private theorem ellipsoid {F:Type} [AddCommGroup F] [Module ℝ F]
    (T:E →ₗ[ℝ] F) (hs:Function.Surjective T)
    (Γ:Submodule ℤ F) (x:F) (H:ℝ) (hH:0 < H)
    (hx:∀ f:Module.Dual ℝ F,(∀ u,f (T u) ≤ H * ‖u‖) →
      (∀ z ∈ Γ,∃ n:ℤ,f z = n)→ Near (f x)) :
    ∃ u,x - T u ∈ Γ ∧ ‖u‖ ≤ (finrank ℝ F:ℝ)^2 / H:= by
  let W:= T.kerᗮ
  let P:= W.orthogonalProjectionOnto
  let S:= T.domRestrict W
  have hp (u:E):S (P u) = T u:= by
    have h:u - W.starProjection u ∈ Wᗮ:= sub_starProjection_mem_orthogonal u
    rw [orthogonal_orthogonal] at h
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact h):T u = T (P u)).symm
  have hb:Function.Bijective S:= by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_,?_⟩
    · exact inner_self_eq_zero.mp (w.property w hw)
    · intro z
      obtain ⟨u,rfl⟩:= hs z
      exact ⟨_,hp u⟩
  let e:= (LinearEquiv.ofBijective _ hb).symm
  let Λ:= Γ.comap (S.restrictScalars ℤ)
  have he (z:F):S (e z) = z:= e.symm_apply_apply z
  obtain ⟨w,hw,hd⟩:= euclidean Λ (e x) H hH (fun y hy hd => by
    apply hx ((innerₛₗ ℝ y).comp e.toLinearMap)
    · intro u
      change ⟪y,e (T u)⟫ ≤ _
      rw [show e (T u) = P u from hb.1 ((he _).trans (hp u).symm),
        inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    · intro z hz
      exact hd _ (show S (e z) ∈ Γ by rwa [he]))
  refine ⟨((e x - w:W):E),?_,?_⟩
  · change x - S (e x - w) ∈ Γ
    rw [map_sub,he,sub_sub_cancel]
    exact hw
  · change ‖e x - w‖ ≤ _
    rwa [e.finrank_eq,norm_sub_rev]
variable {ι κ:Type} [Fintype ι] [Fintype κ]
private theorem dual_dot {K:Type} [Field K] (f:Module.Dual K (ι→ K)) (z:ι→ K) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ z = f z:= by
  have h:∑ i,z i • Pi.single i (1:K) = z:= by ext; simp [Pi.single_apply]
  simpa only [map_sum,map_smul,dotProduct,smul_eq_mul,mul_comm] using congrArg f h
open WithLp
private theorem sup_norm (Γ:Submodule ℤ (ι→ ℝ)) (x:ι→ ℝ) (H:ℝ) (hH:0 < H)
    (hx:∀ y:ι→ ℝ,(∀ i,|y i| ≤ H) →
      (∀ z ∈ Γ,∃ n:ℤ,y ⬝ᵥ z = n)→ Near (y ⬝ᵥ x)) :
    ∃ z ∈ Γ,‖z - x‖ ≤ (Fintype.card ι:ℝ)^2 / H:= by
  let Λ:= Γ.comap ((WithLp.linearEquiv 2 ℝ _).toLinearMap.restrictScalars ℤ)
  have he (y:EuclideanSpace ℝ ι) (z:ι→ ℝ):⟪y,toLp 2 z⟫ = y.ofLp ⬝ᵥ z:= by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  obtain ⟨w,hw,hd⟩:= euclidean Λ (toLp 2 x) H hH (fun y hy hd => by
    rw [he]
    apply hx _ (fun i => (PiLp.norm_apply_le _ _).trans hy)
    intro z hz
    rw [← he]
    exact hd _ hz)
  refine ⟨w.ofLp,hw,?_⟩
  rw [← finrank_euclideanSpace (𝕜:= ℝ)]
  refine le_trans ?_ hd
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (w - toLp 2 x))
open Matrix
private theorem complex_ellipsoid {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T:F →ₗ[ℂ] (ι→ ℂ)) (hs:Function.Surjective T)
    (x:ι→ ℂ) (H:ℝ) (hH:0 < H)
    (hx:∀ p:ι→ ℂ,(∀ i,p i ∈ gaussian) →
      (∀ u,‖p ⬝ᵥ T u‖ ≤ H * ‖u‖)→ p ⬝ᵥ x = 0) :
    ∃ u,(∀ i,x i - T u i ∈ gaussian) ∧ ‖u‖ ≤ (2 * Fintype.card ι:ℝ)^2 / H:= by
  let Γ:= Submodule.pi Set.univ (fun _:ι => gaussian.toAddSubgroup.toIntSubmodule)
  have hn:(finrank ℝ (ι→ ℂ):ℝ) = 2 * Fintype.card ι:= by
    simp [Module.finrank_pi_fintype,mul_comm,
      Module.finrank_eq_card_basis Complex.basisOneI]
  rw [← hn]
  let:= InnerProductSpace.rclikeToReal ℂ F
  have:FiniteDimensional ℝ F:= FiniteDimensional.trans ℝ ℂ F
  apply Exists.imp (fun u h => ⟨fun i => h.1 i trivial,h.2⟩)
    (ellipsoid (T.restrictScalars ℝ) hs Γ x H hH ?_)
  intro f hb hd
  let p:= fun i => f.extendRCLike (Pi.single i 1) (𝕜:= ℂ)
  have hp:= dual_dot (f.extendRCLike (𝕜:= ℂ))
  rw [← f.re_extendRCLike_apply (𝕜:= ℂ),← hp,hx p,map_zero]
  · exact ⟨0,by norm_num⟩
  · intro i
    have he:Pi.single i 1 ∈ Γ:= by
      intro j _
      change (Pi.single i (1:ℂ):ι→ ℂ) j ∈ gaussian
      rw [Pi.single_apply]
      split
      · exact gaussian.one_mem
      · exact gaussian.zero_mem
    obtain ⟨m,hm⟩:= hd _ he
    obtain ⟨n,hn⟩:= hd (Complex.I • Pi.single i 1) (fun j hj =>
      gaussian.mul_mem I_mem_gaussian (he j hj))
    dsimp [p]
    rw [f.extendRCLike_apply]
    change (↑(f _):ℂ) - Complex.I * ↑(f (Complex.I • Pi.single i 1)) ∈ _
    rw [hm,hn,Complex.ofReal_intCast,Complex.ofReal_intCast]
    exact gaussian.sub_mem (intCast_mem gaussian _)
      (gaussian.mul_mem I_mem_gaussian (intCast_mem gaussian _))
  · intro u
    rw [hp]
    have ha:‖f.extendRCLike (T u) (𝕜:= ℂ)‖ ^2 ≤
        H * (‖f.extendRCLike (T u) (𝕜:= ℂ)‖ * ‖u‖):= by
      rw [f.norm_extendRCLike_apply_sq,← map_smul]
      apply (hb _).trans
      rw [norm_smul,Complex.norm_conj]
    nlinarith [show 0 ≤ H * ‖u‖ by positivity]
private theorem torus (X:Matrix ι κ ℂ) (y:ι→ ℂ) (B ε:ℝ)
    (hB:0 < B) (hε:0 < ε)
    (hy:∀ p:ι→ ℂ,(∀ i,p i ∈ gaussian) →
      (∀ i,ε * ‖p i‖ ≤ 100 * ((Fintype.card ι:ℝ)+1)^3) →
      (∀ j,B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι:ℝ)+1)^3) →
      p ⬝ᵥ y = 0) :
    ∃ z:κ→ ℂ,(∀ j,‖z j‖ ≤ B) ∧
      ∀ i,∃ g ∈ gaussian,‖y i - (X *ᵥ z) i - g‖ ≤ ε:= by
  let F:= EuclideanSpace ℂ (ι ⊕ κ)
  let L:F →ₗ[ℂ] (ι→ ℂ):= ⟨⟨fun u i => u (.inl i),by intros; rfl⟩,by intros; rfl⟩
  let R:F →ₗ[ℂ] (κ→ ℂ):= ⟨⟨fun u i => u (.inr i),by intros; rfl⟩,by intros; rfl⟩
  let T:= (ε:ℂ) • L + X.mulVecLin.comp ((B:ℂ) • R)
  have ht (u:F):T u = (ε:ℂ) • L u + X *ᵥ ((B:ℂ) • R u):= rfl
  have hs:Function.Surjective T:= by
    intro v
    refine ⟨toLp 2 (Sum.elim ((ε:ℂ)⁻¹ • v) 0),?_⟩
    change (ε:ℂ) • (ε:ℂ)⁻¹ • v + X *ᵥ ((B:ℂ) • 0) = v
    rw [smul_inv_smul₀ (by exact_mod_cast hε.ne'),smul_zero,mulVec_zero,add_zero]
  let H:= 100 * ((Fintype.card ι:ℝ)+1)^3
  have hH:0 < H:= by positivity
  obtain ⟨u,hu,hd⟩:= complex_ellipsoid T hs y H hH (by
    intro p hp hb
    apply hy p hp
    · intro i
      let v:F:= PiLp.single 2 (.inl i) 1
      have hl:L v = Pi.single i 1:= by
        funext j
        change v (.inl j) = _
        simp [v,PiLp.single_apply,Pi.single_apply]
      have hr:R v = 0:= by
        funext j
        change v (.inr j) = 0
        simp [v]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single,norm_one],mul_one] at hb
      simpa only [ht,hl,hr,smul_zero,mulVec_zero,add_zero,dotProduct_smul,
        dotProduct_single,mul_one,norm_smul,Complex.norm_real,Real.norm_of_nonneg hε.le] using hb
    · intro j
      let v:F:= PiLp.single 2 (.inr j) 1
      have hl:L v = 0:= by
        funext i
        change v (.inl i) = 0
        simp [v]
      have hr:R v = Pi.single j 1:= by
        funext i
        change v (.inr i) = _
        simp [v,PiLp.single_apply,Pi.single_apply]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single,norm_one],mul_one] at hb
      simpa only [ht,hl,hr,smul_zero,zero_add,dotProduct_mulVec,dotProduct_smul,
        dotProduct_single,mul_one,norm_smul,Complex.norm_real,Real.norm_of_nonneg hB.le] using hb)
  have hd':‖u‖ ≤ 1:= by
    refine hd.trans ((div_le_one hH).mpr ?_)
    dsimp [H]
    nlinarith [show (0:ℝ) ≤ (Fintype.card ι:ℝ)^3 by positivity]
  refine ⟨(B:ℂ) • R u,fun j => ?_,fun i => ⟨_,hu i,?_⟩⟩
  · rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hB.le]
    exact mul_le_of_le_one_right hB.le ((PiLp.norm_apply_le u (.inr j)).trans hd')
  · rw [ht,Pi.add_apply,sub_sub_sub_cancel_left,add_sub_cancel_right,Pi.smul_apply,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u (.inl i)).trans hd')
end TransferProof
theorem TransferLaws.assemblyStep:TransferLaws where
  euclidean:= TransferProof.euclidean
  real:= TransferProof.sup_norm
  torus:= TransferProof.torus
end OAT.Arith
end
end
end

-- Tensor.Dual.Probe
section
section
noncomputable section
namespace OAT.Tensor.Dual
public structure Probe (I:Type) [Fintype I]
    (target:I→ ℤ) (cheap:∀ n:ℕ,((Fin n→ I)→ ℂ)→ Prop) (B H:ℝ) where
  n:ℕ
  pos:0 < n
  f:(Fin n→ I)→ ℤ
  small (w:Fin n→ I):|(f w:ℝ)| ≤ (2:ℝ) ^ (H * n)
  nonzero:f ⬝ᵥ (fun w => ∏ k,target (w k)) ≠ 0
  annihilate (x:(Fin n→ I)→ qbar)
      (sym:∀ (σ:Equiv.Perm (Fin n)) (w:Fin n→ I),x (w ∘ σ) = x w)
      (integral:∀ w,IsIntegral ℤ (x w))
      (house:∀ (σ:qbar →+* ℂ) w,‖σ (x w)‖ ≤ (2:ℝ) ^ (B * n))
      (cheaply:∀ (σ:qbar →+* ℂ),cheap n (σ ∘ x)) :
    (fun w => (f w:qbar)) ⬝ᵥ x = 0
end OAT.Tensor.Dual
end
end
end

-- Tensor.Dual.Separation
section
noncomputable section
namespace OAT.Tensor.Dual
variable {I:Type} [Fintype I]
section Arithmetic
open NumberField
variable {K:Type} [Field K] [NumberField K]
omit [Fintype I] in
lemma coeff_mem (S:Submodule ℂ (I→ ℂ)) (x:I→ 𝓞 K)
    (hx:∀ σ:K →+* ℂ,(fun i => σ (x i)) ∈ S)
    (j:Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j:ℂ)) ∈ S:= by
  classical
  let a:= (integralBasis K).traceDual j
  have eq:(fun i => ((RingOfIntegers.basis K).repr (x i) j:ℂ)) =
      ∑ σ:K →ₐ[ℚ] ℂ,σ a • (fun i => σ (x i)):= by
    funext i
    have h:= (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual,integralBasis_repr_apply,
      Algebra.traceForm_apply,mul_comm] at h
    have h':= congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)
lemma annihilate_integral (S:Submodule ℂ (I→ ℂ))
    (f:I→ ℤ) (m:ℤ) (hm:0 < m)
    (div:∀ z:I→ ℤ,(fun i => (z i:ℂ)) ∈ S→ m ∣ f ⬝ᵥ z)
    (g:I→ ℝ)
    (dot:∀ z:I→ ℤ,(fun i => (z i:ℂ)) ∈ S →
      ((f ⬝ᵥ z:ℤ):ℝ) = g ⬝ᵥ fun i => (z i:ℝ))
    (x:I→ K) (int:∀ i,IsIntegral ℤ (x i))
    (hx:∀ σ:K →+* ℂ,(fun i => σ (x i)) ∈ S)
    (small:∀ σ:K →+* ℂ,‖∑ i,(g i:ℂ) * σ (x i)‖ < m) :
    ∑ i,(f i:K) * x i = 0:= by
  let y (i):𝓞 K:= ⟨x i,int i⟩
  have:∃ b:𝓞 K,∑ i,f i • y i = m • b:= by
    let e:= (RingOfIntegers.basis K).equivFun
    have hd (j):m ∣ e (∑ i,f i • y i) j:= by
      rw [map_sum,Finset.sum_apply]
      simp only [map_smul,Pi.smul_apply,smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e,Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c,e.injective ?_⟩
    rw [map_smul,e.apply_symm_apply]
    exact funext hc
  obtain ⟨b,hb⟩:= this
  have eq:∑ i,(f i:K) * x i = (m:K) * b:= by
    have h:= congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul,map_sum,map_mul,map_intCast] at h
    exact h
  suffices b = 0 by rw [eq,this]; simp
  by_contra hn
  obtain ⟨σ,hσ⟩:= exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree:(∑ i,(f i:ℂ) * σ (x i)) = ∑ i,(g i:ℂ) * σ (x i):= by
    let B:= RingOfIntegers.basis K
    have expn (i):σ (x i) = ∑ j,(B.repr (y i) j:ℂ) * σ (B j):= by
      have h:= congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum,zsmul_eq_mul,map_mul,map_intCast] at h
      exact h
    simp only [expn,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul,← Finset.sum_mul]
    congr 1
    have h:= congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e:(∑ i,(f i:ℂ) * σ (x i)) = (m:ℂ) * σ b:= by
    simpa only [map_sum,map_mul,map_intCast] using congrArg σ eq
  rw [e,norm_mul,Complex.norm_intCast,abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ
set_option synthInstance.maxHeartbeats 80000 in
lemma annihilate_atom (S:Submodule ℂ (I→ ℂ))
    (f:I→ ℤ) (m:ℤ) (hm:0 < m)
    (div:∀ z:I→ ℤ,(fun i => (z i:ℂ)) ∈ S→ m ∣ f ⬝ᵥ z)
    (g:I→ ℝ)
    (dot:∀ z:I→ ℤ,(fun i => (z i:ℂ)) ∈ S →
      ((f ⬝ᵥ z:ℤ):ℝ) = g ⬝ᵥ fun i => (z i:ℝ))
    (x:I→ qbar) (int:∀ i,IsIntegral ℤ (x i))
    (hx:∀ σ:qbar →+* ℂ,(σ ∘ x) ∈ S)
    (small:∀ σ:qbar →+* ℂ,‖∑ i,(g i:ℂ) * σ (x i)‖ < m) :
    (fun i => (f i:qbar)) ⬝ᵥ x = 0:= by
  let E:= IntermediateField.adjoin ℚ (Set.range x)
  have fd:FiniteDimensional ℚ E:= IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have:NumberField E:= @NumberField.mk _ _ _ fd
  let y:I→ E:= fun i => ⟨x i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have ext (σ:E →+* ℂ):∃ τ:qbar →+* ℂ,∀ i,σ (y i) = τ (x i):= by
    let:= σ.toAlgebra
    have:Algebra.IsAlgebraic E qbar:= Algebra.IsAlgebraic.tower_top (K:= ℚ) E
    let g:qbar →ₐ[E] ℂ:= IsAlgClosed.lift
    exact ⟨g.toRingHom,fun i => (g.commutes (y i)).symm⟩
  have h:∑ i,(f i:E) * y i = 0:= by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ,ht⟩:= ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ,ht⟩:= ext σ
      simp only [ht]
      exact small τ
  have h':= congrArg E.val h
  simp only [map_sum,map_mul,map_intCast,map_zero] at h'
  exact h'
end Arithmetic
omit [Fintype I] in
lemma points_zero (T:Submodule ℂ (I→ ℂ)) :
    (fun i => ((0:I→ ℤ) i:ℂ)) ∈ T:= by
  simp only [Pi.zero_apply,Int.cast_zero]
  exact T.zero_mem
lemma points_retract (T:Submodule ℂ (I→ ℂ)) :
    ∃ p:(I→ ℤ) →ₗ[ℤ] (I→ ℤ),(∀ z,(fun i => (p z i:ℂ)) ∈ T) ∧
      ∀ z,(fun i => (z i:ℂ)) ∈ T→ p z = z:= by
  let c:(I→ ℤ) →ₗ[ℤ] (I→ ℂ) :=
    ⟨⟨fun z i => z i,by intros; ext; simp⟩,by intros; ext; simp⟩
  let q:= T.mkQ.restrictScalars ℤ ∘ₗ c
  have:Module.IsTorsionFree ℤ ((I→ ℂ) ⧸ T):= Module.IsTorsionFree.trans ℂ
  obtain ⟨g,hg⟩:= q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z):q.rangeRestrict z = 0 ↔ (fun i => (z i:ℂ)) ∈ T:= by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict,fun z => (ker _).mp ?_,fun z hz => ?_⟩
  · rw [LinearMap.sub_apply,map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]
lemma extend_integer (T:Submodule ℂ (I→ ℂ)) (g:I→ ℝ)
    (int:∀ z:I→ ℤ,(fun i => (z i:ℂ)) ∈ T →
      ∃ a:ℤ,(g ⬝ᵥ fun i => (z i:ℝ)) = a) :
    ∃ f:I→ ℤ,∀ z:I→ ℤ,(fun i => (z i:ℂ)) ∈ T →
      ((f ⬝ᵥ z:ℤ):ℝ) = g ⬝ᵥ fun i => (z i:ℝ):= by
  classical
  obtain ⟨p,hp,hp'⟩:= points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f,fun z hz => ?_⟩
  have e:∑ i,z i • p (Pi.single i 1) = z:= by
    simp only [← map_smul,← map_sum]
    rw [show ∑ i,z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct,Int.cast_sum,Int.cast_mul,← hf,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
public def mesh (S T:Submodule ℂ (I→ ℂ)) (D Q:ℤ):AddSubgroup (I→ ℝ) where
  carrier:= {x | ∃ z d:I→ ℤ,(fun i => (z i:ℂ)) ∈ S ∧ (fun i => (d i:ℂ)) ∈ T ∧
    ∀ i,x i = (z i:ℝ) / D + Q * d i}
  zero_mem':= ⟨0,0,points_zero _,points_zero _,by simp⟩
  add_mem':= by
    rintro x y ⟨z,d,hz,hd,hx⟩ ⟨w,c,hw,hc,hy⟩
    refine ⟨z+w,d+c,?_,?_,?_⟩
    · simp only [Pi.add_apply,Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply,Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply,Int.cast_add,hx,hy,add_div]
      ring
  neg_mem':= by
    rintro x ⟨z,d,hz,hd,hx⟩
    refine ⟨-z,-d,?_,?_,?_⟩
    · simp only [Pi.neg_apply,Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply,Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply,Int.cast_neg,hx]
      ring
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T:Submodule ℂ (I→ ℂ)) (sub:S ≤ T) (Y:I→ ℝ)
    (D Q:ℤ) (hD:0 < D) (hQ:0 < Q)
    (H B:ℝ) (hH:0 < H)
    (hgap:(Fintype.card I:ℝ) * H * B < D)
    (hfar:¬ ∃ z d:I→ ℤ,(fun i => (z i:ℂ)) ∈ S ∧ (fun i => (d i:ℂ)) ∈ T ∧
      ∀ i,|Y i - z i / D - Q * d i| ≤ (Fintype.card I:ℝ)^2/H) :
    ∃ (f:I→ ℤ) (g:I→ ℝ),(∀ i,|g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z:I→ ℤ,(fun i => (z i:ℂ)) ∈ T →
        ((f ⬝ᵥ z:ℤ):ℝ) = g ⬝ᵥ fun i => (z i:ℝ)) ∧
      ∀ x:I→ qbar,(∀ i,IsIntegral ℤ (x i)) →
        (∀ (σ:qbar →+* ℂ) i,‖σ (x i)‖ ≤ B) →
        (∀ σ:qbar →+* ℂ,σ ∘ x ∈ S) →
        (fun i => (f i:qbar)) ⬝ᵥ x = 0:= by
  classical
  have Dpos:0 < (D:ℝ):= by exact_mod_cast hD
  have Qpos:0 < (Q:ℝ):= by exact_mod_cast hQ
  obtain ⟨y,hy,hdual,hnon⟩:∃ y:I→ ℝ,(∀ i,|y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q,∃ a:ℤ,y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0:= by
    by_contra! bad
    obtain ⟨x,⟨z,d,hz,hd,heq⟩,hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0,by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z,d,hz,hd,fun i => ?_⟩
    rw [sub_sub,← heq,abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  let g:= (Q:ℝ) • y
  have hsmall (i):|g i| ≤ Q * H:= by
    simp only [g,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f,dot⟩:= extend_integer T g fun z hz => by
    simp only [g,smul_dotProduct,← dotProduct_smul]
    exact hdual _ ⟨0,z,points_zero _,hz,by simp⟩
  refine ⟨f,g,hsmall,?_,dot,?_⟩
  · unfold g
    rw [smul_dotProduct,smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm:(D:ℝ)⁻¹ • (fun i => (z i:ℝ)) ∈ mesh S T D Q :=
      ⟨z,0,hz,points_zero _,by simp [div_eq_inv_mul]⟩
    obtain ⟨a,ha⟩:= hdual _ hm
    rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a,?_⟩
    apply_fun (fun z:ℤ => (z:ℝ))
    · simp only [dot z (sub hz),g,smul_dotProduct,ha,smul_eq_mul,Int.cast_mul,mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i:I,Q * H * B:= by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I:ℝ) * H * B):= by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
      _ < _:= mul_lt_mul_of_pos_left hgap Qpos
theorem mesh_separate [Arith.TransferLaws]
    (S:Submodule ℂ (I→ ℂ)) (Y:I→ ℤ)
    (D Q:ℤ) (hD:0 < D) (hQ:0 < Q)
    (H B:ℝ) (hH:0 < H)
    (hgap:(Fintype.card I:ℝ) * H * B < D)
    (hfar:¬ ∃ z d:I→ ℤ,(fun i => (z i:ℂ)) ∈ S ∧
      ∀ i,|(Y i:ℝ) - z i / D - Q * d i| ≤ (Fintype.card I:ℝ)^2/H) :
    ∃ f:I→ ℤ,(∀ i,|(f i:ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x:I→ qbar,(∀ i,IsIntegral ℤ (x i)) →
        (∀ (σ:qbar →+* ℂ) i,‖σ (x i)‖ ≤ B) →
        (∀ σ:qbar →+* ℂ,σ ∘ x ∈ S) →
        (fun i => (f i:qbar)) ⬝ᵥ x = 0:= by
  classical
  obtain ⟨f,g,hsmall,hnon,dot,ann⟩:= mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i:ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z,d,hz,-,he⟩; exact hfar ⟨z,d,hz,he⟩)
  refine ⟨f,?_,?_,ann⟩
  · intro i
    have:(f i:ℝ) = g i:= by
      simpa [dotProduct,Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon
end OAT.Tensor.Dual
end
end

-- Tensor.Dual.SplitPowerEval
section
section
noncomputable section
namespace OAT.Tensor.Dual
variable {I:Type*} {n:ℕ}
namespace PairVanishes
variable [Finite I] {f:(Fin n→ I)→ ℤ} {θ:ℝ} {σ K:Type*} [Field K]
open MvPolynomial
lemma of_zcl (a b:I→ MvPolynomial σ K) {S:Set (σ→ K)}
    (h:∀ y ∈ S,PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x:σ→ K} (hx:x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b):= by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj
lemma of_zcl_left {a b:I→ K} {S:Set (I→ K)}
    (ha:a ∈ zcl S) (h:∀ x ∈ S,PairVanishes f θ x b) :
    PairVanishes f θ a b:= by
  simpa [Function.comp_def] using of_zcl (f:= f) (θ:= θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha
lemma of_zcl_right {a b:I→ K} {S:Set (I→ K)}
    (hb:b ∈ zcl S) (h:∀ y ∈ S,PairVanishes f θ a y) :
    PairVanishes f θ a b:= by
  simpa [Function.comp_def] using of_zcl (f:= f) (θ:= θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb
lemma of_grid {a b:I→ MvPolynomial σ K} (s:σ→ Set K) (hs:∀ i,(s i).Infinite)
    (h:∀ x:σ→ K,(∀ i,x i ∈ s i)→ PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b:= by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot,map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj
lemma of_roots [CharZero K] [IsAlgClosed K] {a b:I→ MvPolynomial σ K}
    (h:∀ x:σ→ K,(∀ i,IsOfFinOrder (x i))→ PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h
lemma of_roots_map [CharZero K] [IsAlgClosed K] {R:Type*} [CommRing R]
    (φ:R →+* K) (hi:Function.Injective φ) {a b:I→ MvPolynomial σ R}
    (h:∀ x:σ→ K,(∀ i,IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b:= by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def,eval_map] using h x hx
end PairVanishes
open Finset
lemma isIntegral_splitPower {R A:Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b:I→ A} (ha:∀ x,IsIntegral R (a x)) (hb:∀ x,IsIntegral R (b x))
    (j:ℕ) (i:Fin n→ I) :
    IsIntegral R (splitPower n j a b i):= by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)
lemma norm_splitPower_le_bits {K:Type*} [NormedField K] {a b:I→ K} {B:ℝ}
    (ha:∀ x,‖a x‖ ≤ (2:ℝ)^B) (hb:∀ x,‖b x‖ ≤ (2:ℝ)^B)
    (j:ℕ) (i:Fin n→ I) :
    ‖splitPower n j a b i‖ ≤ (2:ℝ)^((B+1)*n):= by
  rw [splitPower_sum_ite,Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num),Real.rpow_one,mul_pow,mul_comm]
  apply (norm_sum_le_of_le _ (n:= fun _ ↦ ((2:ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j:ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2:ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h:(∏ _k:Fin n,(2:ℝ)^B) = ((2:ℝ)^B)^n:= by simp
    rw [← h]
    apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _
open Polynomial
variable [Finite I]
section
variable {R:Type*} [CommRing R]
lemma splitDot_eq_coeff (f:(Fin n→ I)→ ℤ) (j:ℕ) (a b:I→ R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X:R[X]) • (C ∘ b)) 0).coeff j:= by
  let:= Fintype.ofFinite I
  rw [splitDot_zero,finsetSum_coeff,splitDot_sum]
  simp [splitPower]
lemma splitDot_add (f:(Fin n→ I)→ ℤ) (a b:I→ R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1),splitDot f k a b:= by
  let P:= splitDot f 0 (C ∘ a + (X:R[X]) • (C ∘ b)) 0
  have hcoeff (j):P.coeff j = splitDot f j a b:= (splitDot_eq_coeff ..).symm
  have hd:P.natDegree < n + 1:= by
    rw [Nat.lt_succ_iff,natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff,splitDot_of_lt f hj]
  have heval:(evalRingHom 1) P = splitDot f 0 (a + b) 0:= by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval,coe_evalRingHom,eval_eq_sum_range' hd]
  simp [hcoeff]
lemma splitDot_translate (f:(Fin n→ I)→ ℤ) (j:ℕ) (a e b:I→ R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X:R[X]) • (C ∘ b))).coeff j:= by
  have h:C ∘ (a + e) = C ∘ a + C ∘ e:= by funext; simp
  rw [splitDot_eq_coeff,h,add_assoc,splitDot_add,finsetSum_coeff]
lemma PairVanishes.add_base {f:(Fin n→ I)→ ℤ} {θ:ℝ} {a b:I→ R}
    (h:PairVanishes f θ a b) (t:R) :
    PairVanishes f θ a (b + t • a):= by
  intro j hj
  have hf:C ∘ a + (X:R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X:R[X]) • (C ∘ b):= by
    funext
    simp
    ring
  rw [splitDot_eq_coeff,hf,splitDot_add,finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right,splitDot_smul_left,← map_splitDot,coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl
lemma coeff_splitDot (f:(Fin n→ I)→ ℤ) (k j:ℕ) (a e b:I→ R)
    [Fintype (Fin n→ I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X:R[X]) • (C ∘ b))).coeff j =
      ∑ i,(f i:R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j,(∏ l ∈ t,b (i l)) * ∏ l ∈ s \ t,e (i l)) *
          ∏ l ∈ univ \ s,a (i l):= by
  simp only [splitDot_sum,splitPower_sum,Pi.add_apply,Pi.smul_apply,Function.comp_apply,
    smul_eq_mul,finsetSum_coeff,coeff_intCast_mul,← _root_.map_prod C,coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i:R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]
end
lemma PairVanishes.rev_dir {K:Type*} [Field K] [Infinite K] {f:(Fin n→ I)→ ℤ}
    {θ:ℝ} {a b e:I→ K} (h:∀ t:K,PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X:K[X]) • (C ∘ b)):= by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0:K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h':PairVanishes f θ a (e + z • b):= by
    simpa [smul_add,smul_smul,hz,add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _
end OAT.Tensor.Dual
end
end
end

-- Tensor.Dual.LaurentSpec
section
section
noncomputable section
namespace OAT.Tensor.Dual
public structure LaurentLift (I X:Type) extends EntryLift I X where
  degree:X→ ℤ
namespace LaurentLift
variable {I X:Type} (E:LaurentLift I X)
public def eval (t:ℂ) (T:I→ ℂ):X→ ℂ :=
  fun x => t ^ E.degree x * E.sign x * T (E.row x)
public def leading (T:I→ ℂ):X→ ℂ :=
  fun x => if E.degree x = 0 then E.sign x * T (E.row x) else 0
public def Price (L:Layout Plane X) (T:I→ ℂ) (p:ℝ):Prop :=
  ∀ t:ℂ,t ≠ 0→ TP L (E.eval t T) p
end LaurentLift
public class LaurentMultiplicity:Prop where
  lift {I X:Type} [Finite I] {L:Layout Plane X}
      {E:LaurentLift I X} {Y:I→ ℤ} {w:ℝ}
      (hdeg:∀ x,E.degree x < 0→ E.sign x * Y (E.row x) = 0)
      (hY:IsTarget L (E.leading fun i => Y i) w)
      (hwidth:Width L.supp 100)
      {B h g d θ:ℝ} (hB:100 ≤ B)
      (hI:(Nat.card I:ℝ) ≤ (2:ℝ) ^ B)
      (hX:(Nat.card X:ℝ) ≤ (2:ℝ) ^ B)
      (hg:0 < g) (hgd:g ≤ d) (hd:1 ≤ d) (hdh:d ≤ h)
      (hexpensive:∀ T:I→ ℂ,E.Price L T (w + h))
      (hθ:0 ≤ θ) (hθ':θ ≤ 1/2)
      (hrate:2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n:ℕ in Filter.atTop,∃ f:(Fin n→ I)→ ℤ,
      (∀ i,|(f i:ℝ)| ≤ (2:ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b:I→ qbar,Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b→ PairVanishes f θ a b
theorem multiplicity_of_laurentMultiplicity [LaurentMultiplicity]:Multiplicity:= by
  constructor
  intro I X _ L E Y w hY hw B h g d θ hB hI hX hg hgd hd hdh hexp hθ hθ' hrate
  let E':LaurentLift I X:= ⟨E,fun _ => 0⟩
  have lead (T):E'.leading T = E.act T:= by
    funext; simp [LaurentLift.leading,EntryLift.act,E']
  have price:E'.Price L = fun T => TP L (E.act T):= by
    have eq (t T):E'.eval t T = E.act T:= by
      funext; simp [LaurentLift.eval,EntryLift.act,E']
    funext T p
    unfold LaurentLift.Price
    simp only [eq]
    exact propext ⟨fun h => h _ one_ne_zero,fun h _ _ => h⟩
  rw [← price]
  exact LaurentMultiplicity.lift (by simp [E']) (by rwa [lead]) hw hB hI hX hg hgd hd hdh
    (by rwa [price]) hθ hθ' hrate
end OAT.Tensor.Dual
end
end
end

-- Tensor.Dual.Multiplicity
section
noncomputable section
namespace OAT.Tensor.Dual
open Filter
variable {I X:Type} {L:Layout Plane X}
variable {E:LaurentLift I X} {n:ℕ}
lemma extract_zero {J:Type} [Finite J] (deg:J→ ℤ)
    (S:Submodule ℂ (J→ ℂ))
    (x:J→ ℂ) (hx:∀ t:ℂ,t ≠ 0→ (fun i => t ^ deg i * x i) ∈ S) :
    (fun i => if deg i = 0 then x i else 0) ∈ S:= by
  let:= Fintype.ofFinite J
  suffices h:∀ s:Finset ℤ,(∀ i,deg i ≠ 0→ deg i ∉ s→ x i = 0) →
      (fun i => if deg i = 0 then x i else 0) ∈ S from
    h (Finset.univ.image deg) (fun i _ hi => (hi (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim)
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    convert hx 1 one_ne_zero using 1
    funext i
    simp
    exact fun h => (hs i h (by simp)).symm
  | @insert d s _ ih =>
    intro hs
    by_cases hd:d = 0
    · exact ih x hx fun i h hi => hs i h (by simpa [hd,h])
    let a:= (1 - (2:ℂ)^d)⁻¹
    let y (i):= a * ((2:ℂ)^deg i - 2^d) * x i
    have ne:1 - (2:ℂ)^d ≠ 0:= by
      have h:= (zpow_right_strictMono₀ (by norm_num:(1:ℝ)<2)).injective.ne (Ne.symm hd)
      simpa using (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))
    have eq:(fun i => if deg i = 0 then x i else 0) =
        (fun i => if deg i = 0 then y i else 0):= by
      funext i
      split
      · next h =>
          unfold y a
          rw [h,zpow_zero,inv_mul_cancel₀ ne,one_mul]
      · rfl
    rw [eq]
    refine ih y ?_ ?_
    · intro t ht
      convert S.smul_mem a (S.sub_mem (hx (t*2) (mul_ne_zero ht (by norm_num)))
        (S.smul_mem ((2:ℂ)^d) (hx t ht))) using 1
      funext i
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_zpow,y]
      ring
    · intro i hi hi'
      by_cases he:deg i = d
      · simp [y,he]
      · simp [y,hs i hi (by simpa [he])]
namespace LaurentLift
variable (E) (n)
public def grade (x:Fin n→ X):ℤ:= ∑ k,E.degree (x k)
public def power (t:ℂ):((Fin n→ I)→ ℂ) →ₗ[ℂ] ((Fin n→ X)→ ℂ) where
  toFun T x:= t ^ E.grade n x * (((tpow E.sign n x:ℤ):ℂ) * T (E.row ∘ x))
  map_add' _ _:= by ext; simp [mul_add]
  map_smul' _ _:= by ext; simp; ring
lemma power_apply (t T x) :
    E.power n t T x =
      t ^ E.grade n x * (((tpow E.sign n x:ℤ):ℂ) * T (E.row ∘ x)):= rfl
lemma power_tpi {t:ℂ} (ht:t ≠ 0) (F:Fin n→ I→ ℂ) :
    E.power n t (tpi F) = tpi fun k => E.eval t (F k):= by
  funext
  have h (f:Fin n→ ℤ) (s:Finset (Fin n)):t^(∑ i ∈ s,f i) = ∏ i ∈ s,t^(f i):= by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ ht,ih]
  simp [power_apply,eval,grade,Finset.prod_mul_distrib,
    h,mul_assoc]
lemma power_tpow {t:ℂ} (ht:t ≠ 0) (T) :
    E.power n t (tpow T n) = tpow (E.eval t T) n :=
  power_tpi _ _ ht _
lemma power_symmetric (t) {T} (hT:IsSymmetric T) :
    IsSymmetric (E.power n t T):= by
  intro σ x
  simp only [power_apply,grade]
  rw [isSymmetric_tpow E.sign n σ x,← Function.comp_assoc,hT σ]
  rw [← Equiv.sum_comp σ (fun k => E.degree (x k))]
  rfl
public def leadingSign (x:Fin n→ X):ℤ :=
  if E.grade n x = 0 then tpow E.sign n x else 0
public def extract:((Fin n→ I)→ ℂ) →ₗ[ℂ] ((Fin n→ X)→ ℂ) where
  toFun T x:= E.leadingSign n x * T (E.row ∘ x)
  map_add' _ _:= funext fun _ => mul_add ..
  map_smul' _ _:= funext fun _ => mul_left_comm ..
lemma extract_apply (T x) :
    E.extract n T x = E.leadingSign n x * T (E.row ∘ x):= rfl
lemma extract_mem [Finite X] (S:Submodule ℂ ((Fin n→ X)→ ℂ))
    {T} (h:∀ t:ℂ,t ≠ 0→ E.power n t T ∈ S) :
    E.extract n T ∈ S:= by
  simpa only [show E.extract n T = _ from funext (E.extract_apply n T),leadingSign,
    apply_ite ((↑):ℤ→ ℂ),ite_mul,Int.cast_zero,zero_mul] using
    extract_zero (E.grade n) S
      (fun x => ((tpow E.sign n x:ℤ):ℂ) * T (E.row ∘ x)) h
lemma norm_extract_le (T) (x) :
    ‖E.extract n T x‖ ≤ ‖T (E.row ∘ x)‖:= by
  rw [extract_apply,norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  suffices |E.leadingSign n x| ≤ 1 by exact_mod_cast this
  unfold leadingSign
  split
  · rw [tpow_apply,Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => E.bound _)
  · simp
lemma extract_tpow (Y:I→ ℤ)
    (hdeg:∀ x,E.degree x < 0→ E.sign x * Y (E.row x) = 0) :
    E.extract n (tpow (fun i => (Y i:ℂ)) n) = tpow (E.leading fun i => Y i) n:= by
  funext x
  simp only [extract_apply,leadingSign,tpow_apply,Function.comp_apply,
    apply_ite ((↑):ℤ→ ℂ),ite_mul,Int.cast_zero,zero_mul,Int.cast_prod,
    ← Finset.prod_mul_distrib,leading]
  by_cases hz:∀ i,E.degree (x i) = 0
  · simp [grade,hz]
  push Not at hz
  obtain ⟨i,hi⟩:= hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f:= fun k =>
    if E.degree (x k) = 0 then (E.sign (x k):ℂ) * Y (E.row (x k)) else 0) (if_neg hi)]
  split
  · next hg =>
      obtain ⟨j,hj⟩:∃ j,E.degree (x j) < 0:= by
        by_contra! nn
        exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp hg i (Finset.mem_univ i))
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact_mod_cast hdeg _ hj
  · rfl
end LaurentLift
lemma eventually_extract [Finite X] (E:LaurentLift I X)
    (hwidth:Width L.supp 100) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,∀ (p:ℝ) (A:Set ((Fin n→ I)→ ℂ)),
      (∀ T ∈ A,IsSymmetric T) →
      (∀ T ∈ A,∀ t,t ≠ 0→ TP (L.pow n) (E.power n t T) p) →
      ∀ U ∈ Submodule.span ℂ A,TP (L.pow n) (E.extract n U) (p + ε*n):= by
  filter_upwards [eventually_tp_span (S:= Plane) (I:= X) hwidth.nonneg hε] with n hn
  intro p A hs ht U hu
  let B:= {V | IsSymmetric V ∧ TP (L.pow n) V p}
  refine hn _ (L.pow n) (hwidth.subset (L.supp_pow _)) LinearMap.id p B
    (fun _ h => h.1) (fun _ h => h.2) (E.extract n U) ?_
  have h:Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap (E.extract n) :=
    Submodule.span_le.mpr fun T hT => E.extract_mem n (Submodule.span ℂ B) (T:= T) fun t hne =>
      Submodule.subset_span ⟨E.power_symmetric n t (hs T hT),ht T hT t hne⟩
  exact h hu
public def cheapTest (L:Layout Plane X) (E:LaurentLift I X) (w g:ℝ)
    (n:ℕ) (T:(Fin n→ I)→ ℂ):Prop :=
  ∀ t,t ≠ 0→ TP (L.pow n) (E.power n t T) ((w - g/2)*n)
public def cheapSpan (L:Layout Plane X) (E:LaurentLift I X) (w g:ℝ)
    (n:ℕ):Submodule ℂ ((Fin n→ I)→ ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}
lemma symmetric_of_close {a:(Fin n→ I)→ ℂ} {d:(Fin n→ I)→ ℤ}
    (hs:IsSymmetric a) (hc:∀ i,‖a i - d i‖ < 1/2) :
    IsSymmetric (fun i => (d i:ℂ)):= by
  intro σ i
  have h:‖(d (i ∘ σ):ℂ) - d i‖ < 1:= by
    calc
      _ ≤ ‖(d (i ∘ σ):ℂ) - a (i ∘ σ)‖ + ‖a (i ∘ σ) - d i‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ < 1/2 + 1/2:= add_lt_add (by rw [norm_sub_rev]; exact hc _)
        (by rw [hs]; exact hc _)
      _ = _:= by norm_num
  rw [← Int.cast_sub,Complex.norm_intCast] at h
  have:|d (i ∘ σ) - d i| < 1:= by exact_mod_cast h
  rw [abs_lt] at this
  exact congrArg _ (by omega:d (i ∘ σ) = d i)
variable {w g d h B:ℝ} {Y:I→ ℤ}
lemma word_card [Fintype I] (hI:(Nat.card I:ℝ) ≤ (2:ℝ)^B) (n:ℕ) :
    (Fintype.card (Fin n→ I):ℝ) ≤ (2:ℝ)^(B*n):= by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Fintype.card_eq_nat_card,
      Real.rpow_mul_natCast (by norm_num:(0:ℝ) ≤ 2)]
  gcongr
lemma far [Finite I] [RobustPrice]
    (hdeg:∀ x,E.degree x < 0→ E.sign x * Y (E.row x) = 0)
    (hY:IsTarget L (E.leading fun i => Y i) w)
    (hwidth:Width L.supp 100)
    (hB:100 ≤ B)
    (hX:(Nat.card X:ℝ) ≤ (2:ℝ)^B)
    (hg:0 < g) (hh:0 < h)
    (hexpensive:∀ T:I→ ℂ,E.Price L T (w+h))
    {u v:ℕ} (hslope:u*(h+g/4) < v*(g/4)) :
    ∀ᶠ n:ℕ in atTop,
      ∀ Z ∈ cheapSpan L E w g n,(∀ i,∃ c:ℤ,Z i = (c:ℂ)/2^(u*n)) →
      ∀ D:(Fin n→ I)→ ℤ,(∀ i,(2:ℤ)^(v*n) ∣ D i) →
      (∀ i,‖tpow (fun j => (Y j:ℂ)) n i - Z i - D i‖ ≤ (2:ℝ)^(-2*B*n)) →
      False:= by
  have:Finite X:= hY.finite
  let:= Fintype.ofFinite X
  have hg4:0 < g/4:= by positivity
  filter_upwards [
    RobustPrice.obstruction hY hg4 (by positivity) hslope,
    eventually_extract E hwidth hg4,
    eventually_ge_atTop 1] with n hr hp hn
  intro Z hZ hden D hdiv herr
  let Yc:I→ ℂ:= fun j => Y j
  let Dc:(Fin n→ I)→ ℂ:= fun i => D i
  refine hr ⟨E.extract n Z,E.extract n Dc,?_,?_,?_,?_,?_⟩
  ·
    rw [show (w-g/4)*n = (w-g/2)*n + g/4*n by ring]
    exact hp _ _ (fun _ h => h.1) (fun _ h => h.2) Z hZ
  ·
    rw [show (w+(h+g/4))*n = n*(w+h) + g/4*n by ring]
    have hs:IsSymmetric (tpow Yc n - Z):= by
      change (tpow Yc n - Z) ∈ symmetricSpace I ℂ n
      refine (symmetricSpace I ℂ n).sub_mem (isSymmetric_tpow Yc n) ?_
      exact span_le_symmetricSpace (fun _ h => h.1) hZ
    have hd:IsSymmetric Dc:= by
      refine symmetric_of_close hs fun i => (herr i).trans_lt ?_
      rw [one_div,← Real.rpow_neg_one]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      have hbn:= mul_le_mul hB (show (1:ℝ) ≤ n by exact_mod_cast hn)
        (by norm_num) (by linarith)
      linarith
    refine hp _ _ ?_ ?_ Dc hd.mem_span_tpow
    · rintro _ ⟨T,rfl⟩
      exact isSymmetric_tpow T n
    · rintro _ ⟨T,rfl⟩
      intro t ht
      rw [E.power_tpow n ht]
      exact (hexpensive T t ht).tpow n
  · intro x
    obtain ⟨c,hc⟩:= hden (E.row ∘ x)
    refine ⟨E.leadingSign n x * c,?_⟩
    rw [LaurentLift.extract_apply,hc,Int.cast_mul,mul_div_assoc]
  · intro x
    obtain ⟨c,hc⟩:= hdiv (E.row ∘ x)
    refine ⟨E.leadingSign n x * c,?_⟩
    simp only [LaurentLift.extract_apply,Dc,hc,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  · rw [← E.extract_tpow n Y hdeg]
    calc
      _ ≤ ∑ _x:Fin n→ X,(2:ℝ)^(-2*B*n):= by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [← Pi.sub_apply,← map_sub]
        exact (E.norm_extract_le ..).trans (herr _)
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(-2*B*n):= by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (word_card hX n) (by positivity)
      _ ≤ _:= by
        rw [← Real.rpow_add (by norm_num:(0:ℝ)<2),← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num:(0:ℝ)≤2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:= ℝ) n)]
lemma exists_parameters (hB:100 ≤ B) (hg:0 < g) (hgh:g ≤ h) :
    ∃ u v:ℕ,u * (h + g/4) < v * (g/4) ∧
      20 * B ≤ u ∧ (v:ℝ) + 10 * B ≤ 10^6 * B * h/g:= by
  have hp:= hg.trans_le hgh
  have b:0 < B:= by linarith
  let u:= ⌈20*B⌉₊
  let v:= ⌈1000*B*h/g⌉₊
  have hu:(u:ℝ) < 21*B :=
    (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
  refine ⟨u,v,?_,Nat.le_ceil _,?_⟩
  · have hv:1000*B*h ≤ v*g:= (div_le_iff₀ hg).mp (Nat.le_ceil _)
    calc
      _ < (21*B)*(h+g/4):= by gcongr
      _ ≤ _:= by linarith [mul_le_mul_of_nonneg_left hgh b.le,mul_pos b hp]
  · have hv:(v:ℝ) < 1000*B*h/g+1:= Nat.ceil_lt_add_one (by positivity)
    refine (add_le_add_left hv.le _).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_left hgh b.le,mul_le_mul_of_nonneg_right hB hp.le]
lemma mesh_numeric [Fintype I] (hB:100 ≤ B) (hI:(Nat.card I:ℝ) ≤ (2:ℝ)^B)
    {u:ℕ} (hu:20*B ≤ u) (hn:0 < n) :
    (Fintype.card (Fin n→ I):ℝ) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) <
      ((2^(u*n):ℤ):ℝ) ∧
    (Fintype.card (Fin n→ I):ℝ)^2 / (2:ℝ)^(10*B*n) ≤ (2:ℝ)^(-2*B*n):= by
  have two:(0:ℝ) < 2:= by norm_num
  have hn':(0:ℝ) < n:= by exact_mod_cast hn
  constructor
  · calc
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n):= by
        gcongr; exact word_card hI n
      _ < _:= by
        push_cast
        rw [← Real.rpow_add two,← Real.rpow_add two,← Real.rpow_natCast (2:ℝ) (u*n),
          Nat.cast_mul]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        rw [← add_mul,← add_mul]
        exact mul_lt_mul_of_pos_right (by linarith) hn'
  · calc
      _ ≤ ((2:ℝ)^(B*n))^2 / (2:ℝ)^(10*B*n):= by
        gcongr; exact word_card hI n
      _ ≤ _:= by
        rw [sq,← Real.rpow_add two,← Real.rpow_sub two]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB hn'.le]
lemma eventually_probe [Fintype I] [RobustPrice] [Arith.TransferLaws]
    (hdeg:∀ x,E.degree x < 0→ E.sign x * Y (E.row x) = 0)
    (hY:IsTarget L (E.leading fun i => Y i) w)
    (hwidth:Width L.supp 100)
    (hB:100 ≤ B)
    (hI:(Nat.card I:ℝ) ≤ (2:ℝ)^B)
    (hX:(Nat.card X:ℝ) ≤ (2:ℝ)^B)
    (hg:0 < g) (hgh:g ≤ h)
    (hexpensive:∀ T:I→ ℂ,E.Price L T (w+h)) :
    ∀ᶠ n:ℕ in atTop,
      ∃ p:Probe I Y (cheapTest L E w g) (B+1) (10^6*B*h/g),p.n = n:= by
  obtain ⟨u,v,hslope,hu,hv⟩:= exists_parameters hB hg hgh
  filter_upwards [
    far hdeg hY hwidth hB hX hg (hg.trans_le hgh) hexpensive hslope,
    eventually_gt_atTop 0] with n hfar hn
  obtain ⟨hgap,herror⟩:= mesh_numeric hB hI hu hn
  obtain ⟨f,hf,hnon,hann⟩ :=
    mesh_separate (cheapSpan L E w g n) (tpow Y n)
      _ (2^(v*n)) (by positivity) (by positivity)
      _ _ (by positivity) hgap (by
        rintro ⟨z,d,hz,herr⟩
        refine hfar
          (((2:ℂ)^(u*n))⁻¹ • (fun i => (z i:ℂ)))
          (Submodule.smul_mem _ _ hz)
          (fun i => ⟨z i,(div_eq_inv_mul ..).symm⟩)
          (fun i => 2^(v*n)*d i) (fun i => dvd_mul_right ..) ?_
        intro i
        let r:ℝ:= (tpow Y n i:ℤ) - (z i:ℝ) / (2^(u*n):ℤ) -
          ((2^(v*n):ℤ):ℝ) * (d i:ℝ)
        have hr:‖(r:ℂ)‖ ≤ (2:ℝ)^(-2*B*n):= by
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact (herr i).trans herror
        simpa [r,tpow,div_eq_inv_mul] using hr)
  refine ⟨⟨n,hn,f,?_,hnon,?_⟩,rfl⟩
  · intro i
    refine (hf i).trans ?_
    rw [Int.cast_pow,Int.cast_ofNat,← Real.rpow_natCast,Nat.cast_mul,
        ← Real.rpow_add (by norm_num:(0:ℝ)<2),← add_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  · intro x sym int house cheaply
    refine hann x int house fun σ =>
      Submodule.subset_span ⟨fun π i => congrArg σ (sym π i),cheaply σ⟩
variable {θ:ℝ} {j:ℕ}
lemma logb_choose_le (hθ:0 ≤ θ) (hj:(j:ℝ) ≤ θ*n) (hjn:j ≤ n) :
    Real.logb 2 (n.choose j) ≤ 4 * √θ * n:= by
  rcases hθ.eq_or_lt with h|h
  · subst θ
    simp only [zero_mul,Nat.cast_nonpos] at hj
    simp [hj]
  let x:= √θ
  have hx:0 < x:= Real.sqrt_pos.mpr h
  have sq:x * x = θ:= Real.mul_self_sqrt hθ
  change _ ≤ 4 * x * n
  have hpow:x^j * n.choose j ≤ (x+1)^n:= by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum
      (f:= fun i => x^i * (n.choose i:ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  rw [Real.logb_le_iff_le_rpow (by norm_num:(1:ℝ) < 2)
    (by exact_mod_cast Nat.choose_pos hjn)]
  have hjx:j * x⁻¹ ≤ n * x:= by
    rw [← div_eq_mul_inv,div_le_iff₀ hx,mul_assoc,sq,mul_comm (n:ℝ)]
    exact hj
  calc
    _ ≤ x⁻¹ ^ j * (x+1)^n:= by
      rwa [inv_pow,le_inv_mul_iff₀ (pow_pos hx j)]
    _ ≤ (Real.exp x⁻¹)^j * (Real.exp x)^n:= by
      gcongr
      · linarith [Real.add_one_le_exp x⁻¹]
      · exact Real.add_one_le_exp x
    _ ≤ _:= by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
        Real.rpow_def_of_pos (by norm_num:(0:ℝ) < 2),Real.exp_le_exp]
      have hl:= Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 2)
      linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ n * x by positivity)]
lemma cheap_split [Finite X]
    (hwidth:Width L.supp 100)
    (hg:0 < g) (hgd:g ≤ d)
    (hθ:0 ≤ θ) (hrate:2*d*θ + 400*√θ ≤ g/2)
    {a b:I→ ℂ}
    (ha:E.Price L a (w-g)) (hb:E.Price L b (w+d))
    (hj:(j:ℝ) ≤ θ * n) (hjn:j ≤ n) :
    cheapTest L E w g n (splitPower n j a b):= by
  let word (s:Finset (Fin n)) (i:Fin n):I→ ℂ :=
    if i ∈ s then b else a
  have hword:splitPower n j a b = ∑ s ∈ Finset.univ.powersetCard j,tpi (word s):= by
    funext x
    simp only [splitPower_sum_ite,Finset.sum_apply,tpi_apply,word,ite_apply]
  intro t ht
  rw [hword,map_sum]
  refine ((TP.sum_finset (p:= (w-g)*n + 2*d*j)
    (s:= Finset.univ.powersetCard j) (T:= fun s => E.power n t (tpi (word s)))
    (hwidth.subset (L.supp_pow _)) ?_).congr (fun x => by rw [Finset.sum_apply])).mono ?_
  · intro s hs
    rw [E.power_tpi n ht]
    have hi (i:Fin n):TP L (E.eval t (word s i))
        ((w-g) + if i ∈ s then 2*d else 0):= by
      unfold word
      split
      · exact (hb t ht).mono (by linarith)
      · simpa using ha t ht
    apply (TP.tpi hi).mono
    rw [Finset.sum_add_distrib,Finset.sum_ite_mem]
    simp only [Finset.sum_const,Finset.card_univ,Finset.univ_inter,Fintype.card_fin,
      (Finset.mem_powersetCard.mp hs).2,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    linarith only [logb_choose_le hθ hj hjn,
      mul_le_mul_of_nonneg_left hj (hg.le.trans hgd),
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n)]
lemma tp_splitPower [Finite X]
    (hwidth:Width L.supp 100)
    (hg:0 < g) (hgd:g ≤ d)
    (hθ:0 ≤ θ) (hrate:2*d*θ + 400*√θ ≤ g/2)
    {a b:X→ ℂ}
    (ha:TP L a (w-g)) (hb:TP L b (w+d))
    (hj:(j:ℝ) ≤ θ * n) (hjn:j ≤ n) :
    TP (L.pow n) (splitPower n j a b) ((w-g/2)*n):= by
  let E:LaurentLift X X:= ⟨⟨id,fun _ => 1,by simp⟩,fun _ => 0⟩
  have eval (t c):E.eval t c = c:= by funext; simp [LaurentLift.eval,E]
  have pow (T):E.power n 1 T = T:= by funext; simp [LaurentLift.power_apply,E]
  rw [← pow (splitPower n j a b)]
  exact cheap_split hwidth hg hgd hθ hrate (fun t _ => by rwa [eval])
    (fun t _ => by rwa [eval]) hj hjn 1 one_ne_zero
lemma pair_vanishes [Fintype I] [Finite X]
    (hwidth:Width L.supp 100)
    (hg:0 < g) (hgd:g ≤ d)
    (hθ:0 ≤ θ) (hrate:2*d*θ + 400*√θ ≤ g/2)
    {H:ℝ} (p:Probe I Y (cheapTest L E w g) (B+1) H)
    (a b:I→ qbar)
    (ha:Atom (E.Price L) B (w-g) a)
    (hb:Atom (E.Price L) B (w+d) b) :
    PairVanishes p.f θ a b:= by
  apply PairVanishes.of_le_degree
  intro j hj hjn
  rw [splitDot_sum]
  refine p.annihilate (splitPower p.n j a b)
    (fun e i => splitPower_perm _ _ _ _ i e)
    (isIntegral_splitPower ha.integral hb.integral j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    exact norm_splitPower_le_bits (ha.house σ) (hb.house σ) j i
  · intro σ
    rw [show σ ∘ splitPower p.n j a b = splitPower p.n j (σ ∘ a) (σ ∘ b) from
      funext (map_splitPower σ _ _ _ _)]
    exact cheap_split hwidth hg hgd hθ hrate (ha.cheap σ) (hb.cheap σ) hj hjn
theorem LaurentMultiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice]:LaurentMultiplicity:= by
  constructor
  intro I X _ L E Y w hdeg hY hw B h g d θ hB hI hX hg hgd _ hdh hexp hθ _ hrate
  let:= Fintype.ofFinite I
  have:Finite X:= hY.finite
  filter_upwards [eventually_probe hdeg hY hw hB hI hX hg (hgd.trans hdh) hexp]
  rintro _ ⟨p,rfl⟩
  refine ⟨p.f,p.small,?_,pair_vanishes hw hg hgd hθ hrate p⟩
  simpa [splitDot_zero,dotProduct] using p.nonzero
theorem Multiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice]:Multiplicity :=
  @multiplicity_of_laurentMultiplicity LaurentMultiplicity.assemblyStep
end OAT.Tensor.Dual
end
end

-- Arith.Gauge.NFLaws
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
theorem Good.height_scale [Laws P] {g:P→ V→ ℝ} (hg:Good g)
    {E:P→ ℝ} (hE:Light E) {x:V} (hx:x ≠ 0) :
    height (fun v x => exp (E v) * g v x) x = height g x + mean E:= by
  have h v:log (exp (E v) * g v x) = log (g v x) + E v:= by
    rw [log_mul (exp_pos _).ne' (hg.pos v hx).ne',log_exp,add_comm]
  unfold height
  simp_rw [h]
  exact mean_add (hg.light_log x) hE
theorem Good.height_le_add [Laws P] {g:P→ V→ ℝ} {h:P→ W→ ℝ}
    (hg:Good g) (hh:Good h)
    {E:P→ ℝ} (hE:Light E) {x:V} (hx:x ≠ 0) {y:W}
    (hle:∀ v,g v x ≤ exp (E v) * h v y) :
    height g x ≤ height h y + mean E :=
  (hg.hasMean_height x).le ((hh.hasMean_height y).add hE.hasMean)
    (fun v => log_le_of_le_exp_mul (hg.pos v hx) (hle v))
open Filter
variable [NumberField K]
theorem light_iff_eventually {f:Place K→ ℝ} :
    Light f ↔ ∀ᶠ v in cofinite,f v = 0:= Iff.rfl
theorem Light.hasFiniteSupport {f:Place K→ ℝ} (hf:Light f) :
    Function.HasFiniteSupport f:= hf
theorem Light.hasSum {f:Place K→ ℝ} (hf:Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)
public instance:Laws (Place K) where
  light_arch c:= Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x:= Place.hasFiniteSupport_log x
  light_of_le {f g} hg h:= light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv,abs_zero])))
  light_add hf hg:= hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf:= hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c:= by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h:v.base = none
    · rw [if_pos h,arch_eq h]
    · rw [if_neg h,arch_eq_zero h,mul_zero,zero_mul]
  product_formula:= Place.product_formula
  mean_mono hf hg h:= hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg:= by
    simp only [mean_place,mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _:= by
    rw [mean_place,mean_place,mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..
theorem Light.eventually {f:Place K→ ℝ} (hf:Light f) :
    ∀ᶠ v in cofinite,f v = 0:= hf
theorem exists_light_of_eventually {R:Place K→ ℝ→ Prop}
    (h:∀ v,∃ c,R v c) (he:∀ᶠ v in cofinite,R v 0) :
    ∃ E,Light E ∧ ∀ v,R v (E v):= by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v,light_iff_eventually.mpr
    (he.mono fun v hv => if_pos hv),fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩
theorem good_of_eventuallyEq {g h:Place K→ V→ ℝ}
    (hg:∀ v,IsGauge v (g v)) (hh:Good h) (he:g =ᶠ[cofinite] h):Good g where
  seminorm v:= (hg v).toIsSeminorm
  upper x:= by
    apply exists_light_of_eventually (R:= fun v c => g v x ≤ exp c)
      (fun _ => ⟨_,le_exp_log _⟩)
    obtain ⟨E,hE,hbound⟩:= hh.upper x
    filter_upwards [he,hE.eventually] with v he' hE'
    rw [he',← hE']
    exact hbound _
  lower f:= by
    apply exists_light_of_eventually (R:= fun v c => ∀ x,abv v (f x) ≤ exp c * g v x)
      (fun v => (hg v).bound_exp _)
    obtain ⟨E,hE,hbound⟩:= hh.lower f
    filter_upwards [he,hE.eventually] with v he' hE'
    rw [he',← hE']
    exact hbound _
theorem Good.eventuallyEq [FiniteDimensional K V] {g h:Place K→ V→ ℝ}
    (hg:Good g) (hh:Good h):g =ᶠ[cofinite] h:= by
  obtain ⟨E,hE,he⟩:= hg.bound_map hh LinearMap.id
  obtain ⟨F,hF,hf⟩:= hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually,hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)
variable {ι:Type*} {v:Place K}
theorem isSeminorm_completion (v:Place K):IsSeminorm v (fun x:v.Completion => ‖x‖) where
  nonneg:= norm_nonneg
  add_le:= norm_add_le
  smul a x:= by rw [Algebra.smul_def,norm_mul,Place.norm_algebraMap,abv_place]
  nonarch hv:= by
    have:= v.isUltrametricDist hv
    exact IsUltrametricDist.isNonarchimedean_norm
variable [Fintype ι] [DecidableEq ι]
variable {g:V→ ℝ}
theorem denseRange_evalMatrix (b:Basis ι K V) (f:ι→ V →ₗ[K] v.Completion)
    (hd:(evalMatrix f b).det ≠ 0) :
    DenseRange (evalMatrix (κ:= ι) f):= by
  have h₁:Function.Surjective (evalMatrix f b * ·) :=
    fun M => ⟨_,Matrix.mul_nonsing_inv_cancel_left _ M (isUnit_iff_ne_zero.mpr hd)⟩
  have h₂:DenseRange (fun M:Matrix ι ι K => M.map (algebraMap K v.Completion)):= by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => v.denseRange_algebraMap))
  have h:= h₁.denseRange.comp h₂ (continuous_const.mul continuous_id)
  apply Dense.mono ?_ h
  rintro _ ⟨M,rfl⟩
  obtain ⟨x,rfl⟩:= b.toMatrixEquiv.surjective M
  exact ⟨x,(evalMatrix_mul b f x).symm⟩
theorem exists_basis_evalMatrix (b:Basis ι K V) (f:ι→ V →ₗ[K] v.Completion)
    (hd:(evalMatrix f b).det ≠ 0) (w:ι→ ℝ) {ε:ℝ} (hε:0 < ε) :
    ∃ a:Basis ι K V,exp (-ε) < ‖(evalMatrix f a).det‖ ∧
      ∀ i j,‖f i (a j)‖ ≤ exp (-w i) * exp (w j + ε):= by
  let U:Set (Matrix ι ι v.Completion) :=
    {M | exp (-ε) < ‖M.det‖ ∧ ∀ i j,‖M i j‖ < exp (-w i) * exp (w j + ε)}
  have hop:IsOpen U:= by
    simp only [U,Set.ofPred_and,Set.ofPred_forall]
    refine (isOpen_lt continuous_const continuous_id.matrix_det.norm).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have hm:(1:Matrix ι ι v.Completion) ∈ U:= by
    refine ⟨by simpa,fun i j => ?_⟩
    by_cases hij:i = j
    · subst j
      rw [Matrix.one_apply_eq,norm_one,← exp_add,neg_add_cancel_left,one_lt_exp_iff]
      exact hε
    · rw [Matrix.one_apply_ne hij,norm_zero]
      positivity
  obtain ⟨x,hxdet,hx⟩:= (denseRange_evalMatrix b f hd).exists_mem_open hop ⟨1,hm⟩
  have hb:b.det x ≠ 0:= by
    intro h
    rw [← det_evalMatrix_mul b,h,map_zero,mul_zero,norm_zero] at hxdet
    exact (exp_pos _).not_gt hxdet
  obtain ⟨a,rfl⟩:= exists_basis_det b hb
  exact ⟨a,hxdet,fun i j => (hx i j).le⟩
theorem le_logDet_weighted
    (b:Basis ι K V) (f:ι→ V →ₗ[K] v.Completion)
    (hd:(evalMatrix f b).det ≠ 0) (w:ι→ ℝ)
    (h:∀ x i,‖f i x‖ ≤ exp (-w i) * g x) :
    log ‖(evalMatrix f b).det‖ + (∑ i,w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  tests_le_logDet (α:= NormedField.toAbsoluteValue _)
    (isSeminorm_completion v) f w h b hd
theorem IsGauge.logDet_le_weighted (hg:IsGauge v g)
    (b:Basis ι K V) (f:ι→ V →ₗ[K] v.Completion)
    (hd:(evalMatrix f b).det ≠ 0) (w:ι→ ℝ)
    (h:∀ x (t:ℝ),0 < t→ (∀ i,‖f i x‖ ≤ exp (-w i) * t)→ g x ≤ t) :
    logDet v g b ≤ log ‖(evalMatrix f b).det‖ + (∑ i,w i):= by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ:= ε / (1 + Fintype.card ι)
  have hδ:0 < δ:= by unfold δ; positivity
  have eδ:δ * (1 + Fintype.card ι) = ε:= div_mul_cancel₀ ε (by positivity)
  obtain ⟨a,ha,hf⟩:= exists_basis_evalMatrix b f hd w hδ
  have hdet:= (le_log_iff_exp_le ((exp_pos _).trans ha)).mpr ha.le
  rw [← det_evalMatrix_mul b f a,norm_mul,Place.norm_algebraMap,← abv_place,
    log_mul (norm_ne_zero_iff.mpr hd) (det_pos ..).ne'] at hdet
  have hu:= hg.logDet_le_of_basis a (fun i => w i + δ)
    (fun i => h _ _ (exp_pos _) (fun j => hf j i))
  rw [hg.logDet_change b a,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hu
  linear_combination hu + hdet + eδ
theorem isGauge_of_weighted (hg:IsSeminorm v g)
    (b:Basis ι K V) (f:ι→ V →ₗ[K] v.Completion)
    (hd:(evalMatrix f b).det ≠ 0) (w:ι→ ℝ)
    (h:∀ x i,‖f i x‖ ≤ exp (-w i) * g x):IsGauge v g:= by
  let M:= evalMatrix f b
  obtain ⟨c,hc⟩:= exists_exp_upper (fun ij:ι × ι => ‖M⁻¹ ij.1 ij.2‖ * exp (-w ij.2))
  refine isGauge_of_basis hg b (arch v (log (Fintype.card ι)) + c) (fun x i => ?_)
  have e:algebraMap K v.Completion (b.repr x i) = ∑ j,M⁻¹ i j * f j x:= by
    have hmat:= Matrix.nonsing_inv_mul_cancel_left M
      ((b.toMatrix (fun _:Unit => x)).map (algebraMap K v.Completion))
      (isUnit_iff_ne_zero.mpr hd)
    unfold M at hmat
    rw [evalMatrix_mul] at hmat
    exact congrArg (fun N => N i ()) hmat.symm
  rw [abv_place,← Place.norm_algebraMap,e,exp_add,mul_assoc]
  refine (isSeminorm_completion v).sum_bound' (mul_nonneg (exp_pos _).le (hg.nonneg _))
    (fun j => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (h x j) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc (i,j)) (hg.nonneg _)
theorem IsGauge.logDet_weighted (hg:IsGauge v g)
    (b:Basis ι K V) (f:ι→ V →ₗ[K] v.Completion)
    (hd:(evalMatrix f b).det ≠ 0) (w:ι→ ℝ) (c:ℝ)
    (hl:∀ x i,‖f i x‖ ≤ exp (-w i) * g x)
    (hu:∀ x (t:ℝ),0 < t→ (∀ i,‖f i x‖ ≤ exp (-w i) * t)→ g x ≤ exp c * t) :
    logDet v g b - (log ‖(evalMatrix f b).det‖ + (∑ i,w i)) ∈
      Set.Icc (-(finrank K V * arch v (log (finrank K V)))) (finrank K V * c):= by
  constructor
  · linear_combination le_logDet_weighted b f hd w hl
  have h:= (hg.scale (exp_pos (-c))).logDet_le_weighted b f hd w (by
    intro x t ht hx
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).mpr (hu _ _ ht hx))
  rw [hg.logDet_scale] at h
  linear_combination h
universe u
theorem exists_roundBudget
    (s:Set (Place K)) (hs:s.Finite) :
    ∃ E,Light E ∧ (∀ v,0 ≤ E v) ∧
      ∀ {X:Type u} (g:Place K→ X→ ℝ),(∀ v x,0 ≤ g v x) →
        (∀ v ∉ s,¬ v.IsInf→ ∀ x,∃ a:K,v.abv a = g v x)→ Rounds g E:= by
  let step:Place K→ ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E:= s.indicator step
  have hE:Light E:= hs.subset (Set.support_indicator_subset ..)
  have hEn (v):0 ≤ E v:= by
    by_cases hv:v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E,hv]
  refine ⟨E,hE,hEn,fun {_} g h0 hg => ⟨hE,hEn,fun v hv x => ?_⟩⟩
  by_cases hm:v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0,by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step,exp_log w.step_pos]
      obtain ⟨n,h1,h2⟩:= exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a,ha⟩:= w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a,?_⟩
      rw [Place.abv_fin,ha]
      refine ⟨h2.le,?_⟩
      rw [zpow_add_one₀ w.step_pos.ne',mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a,ha⟩:= hg v hm hv x
    exact ⟨a,by simp [ha,E,hm]⟩
omit [Fintype ι] [DecidableEq ι] in
theorem sup_mem_value [Finite ι] (v:Place K) (x:ι→ K) :
    ∃ a:K,v.abv a = sup v x:= by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0,by simp [sup]⟩
  | inr h =>
    obtain ⟨i,hi⟩:= Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i,le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩
theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g) :
    ∀ᶠ v in cofinite,∀ x,∃ a:K,v.abv a = g v x:= by
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _
theorem Good.exists_rounds [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g):∃ E,Rounds g E:= by
  obtain ⟨E,-,-,h⟩:= exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E,h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv
end OAT.Arith.Gauge
end
end
end

-- Arith.Geometry.MinimaBasic
section
section
noncomputable section
namespace OAT.Arith
open Module (Basis finrank)
open scoped Classical
variable {K:Type*} [Field K] {V:Type*} [AddCommGroup V] [Module K V]
  {S:Set V} {h:V→ ℝ}
lemma mem_lowSpan {x:V} {t:ℝ} (hm:x ∈ S) (hx:h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm,hx⟩
lemma lowSpan_le {t:ℝ} {U:Submodule K V}
    (hU:∀ x ∈ S,h x ≤ t→ x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2
lemma lowSpan_mono:Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)
namespace DiscreteCost
variable (d:DiscreteCost K S h)
include d
lemma exists_min {T:Set V} (hs:T ⊆ S) (hT:T.Nonempty) :
    ∃ x ∈ T,∀ y ∈ T,h x ≤ h y:= by
  obtain ⟨z,hz⟩:= hT
  have hf:(h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1,hx.2⟩)
  obtain ⟨t,⟨x,⟨hx,hxz⟩,rfl⟩,hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_,z,⟨hz,le_rfl⟩,rfl⟩
  refine ⟨x,hx,fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y,⟨hy,hyz⟩,rfl⟩
  · exact hxz.trans hyz
variable [FiniteDimensional K V]
private lemma greedy {n:ℕ} (hn:n ≤ finrank K V) :
    ∃ b:Fin n→ V,LinearIndependent K b ∧
      ∀ i,b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S,x ∉ Submodule.span K (Set.range b)→ h (b i) ≤ h x:= by
  induction n with
  | zero => exact ⟨0,linearIndependent_empty_type,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,hb,gb⟩:= ih (Nat.le_of_succ_le hn)
    let U:= Submodule.span K (Set.range b)
    have hd:finrank K U = n:= (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have:(S \ U).Nonempty:= by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le:= Submodule.span_le.mpr hs
      have q:= Submodule.finrank_mono le
      rw [d.span,finrank_top,hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x,⟨xs,xu⟩,hx⟩:= d.exists_min Set.sdiff_subset this
    have hli:= linearIndependent_finSnoc.mpr ⟨hb,xu⟩
    let V':= Submodule.span K (Set.range (Fin.snoc b x))
    have sub:U ≤ V':= Submodule.span_mono (by
      rintro _ ⟨i,rfl⟩
      exact ⟨i.castSucc,Fin.snoc_castSucc ..⟩)
    refine ⟨_,hli,?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs,⟨?_,?_⟩,fun y ys yu => hx y ⟨ys,fun h => yu (sub h)⟩⟩
      · have le:V' ≤ lowSpan K S h (h x):= by
          apply Submodule.span_le.mpr
          rintro _ ⟨i,rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le:lowSpan K S h t ≤ U:= lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys,yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1,(gb i).2.1,fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩
theorem exists_basis {n:ℕ} (hn:finrank K V = n) :
    ∃ b:Basis (Fin n) K V,
      (∀ i,b i ∈ S) ∧ ∀ i,h (b i) = minimum K S h i:= by
  subst n
  obtain ⟨b,hb,gb⟩:= d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge,?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1,fun i => (gb i).2.1.csInf_eq.symm⟩
lemma minimum_le_iff {i:ℕ} (hi:i < finrank K V) {t:ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t):= by
  obtain ⟨b,_,gb⟩:= d.greedy le_rfl
  have hl:= (gb ⟨i,hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩
lemma lt_finrank (i:ℕ) (hi:i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl
lemma minimum_le {i:ℕ} {t:ℝ} (ht:i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht
theorem minimum_mono {i j:ℕ} (hij:i ≤ j) (hj:j < finrank K V) :
    minimum K S h i ≤ minimum K S h j :=
  d.minimum_le (lt_of_le_of_lt hij (d.lt_finrank j hj))
lemma minimum_le_of_li {i:ℕ} {t:ℝ}
    {ι:Type*} [Fintype ι] {b:ι→ V}
    (hi:i < Fintype.card ι) (hli:LinearIndependent K b)
    (hb:∀ j,b j ∈ S) (ht:∀ j,h (b j) ≤ t) :
    minimum K S h i ≤ t:= by
  have le:Submodule.span K (Set.range b) ≤ lowSpan K S h t :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => mem_lowSpan (hb j) (ht j))
  rw [← finrank_span_eq_card hli] at hi
  exact d.minimum_le (hi.trans_le (Submodule.finrank_mono le))
lemma range_filter (t:ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)):= by
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨fun ⟨hi,ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _),d.minimum_le ht⟩⟩
theorem lowSpan_eq {n:ℕ} (b:Basis (Fin n) K V) (hb:∀ i,b i ∈ S)
    (hc:∀ i,h (b i) = minimum K S h i) (t:ℝ) :
    lowSpan K S h t = Submodule.span K
      (b '' {i:Fin n | minimum K S h i ≤ t}):= by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact mem_lowSpan (hb i) ((hc i).trans_le hi)
  have hn:= (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hle:= (lowSpan K S h t).finrank_le.trans_eq hn
  have:{i:Fin n | minimum K S h i ≤ t} = Set.range (Fin.castLE hle):= by
    rw [Fin.range_castLE]
    exact Set.ext fun i => d.minimum_le_iff (hn.symm ▸ i.isLt)
  rw [this,← Set.range_comp,finrank_span_eq_card
    (b.linearIndependent.comp _ (Fin.castLE_injective hle)),Fintype.card_fin]
lemma minimum_le_of_repr {n:ℕ} (b:Basis (Fin n) K V) (hb:∀ i,b i ∈ S)
    (hc:∀ i,h (b i) = minimum K S h i)
    {x:V} (hx:x ∈ S) {i:Fin n} (hne:b.repr x i ≠ 0) :
    minimum K S h i ≤ h x:= by
  have hmem:x ∈ lowSpan K S h (h x):= mem_lowSpan hx le_rfl
  rw [d.lowSpan_eq b hb hc,b.mem_span_image] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hne)
theorem minimum_compare
    {T:Set V} {k:V→ ℝ} (d':DiscreteCost K T k)
    {i:ℕ} (hi:i < finrank K V) {t:ℝ}
    (hsub:lowSpan K T k (minimum K T k i) ≤ lowSpan K S h t) :
    minimum K S h i ≤ t :=
  d.minimum_le ((d'.lt_finrank i hi).trans_le (Submodule.finrank_mono hsub))
lemma minimum_le_add
    {k:V→ ℝ} (d':DiscreteCost K S k) {C:ℝ}
    (hC:∀ x ∈ S,x ≠ 0→ h x ≤ k x + C)
    {i:ℕ} (hi:i < finrank K V) :
    minimum K S h i ≤ minimum K S k i + C:= by
  refine d.minimum_compare d' hi (lowSpan_le fun x hx ht => ?_)
  by_cases hz:x = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  exact mem_lowSpan hx ((hC x hx hz).trans (by gcongr))
lemma minimum_abs_sub_le
    {k:V→ ℝ} (d':DiscreteCost K S k) {C:ℝ}
    (hC:∀ x ∈ S,x ≠ 0→ |h x - k x| ≤ C)
    {i:ℕ} (hi:i < finrank K V) :
    |minimum K S h i - minimum K S k i| ≤ C:= by
  simp only [abs_sub_le_iff,sub_le_iff_le_add'] at *
  exact ⟨d.minimum_le_add d' (fun x hx hn => (hC x hx hn).1) hi,
    d'.minimum_le_add d (fun x hx hn => (hC x hx hn).2) hi⟩
lemma exists_eq {i:ℕ} (hi:i < finrank K V) :
    ∃ x ∈ S,x ≠ 0 ∧ h x = minimum K S h i:= by
  obtain ⟨b,hb,hc⟩:= d.exists_basis rfl
  exact ⟨b ⟨i,hi⟩,hb _,b.ne_zero _,hc _⟩
lemma minimum_zero_le {x:V} (hx:x ∈ S) (hne:x ≠ 0) :
    minimum K S h 0 ≤ h x:= by
  apply d.minimum_le
  refine Submodule.one_le_finrank_iff.mpr (fun he => hne ?_)
  have hx':x ∈ lowSpan K S h (h x):= mem_lowSpan hx le_rfl
  simpa [he] using hx'
end DiscreteCost
end OAT.Arith
end
end
end


namespace OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  OAT.CurvePeriods.ArcPrimitivesGenerate

def H2 : Prop :=
  OAT.Arith.Gauge.MinkowskiLaws.{0,0} ∧
  OAT.Arith.Gauge.ScalarCover.{0}

def H3 : Prop :=
  OAT.Tensor.Dual.Multiplicity →
  OAT.CurvePeriods.ArcPrimitivesGenerate →
  OAT.Arith.Gauge.MinkowskiLaws.{0,0} →
  OAT.Arith.Gauge.ScalarCover.{0} →
  OAT.CurvePeriods.IQReal

theorem main : H1 → H2 → H3 → OMA.R_mo_468790_R3_H1_R1_H1_R1.H2 := by
  rintro ha ⟨hm,hc⟩ ht hr
  exact ht (@OAT.Tensor.Dual.Multiplicity.assemblyStep OAT.Arith.TransferLaws.assemblyStep hr) ha hm hc

end OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1
