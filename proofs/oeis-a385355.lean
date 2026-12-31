import OMAStatements.S_oeis_a385355
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Normed

-- Adapted bases identify a matrix with a nilpotent and an invertible block.
-- The product comparison below uses positivity of the convergent product.
open OMA.S_oeis_a385355
noncomputable section
namespace Stable
open Module LinearMap
variable {n k l : ℕ}

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
abbrev End (n : ℕ) := Module.End F (V n)
abbrev Auto (n : ℕ) := V n ≃ₗ[F] V n
abbrev Nil (n : ℕ) := {a : End n // IsNilpotent a}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F

def K (f : End n) := LinearMap.ker (f^n)
def I (f : End n) := LinearMap.range (f^n)

lemma dim_space (n : ℕ) : finrank F (V n)=n := by simp [Module.finrank_fintype_fun_eq_card]

lemma ker_bound (f : End n) (m : ℕ) : ker (f^m) ≤ K f := by
  simpa only [K,dim_space] using Module.End.ker_pow_le_ker_pow_finrank f m

lemma dims (f : End n) :
    finrank F (I f)+finrank F (K f)=n := by
  exact ((f^n).finrank_range_add_finrank_ker).trans (dim_space n)

lemma stable_compl (f : End n) : IsCompl (K f) (I f) := by
  apply (Submodule.isCompl_iff_disjoint _ _ (by rw [dim_space,add_comm,dims])).mpr
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y,rfl⟩
  change (f^n) ((f^n) y)=0 at hx
  have hy : y∈ker (f^(n+n)) := by rw [mem_ker,pow_add,Module.End.mul_apply];exact hx
  exact ker_bound f _ hy

lemma ker_maps (f : End n) : ∀ x∈K f, f x∈K f := by
  intro x hx
  change (f^n) x=0 at hx
  change (f^n) (f x)=0
  rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hx,map_zero]

lemma image_maps (f : End n) : ∀ x∈I f, f x∈I f := by
  rintro _ ⟨y,rfl⟩
  refine ⟨f y,?_⟩
  rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply]

def onKer (f : End n) : Module.End F (K f) := f.restrict (ker_maps f)

def onIm (f : End n) : Module.End F (I f) := f.restrict (image_maps f)

lemma onKer_nil (f : End n) : IsNilpotent (onKer f) := by
  refine ⟨n,?_⟩
  rw [onKer, Module.End.pow_restrict]
  exact LinearMap.ext fun x => Subtype.ext x.property

lemma onIm_bijective (f : End n) : Function.Bijective (onIm f) := by
  have inj : Function.Injective (onIm f) := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hfx : f (x:V n)=0 := congrArg Subtype.val (show onIm f x=0 from hx)
    have hk := ker_bound f 1 (x:=(x:V n)) (by simpa only [pow_one,mem_ker] using hfx)
    exact Subtype.ext ((Submodule.disjoint_def.mp (stable_compl f).disjoint) _ hk x.property)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩

def imAuto (f : End n) : I f ≃ₗ[F] I f :=
  LinearEquiv.ofBijective (onIm f) (onIm_bijective f)

lemma nil_at_dimension (a : Nil k) (hk : k≤n) : a.val^n=0 := by
  obtain ⟨m,hm⟩ := a.property
  apply pow_eq_zero_of_le hk
  exact LinearMap.ext fun x => ker_bound a.val m (x:=x) (by rw [hm]; simp)

abbrev Chart (k l : ℕ) := (V k × V l) ≃ₗ[F] V (k+l)
abbrev Bases (k l : ℕ) (f : End (k+l)) :=
  (V k ≃ₗ[F] K f) × (V l ≃ₗ[F] I f)

def chart {f : End (k+l)} (b : Bases k l f) : Chart k l :=
  (b.1.prodCongr b.2).trans ((K f).prodEquivOfIsCompl _ (stable_compl f))

lemma chart_apply {f : End (k+l)} (b : Bases k l f) (x : V k) (y : V l) :
    chart b (x,y)=(b.1 x:V (k+l))+(b.2 y:V (k+l)) := rfl

def nilBlock {f : End (k+l)} (b : Bases k l f) : Nil k :=
  ⟨b.1.symm.conjAlgEquiv F (onKer f), by
    obtain ⟨m,hm⟩ := onKer_nil f
    exact ⟨m,by rw [← map_pow,hm,map_zero]⟩⟩

def unitBlock {f : End (k+l)} (b : Bases k l f) : Auto l :=
  (b.2.trans (imAuto f)).trans b.2.symm

lemma chart_action {f : End (k+l)} (b : Bases k l f) (x : V k) (y : V l) :
    f (chart b (x,y))=chart b ((nilBlock b).val x,unitBlock b y) := by
  rw [chart_apply,map_add,chart_apply]
  congr 1
  · change f (b.1 x)=(b.1 (b.1.symm ((onKer f) (b.1 x))) : V (k+l))
    rw [b.1.apply_symm_apply]
    rfl
  · change f (b.2 y)=(b.2 (b.2.symm (imAuto f (b.2 y))) : V (k+l))
    rw [b.2.apply_symm_apply]
    rfl

variable (e : Chart k l) (a : Nil k) (b : Auto l)

def realize : End (k+l) :=
  e.conj ((a.val).prodMap b.toLinearMap)

lemma realize_apply (x : V k) (y : V l) :
    realize e a b (e (x,y))=e (a.val x,b y) := by
  simp [realize,LinearEquiv.conj_apply_apply]

lemma realize_pow (m : ℕ) (x : V k) (y : V l) :
    (realize e a b ^ m) (e (x,y))=e ((a.val^m) x,(b^m) y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih,realize_apply,pow_succ',pow_succ']
    rfl

lemma reconstruct {f : End (k+l)} (b : Bases k l f) :
    realize (chart b) (nilBlock b) (unitBlock b)=f := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (chart b).surjective z
  exact (realize_apply _ _ _ x y).trans (chart_action b x y).symm

private lemma stable_power (x : V k) (y : V l) :
    (realize e a b^(k+l)) (e (x,y))=e (0,(b^(k+l)) y) := by
  rw [realize_pow,nil_at_dimension a (Nat.le_add_right k l),LinearMap.zero_apply]

lemma memK (x : V k) (y : V l) :
    e (x,y) ∈ K (realize e a b) ↔ y=0 := by
  change (realize e a b^(k+l)) (e (x,y))=0 ↔ _
  rw [stable_power]
  simp

lemma memI (x : V k) (y : V l) :
    e (x,y) ∈ I (realize e a b) ↔ x=0 := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective z
    rw [stable_power] at h
    exact (congrArg Prod.fst (e.injective h)).symm
  · rintro rfl
    exact ⟨e (0,(b^(k+l)).symm y),by rw [stable_power,LinearEquiv.apply_symm_apply]⟩

def kernelBasis :
    V k ≃ₗ[F] K (realize e a b) :=
  let g := (e.toLinearMap.comp (LinearMap.inl F (V k) (V l))).codRestrict
    (K (realize e a b)) (fun x => (memK _ _ _ x 0).mpr rfl)
  LinearEquiv.ofBijective g ⟨by
    intro x y h
    exact congrArg Prod.fst (e.injective (congrArg Subtype.val h)),by
    rintro ⟨z,hz⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    obtain rfl := (memK _ _ _ _ _).mp hz
    exact ⟨x,Subtype.ext rfl⟩⟩

def imageBasis :
    V l ≃ₗ[F] I (realize e a b) :=
  let g := (e.toLinearMap.comp (LinearMap.inr F (V k) (V l))).codRestrict
    (I (realize e a b)) (fun y => (memI _ _ _ 0 y).mpr rfl)
  LinearEquiv.ofBijective g ⟨by
    intro x y h
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val h)),by
    rintro ⟨z,hz⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    obtain rfl := (memI _ _ _ _ _).mp hz
    exact ⟨y,Subtype.ext rfl⟩⟩

def recover : Bases k l (realize e a b) :=
  (kernelBasis e a b,imageBasis e a b)

lemma chart_recover :
    chart (recover e a b)=e := by
  apply LinearEquiv.ext
  rintro ⟨x,y⟩
  change e (x,0)+e (0,y)=e (x,y)
  simp [←map_add]

lemma chart_injective (f : End (k+l)) : Function.Injective (chart (f:=f) (k:=k) (l:=l)) := by
  intro c d h
  refine Prod.ext (LinearEquiv.ext fun x => Subtype.ext ?_) (LinearEquiv.ext fun y => Subtype.ext ?_)
  · simpa [chart_apply] using congrArg (fun e : Chart k l => e (x,0)) h
  · simpa [chart_apply] using congrArg (fun e : Chart k l => e (0,y)) h

lemma realize_unique (e : Chart k l) {a a' : Nil k} {b b' : Auto l}
    (h : realize e a b=realize e a' b') : a=a' ∧ b=b' := by
  have eq (x : V k) (y : V l) : (a.val x,b y)=(a'.val x,b' y) := by
    apply e.injective
    rw [← realize_apply,← realize_apply,h]
  exact ⟨Subtype.ext (LinearMap.ext fun x => congrArg Prod.fst (eq x 0)),
    LinearEquiv.ext fun y => congrArg Prod.snd (eq 0 y)⟩

def frameEquiv (k l : ℕ) : (Σ f : End (k+l), Bases k l f) ≃ Chart k l × Nil k × Auto l :=
  Equiv.ofBijective (fun z => (chart z.2,nilBlock z.2,unitBlock z.2)) ⟨by
    rintro ⟨f,c⟩ ⟨g,d⟩ h
    obtain ⟨ec,ea,eb⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have fg : f=g := by
      rw [← reconstruct c,← reconstruct d,ec,ea,eb]
    subst g
    have baseEq : c=d := chart_injective f ec
    subst d
    rfl,by
    rintro ⟨e,a,b⟩
    let c := recover e a b
    have ec : chart c=e := chart_recover _ _ _
    have hw := reconstruct c
    rw [ec] at hw
    have h := realize_unique e hw
    exact ⟨⟨_,c⟩,Prod.ext ec (Prod.ext h.1 h.2)⟩⟩

open Finset

local instance finiteMap {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Finite X] [Finite Y] : Finite (X →ₗ[F] Y) :=
  Finite.of_injective (fun f : X →ₗ[F] Y => (f : X → Y)) DFunLike.coe_injective

local instance finiteEquiv {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Finite X] [Finite Y] : Finite (X ≃ₗ[F] Y) :=
  Finite.of_injective (fun e : X ≃ₗ[F] Y => (e : X → Y)) DFunLike.coe_injective

def gl (n : ℕ) := Nat.card (Auto n)
def nilCount (n : ℕ) := Nat.card (Nil n)
def count (n k : ℕ) := Nat.card {f : End n // finrank F (K f)=k}

lemma gl_pos (n : ℕ) : 0<gl n := Nat.card_pos

def post {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] (e : Y ≃ₗ[F] Z) : (X ≃ₗ[F] Y) ≃ (X ≃ₗ[F] Z) where
  toFun a := a.trans e
  invFun b := b.trans e.symm
  left_inv a := LinearEquiv.ext fun _ => by simp
  right_inv b := LinearEquiv.ext fun _ => by simp

lemma bases_count (k l : ℕ) (f : End (k+l)) : Nat.card (Bases k l f) =
    if finrank F (K f)=k then gl k*gl l else 0 := by
  classical
  by_cases e : finrank F (K f)=k
  · rw [if_pos e,Nat.card_prod]
    have ed := dims f
    have ku : finrank F (V k)=finrank F (K f) := (dim_space k).trans e.symm
    have iv : finrank F (V l)=finrank F (I f) := by rw [dim_space];omega
    rw [Nat.card_congr (post (X:=V k) (LinearEquiv.ofFinrankEq _ _ ku).symm),
      Nat.card_congr (post (X:=V l) (LinearEquiv.ofFinrankEq _ _ iv).symm)]
    rfl
  · rw [if_neg e]
    letI : IsEmpty (Bases k l f) := ⟨fun b => e ((b.1.finrank_eq.symm).trans (dim_space k))⟩
    exact Nat.card_of_isEmpty

lemma chart_count (k l : ℕ) : Nat.card (Chart k l)=gl (k+l) := by
  have e : finrank F (V k × V l)=finrank F (V (k+l)) := by rw [Module.finrank_prod];simp only [dim_space]
  exact Nat.card_congr (LinearEquiv.symmEquiv.trans (post (LinearEquiv.ofFinrankEq _ _ e)))

lemma count_sum (n k : ℕ) [Fintype (End n)] :
    count n k = ∑ f : End n, if finrank F (K f)=k then 1 else 0 := by
  classical
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

lemma exact_count (k l : ℕ) : count (k+l) k*gl k=gl (k+l)*nilCount k := by
  classical
  letI := Fintype.ofFinite (End (k+l))
  have h := Nat.card_congr (frameEquiv k l)
  rw [Nat.card_sigma,Nat.card_prod,Nat.card_prod,chart_count] at h
  simp_rw [bases_count] at h
  change (∑ f : End (k+l), if finrank F (K f)=k then gl k*gl l else 0)=
    gl (k+l)*(nilCount k*gl l) at h
  apply Nat.eq_of_mul_eq_mul_right (gl_pos l)
  rw [Nat.mul_assoc,Nat.mul_assoc,count_sum,Finset.sum_mul]
  simpa only [ite_mul,one_mul,zero_mul] using h

lemma matrix_count (n : ℕ) : Nat.card (End n)=2^(n*n) := by
  have e : Mat n ≃ End n := Matrix.toLinAlgEquiv'.toEquiv
  rw [← Nat.card_congr e]
  simp [Mat,Matrix,Nat.card_fun,ZMod.card,pow_mul]

lemma sum_counts (n : ℕ) : ∑ k∈range (n+1),count n k=2^(n*n) := by
  classical
  letI := Fintype.ofFinite (End n)
  simp_rw [count_sum]
  rw [sum_comm]
  have each (f : End n) : (∑ k∈range (n+1), if finrank F (K f)=k then 1 else 0)=1 := by
    have le := (Submodule.finrank_le (K f)).trans_eq (dim_space n)
    simp [mem_range.mpr (Nat.lt_succ_of_le le)]
  simp_rw [each]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id,Nat.card_eq_fintype_card] using matrix_count n

open Matrix

def mass (n : ℕ) : ℝ := gl n/(2:ℝ)^(n*n)

def factor (j : ℕ) : ℝ := 1-1/(2:ℝ)^(j+1)

lemma mass_pos (n : ℕ) : 0<mass n := div_pos (by exact_mod_cast gl_pos n) (by positivity)

lemma gl_formula (n : ℕ) : gl n = ∏ i : Fin n, ((2:ℕ)^n-2^i.val) := by
  have e : Matrix.GeneralLinearGroup (Fin n) F ≃ Auto n :=
    Matrix.GeneralLinearGroup.toLin.toEquiv.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F (V n)).toEquiv
  rw [gl,← Nat.card_congr e,Matrix.card_GL_field,ZMod.card]

private lemma term_eq (n : ℕ) (i : Fin n) :
    (((2:ℕ)^n-2^i.val : ℕ):ℝ)/2^n = factor i.rev.val := by
  have h : (2:ℕ)^i.val ≤ 2^n := Nat.pow_le_pow_right (by decide) i.isLt.le
  rw [Nat.cast_sub h]
  push_cast
  have ei : i.val+(i.rev.val+1)=n := by simp [Fin.rev];omega
  unfold factor
  rw [sub_div,div_self (by positivity),sub_right_inj,div_eq_div_iff (by positivity) (by positivity),←pow_add,ei,one_mul]

lemma mass_product (n : ℕ) : mass n=∏ j∈range n,factor j := by
  have den : (∏ _ : Fin n,(2:ℝ)^n)=2^(n*n) := by simp [pow_mul]
  rw [mass,gl_formula,Nat.cast_prod,← den,← prod_div_distrib]
  simp_rw [term_eq]
  calc
    _ = ∏ i : Fin n,factor i.val := Equiv.prod_comp Fin.revPerm (fun i : Fin n => factor i.val)
    _ = _ := Fin.prod_univ_eq_prod_range _ _

lemma mass_zero : mass 0=1 := by simp [mass_product]

lemma mass_next (n : ℕ) : mass (n+1)=mass n*(1-1/(2:ℝ)^(n+1)) := by
  simp only [mass_product,prod_range_succ,factor]


lemma qfactorial_pos (k : ℕ) : 0<qfactorial k := by
  apply prod_pos
  intro j _
  have hj : 1<(2:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  omega

lemma ratio_balances (k : ℕ) : ratio k * (2:ℝ)^k * mass k=1 := by
  induction k with
  | zero => simp [ratio,qfactorial,mass_zero]
  | succ k ih =>
    have hg : qfactorial (k+1)=qfactorial k*(2^(k+1)-1) := prod_range_succ _ _
    have hchoose : (k+1).choose 2=k.choose 2+k := by rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
    have hpow : 1<(2:ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
    have hQ : (qfactorial k:ℝ)≠0 := by exact_mod_cast (qfactorial_pos k).ne'
    have hc := sub_ne_zero.mpr (one_lt_pow₀ (show (1:ℝ)<2 by norm_num) (Nat.succ_ne_zero k)).ne'
    rw [ratio,hg,hchoose,pow_add,mass_next]
    push_cast [Nat.cast_sub hpow.le]
    unfold ratio at ih
    field_simp at ih ⊢
    exact ih

def coeff (k : ℕ) : ℝ := nilCount k/(gl k:ℝ)

lemma scaled_count (n k : ℕ) (hk : k≤n) : (count n k:ℝ)=(gl n:ℝ)*coeff k := by
  unfold coeff
  have hg : (gl k:ℝ)≠0 := by exact_mod_cast (gl_pos k).ne'
  have h := exact_count k (n-k)
  rw [Nat.add_sub_of_le hk] at h
  field_simp
  exact_mod_cast h

lemma sum_coeffs (n : ℕ) : (∑ k∈range (n+1),coeff k)=(mass n)⁻¹ := by
  have h : (∑ k∈range (n+1),(count n k:ℝ))=(2:ℝ)^(n*n) := by exact_mod_cast sum_counts n
  rw [sum_congr rfl (fun k hk => scaled_count n k (by have := mem_range.mp hk;omega)),
    ← mul_sum] at h
  have hg : (gl n:ℝ)≠0 := by exact_mod_cast (gl_pos n).ne'
  rw [mass,inv_div]
  apply (eq_div_iff hg).mpr
  rwa [mul_comm]

lemma coeff_balances (k : ℕ) : coeff k*(2:ℝ)^k*mass k=1 := by
  cases k with
  | zero => simpa [mass_zero] using sum_coeffs 0
  | succ k =>
    have h := sum_coeffs (k+1)
    rw [sum_range_succ,sum_coeffs] at h
    have hm := (mass_pos k).ne'
    have hs := (mass_pos (k+1)).ne'
    have e : coeff (k+1)=(mass (k+1))⁻¹-(mass k)⁻¹ := by linarith
    rw [e,sub_mul,sub_mul]
    have f : (mass (k+1))⁻¹*2^(k+1)*mass (k+1)=(2:ℝ)^(k+1) := by field_simp
    rw [f,mass_next]
    field_simp <;> ring

lemma coeff_eq (k : ℕ) : coeff k=ratio k := by
  have h := (coeff_balances k).trans (ratio_balances k).symm
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^k≠0)
    (mul_right_cancel₀ (mass_pos k).ne' h)


lemma probability_law (n k : ℕ) (hk : k≤n) : probability n k=ratio k*mass n := by
  let e : Mat n ≃ₐ[F] End n := Matrix.toLinAlgEquiv'
  have h (A : Mat n) : Matrix.toLin' (A^n)=(e A)^n := map_pow e A n
  have c := Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (p:=fun A =>
      Module.finrank F (LinearMap.ker (Matrix.toLin' (A^n)))=k)
    (q:=fun f => Module.finrank F (K f)=k) (fun A => by rw [K,h];rfl))
  unfold probability
  change _=ratio k*((gl n:ℝ)/2^(n*n))
  rw [c,← count,scaled_count n k hk,coeff_eq]
  ring

open Filter
open scoped Topology

lemma logs (c : ℝ) :
    Summable (fun j : ℕ => Real.log (1-c/2^(j+1))) := by
  have h : Summable (fun j : ℕ => (-c/2)*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (Real.summable_log_one_add_of_summable h).congr fun j => ?_
  congr 1
  rw [div_pow,pow_succ,one_pow];field_simp;ring

lemma pos {c : ℝ} (h : c ≤ 1) (j : ℕ) : 0 < 1-c/2^(j+1) :=
  sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (h.trans_lt (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))))

lemma conv {c : ℝ} (h : c ≤ 1) :
    Tendsto (fun n => ∏ j∈range n,(1-c/2^(j+1))) atTop (𝓝 (productLimit c)) :=
  (Real.multipliable_of_summable_log (pos h) (logs c)).hasProd.tendsto_prod_nat

lemma law (n k : ℕ) (hk : k≤n) :
    probability n k=ratio k*(∏ j∈range n,(1-1/(2:ℝ)^(j+1))) := by
  rw [probability_law n k hk,mass_product];rfl

lemma lim (k : ℕ) :
    Tendsto (fun n => probability n k) atTop (𝓝 (ratio k * productLimit 1)) := by
  apply ((conv le_rfl).const_mul (ratio k)).congr'
  filter_upwards [eventually_ge_atTop k] with n hn using (law n k hn).symm
end Stable
open Stable

theorem OMA.solution : type_of% @OMA.S_oeis_a385355.main := by
  refine ⟨law,Stable.lim,fun h => ?_⟩
  have r : ratio 4 < 1 := by norm_num [ratio,qfactorial,Finset.prod_range_succ,Nat.choose]
  have p : 0 < productLimit 1 := by
    unfold productLimit
    rw [←Real.rexp_tsum_eq_tprod (pos le_rfl) (logs 1)]
    exact Real.exp_pos _
  have e := tendsto_nhds_unique (Stable.lim 4) h
  apply (mul_lt_of_lt_one_left p r).not_ge
  rw [e]
  refine le_of_tendsto_of_tendsto' (conv le_rfl) (conv r.le) fun n =>
    Finset.prod_le_prod (fun i _ => (pos le_rfl i).le) fun i _ =>
      sub_le_sub_left (div_le_div_of_nonneg_right r.le (by positivity)) _
