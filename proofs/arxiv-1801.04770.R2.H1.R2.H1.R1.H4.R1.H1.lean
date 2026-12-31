import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1
import Mathlib

/-!
# A sextic equation from the real cyclotomic field of conductor thirteen

Extract a fifth power in the totally real sextic field.
A trace down to the cubic subfield leads to a degree-fifteen order.
Eight explicit units and the prescribed tangent give a minor of rank
nine in characteristic five. The displayed inverse is checked by
the kernel. The resulting descent forces the input to vanish.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403538
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405955
noncomputable section
namespace TwoLogs
open Set Real

namespace Tredecim
open Polynomial NumberField NumberField.InfinitePlace

def f : ℤ[X] := X^6+C 13*X^5+C 65*X^4+C 156*X^3+C 182*X^2+C 91*X+C 13
def p := f.map (Int.castRingHom ℚ)
lemma fm : f.Monic := by unfold f;monicity <;> norm_num
lemma fd : f.natDegree=6 := by unfold f;compute_degree!
lemma ip : (Ideal.span {(13:ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num : (13:ℤ)≠0)).mpr (by norm_num)

lemma eisenstein : f.IsEisensteinAt (Ideal.span {(13:ℤ)}) := by
  apply fm.isEisensteinAt_of_mem_of_notMem ip.ne_top
  · intro n hn
    rw [fd] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  norm_num [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

lemma pm : p.Monic := fm.map _
lemma irreducible_int : Irreducible f := eisenstein.irreducible ip fm.isPrimitive (by rw [fd];decide)
instance p_irred : Fact (Irreducible p) := ⟨
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast fm.isPrimitive).mp irreducible_int⟩

abbrev K := AdjoinRoot p
abbrev R := 𝓞 K
def B : PowerBasis ℚ K := AdjoinRoot.powerBasis pm.ne_zero
def α : K := B.gen

lemma degree : Module.finrank ℚ K=6 := by
  rw [B.finrank]
  exact (fm.natDegree_map _).trans fd
lemma dimB : B.dim=6 := B.finrank.symm.trans degree
lemma minimal : minpoly ℚ α=p := AdjoinRoot.minpoly_powerBasis_gen_of_monic pm
lemma root_relation : α^6+13*α^5+65*α^4+156*α^3+182*α^2+91*α+13=0 := by
  have h := minpoly.aeval ℚ α
  rw [minimal] at h
  have hp : p=X^6+13*X^5+65*X^4+156*X^3+182*X^2+91*X+13 := by simp [p,f]
  have he := (congrArg (aeval α) hp).symm.trans h
  simpa only [map_add,map_mul,map_pow,aeval_X,map_ofNat] using he
lemma integral : IsIntegral ℤ α := by
  exact ⟨f,fm,by simpa [f] using root_relation⟩
lemma minimal_int : minpoly ℤ α=f := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integral,minimal]
  rfl

def r : R := ⟨α,integral⟩
lemma root_int : r^6+13*r^5+65*r^4+156*r^3+182*r^2+91*r+13=0 := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat,map_mul,map_add,map_zero]
  exact root_relation

lemma root_norm : Algebra.norm ℚ α=13 := by
  change Algebra.norm ℚ B.gen=13
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,dimB,show minpoly ℚ B.gen=p from minimal]
  norm_num [p,f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

lemma rank_R : Module.finrank ℤ (Additive Rˣ)≤5 := by
  rw [NumberField.Units.finrank_eq,NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h := card_add_two_mul_card_eq_rank K
  rw [degree] at h
  omega

end Tredecim


namespace Tredecim
open Polynomial NumberField

/-- Negative of the sixth sine quotient at λ=r+2. -/
def v : R := -(r^5+10*r^4+36*r^3+56*r^2+35*r+6)

lemma unit_v : IsUnit v := by
  have h : v^2*(r+4)=1 := by
    unfold v
    linear_combination (r^5+11*r^4+44*r^3+77*r^2+55*r+11)*root_int
  have he : v*(v*(r+4))=1 := by rw [← mul_assoc,← sq,h]
  exact ⟨⟨_,_,he,by rw [mul_comm,he]⟩,rfl⟩

lemma vnorm : Algebra.norm ℚ (v:K)=1 ∨ Algebra.norm ℚ (v:K)= -1 := by
  have h := Int.isUnit_iff.mp (unit_v.map (Algebra.norm ℤ))
  rw [← Algebra.coe_norm_int]
  rcases h with h|h <;> simp [h]

lemma derivative_identity :
    α*aeval α (derivative p)=13*(v:K) := by
  have he : p=X^6+13*X^5+65*X^4+156*X^3+182*X^2+91*X+13 := by simp [p,f]
  rw [congrArg derivative he]
  simp only [derivative_add,derivative_mul,derivative_pow,derivative_X,
    derivative_ofNat, map_add,map_mul,map_pow,map_natCast,map_ofNat,aeval_X,aeval_C,map_one,map_zero]
  unfold v
  simp only [RingOfIntegers.coe_eq_algebraMap,map_neg,map_add,map_mul,map_ofNat,map_pow]
  change _=13*(-(α^5+10*α^4+36*α^3+56*α^2+35*α+6))
  norm_num
  linear_combination 6*root_relation

lemma rational_discr :
    Algebra.discr ℚ B.basis=13^5 ∨ Algebra.discr ℚ B.basis= -(13^5) := by
  have h := congrArg (Algebra.norm ℚ) derivative_identity
  have he : Algebra.norm ℚ (13:K)=13^6 := by
    rw [show (13:K)=algebraMap ℚ K 13 by simp,Algebra.norm_algebraMap,degree]
  rw [map_mul,map_mul,root_norm,he] at h
  rw [Algebra.discr_powerBasis_eq_norm,degree,show minpoly ℚ B.gen=p from minimal,
    show B.gen=α from rfl]
  rcases vnorm with hv|hv
  · right
    norm_num
    linarith only [hv,h]
  left
  norm_num
  linarith only [hv,h]

lemma integers {x : K} (hx : IsIntegral ℤ x) : x ∈ Algebra.adjoin ℤ ({α} : Set K) := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=B) integral hx
  have h' : (13:ℚ)^5 • x ∈ Algebra.adjoin ℤ ({α} : Set K) := by
    rcases rational_discr with hd|hd
    · rwa [hd] at h
    rw [hd,neg_smul] at h
    simpa using (Algebra.adjoin ℤ ({α} : Set K)).neg_mem h
  have h'' : (13:ℤ)^5 • x ∈ Algebra.adjoin ℤ ({α} : Set K) := by
    norm_num [zsmul_eq_mul,Algebra.smul_def] at h' ⊢
    exact h'
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=B) (n:=5)
    (by norm_num : Prime (13:ℤ)) integral hx h'' (by
      change (minpoly ℤ α).IsEisensteinAt (Ideal.span {(13:ℤ)})
      rw [minimal_int];exact eisenstein)

end Tredecim


namespace Tredecim
open Polynomial NumberField NumberField.InfinitePlace

lemma primitive_trace {L : Type*} [Field L] [IsAlgClosed L] (x : L)
    (hx : x^6+13*x^5+65*x^4+156*x^3+182*x^2+91*x+13=0) :
    ∃ b : L, b≠0 ∧ x=b+b⁻¹-2 ∧ b^13=1 := by
  let g := X^2-C (x+2)*X+1
  have hd : g.degree=2 := by unfold g;compute_degree!
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root g (by rw [hd];decide)
  have he : b^2-(x+2)*b+1=0 := by
    simpa only [Polynomial.IsRoot.def,g,eval_add,eval_sub,eval_pow,eval_mul,
      eval_C,eval_X,eval_one] using hb
  have h₀ : b≠0 := by rintro rfl;simp at he
  have heq : x=b+b⁻¹-2 := by field_simp;linear_combination -he
  refine ⟨b,h₀,heq,sub_eq_zero.mp ?_⟩
  calc
    _ = (b-1)*b^6*(x^6+13*x^5+65*x^4+156*x^3+182*x^2+91*x+13) := by
      rw [heq]
      field_simp
      ring
    _ = 0 := by rw [hx,mul_zero]

lemma image_real (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  have h := congrArg φ root_relation
  simp only [map_pow,map_add,map_mul,map_ofNat,map_zero] at h
  obtain ⟨b,_,hx,hb⟩ := primitive_trace _ h
  have hn : ‖b‖=1 := by
    have hw := congrArg norm hb
    rw [norm_pow,norm_one] at hw
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1) (by decide : (13:ℕ)≠0)).mp
      (by rw [hw,one_pow])
  rw [ComplexEmbedding.isReal_iff]
  apply AdjoinRoot.ringHom_ext (by exact Subsingleton.elim _ _)
  change (starRingEnd ℂ) (φ α)=φ α
  rw [hx,Complex.inv_eq_conj hn]
  simp [add_comm,map_ofNat]

lemma totally_real : nrComplexPlaces K=0 := by
  rw [nrComplexPlaces_eq_zero_iff]
  exact ⟨fun w => ⟨w.embedding,image_real _,mk_embedding w⟩⟩

end Tredecim


namespace Tredecim
open Polynomial NumberField Algebra
open scoped nonZeroDivisors

lemma closure : IsIntegralClosure (Algebra.adjoin ℤ ({α} : Set K)) ℤ K := by
  refine ⟨Subtype.val_injective, @fun x => ⟨fun h => ⟨⟨x,integers h⟩,rfl⟩,?_⟩⟩
  rintro ⟨y,rfl⟩
  exact IsIntegral.algebraMap ((le_integralClosure_iff_isIntegral.mp
    (adjoin_le_integralClosure integral)).isIntegral _)

def IB : PowerBasis ℤ R :=
  letI := closure
  (Algebra.adjoin.powerBasis' integral).map
    (IsIntegralClosure.equiv ℤ (Algebra.adjoin ℤ ({α} : Set K)) K R)

lemma generator : IB.gen=r := by
  letI := closure
  apply RingOfIntegers.ext
  rw [IB,PowerBasis.map_gen,Algebra.adjoin.powerBasis'_gen]
  change algebraMap R K (IsIntegralClosure.equiv ℤ (Algebra.adjoin ℤ ({α} : Set K)) K R _) = α
  rw [IsIntegralClosure.algebraMap_equiv]
  rfl

lemma dimIB : IB.dim=B.dim := by
  rw [← PowerBasis.finrank,← PowerBasis.finrank]
  exact RingOfIntegers.rank K

lemma field_discr : (NumberField.discr K:ℚ)=Algebra.discr ℚ B.basis := by
  rw [← NumberField.discr_eq_discr _ IB.basis]
  change algebraMap ℤ ℚ (Algebra.discr ℤ IB.basis)=_
  rw [← Algebra.discr_localizationLocalization ℤ ℤ⁰ K]
  rw [← Algebra.discr_reindex _ _ (finCongr dimIB)]
  congr 1
  funext i
  rw [Function.comp_apply,Module.Basis.localizationLocalization_apply,PowerBasis.coe_basis,
    generator,PowerBasis.coe_basis,map_pow]
  rfl

lemma abs_discr : |(NumberField.discr K:ℝ)|=13^5 := by
  have h : NumberField.discr K=13^5 ∨ NumberField.discr K= -(13^5) := by
    have hh := rational_discr
    rw [← field_discr] at hh
    exact_mod_cast hh
  rcases h with h|h <;> rw [h] <;> norm_num

lemma small_norm {n : ℕ} (h : (n:ℝ) ≤ (4/Real.pi)^NumberField.InfinitePlace.nrComplexPlaces K *
    (((Module.finrank ℚ K).factorial:ℝ)/(Module.finrank ℚ K:ℝ)^(Module.finrank ℚ K) *
      Real.sqrt |(NumberField.discr K:ℝ)|)) : n≤9 := by
  have hs : Real.sqrt (13^5:ℝ) < 610 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    norm_num
  rw [abs_discr,totally_real,degree,pow_zero,one_mul] at h
  norm_num [Nat.factorial] at h hs
  have hn : (n:ℝ)<10 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hn)

end Tredecim


namespace Tredecim
open Polynomial NumberField
open scoped nonZeroDivisors

lemma small_field {k : Type} [Field k] [Fintype k] (x : k) (hn : Fintype.card k ≤ 9)
    (h : x^6+13*x^5+65*x^4+156*x^3+182*x^2+91*x+13=0) : False := by
  let n := Fintype.card k
  have h₁ : 1<n := Fintype.one_lt_card
  have h₂ : (13:k)≠0 := by
    obtain ⟨m,hp,hm⟩ := FiniteField.card k (ringChar k)
    intro hz
    have hd : ringChar k ∣ 13 := (CharP.cast_eq_zero_iff k (ringChar k) 13).mp (by simpa using hz)
    have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hd
    have hl := Nat.le_self_pow m.pos.ne' (ringChar k)
    omega
  let L := AlgebraicClosure k
  let ι := algebraMap k L
  have hx := congrArg ι h
  simp only [map_pow,map_add,map_mul,map_ofNat,map_zero] at hx
  obtain ⟨b,hb,he,hp⟩ := primitive_trace (ι x) hx
  have hne : b≠1 := by
    intro h₀
    rw [h₀,inv_one,show (1:L)+1-2=0 by ring] at he
    have hx₀ : x=0 := ι.injective (by rw [map_zero,he])
    exact h₂ (by simpa [hx₀] using h)
  have horder : orderOf b=13 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one hp)).resolve_left
      (fun h' => hne (orderOf_eq_one_iff.mp h'))
  have hf := congrArg (FiniteField.frobeniusAlgHom k L) he
  change (FiniteField.frobeniusAlgHom k L) (algebraMap k L x) = _ at hf
  rw [AlgHom.commutes,map_sub,map_add,map_inv₀,map_ofNat] at hf
  have hd : b^n+(b^n)⁻¹-2=b+b⁻¹-2 := hf.symm.trans he
  have hu : b^n ≠ 0 := pow_ne_zero _ hb
  have hh : (b^n-b)*(b^n-b⁻¹)=0 := by
    have h' := congrArg (fun u : L => u*b^n) hd
    rw [sub_mul,add_mul,inv_mul_cancel₀ hu] at h'
    linear_combination h'+(mul_inv_cancel₀ hb)
  change n≤9 at hn
  rcases mul_eq_zero.mp hh with h'|h'
  · have hb' : b^(n-1)=1 := by
      apply mul_right_cancel₀ hb
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤n),one_mul,sub_eq_zero.mp h']
    have ho := orderOf_dvd_of_pow_eq_one hb'
    rw [horder] at ho
    omega
  have hb' : b^(n+1)=1 := by rw [pow_succ,sub_eq_zero.mp h',inv_mul_cancel₀ hb]
  have ho := orderOf_dvd_of_pow_eq_one hb'
  rw [horder] at ho
  omega

lemma pid : IsPrincipalIdealRing R := by
  apply _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi h
  let P : Ideal R := I
  have hne : P≠⊥ := nonZeroDivisors.coe_ne_zero I
  letI : P.IsMaximal := hi.isMaximal hne
  letI : Field (R ⧸ P) := Ideal.Quotient.field P
  letI : Finite (R ⧸ P) := P.finiteQuotientOfFreeOfNeBot hne
  letI : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hc : Fintype.card (R ⧸ P) ≤ 9 := by
    rw [← Nat.card_eq_fintype_card,← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
    exact small_norm h
  have hr := congrArg (Ideal.Quotient.mk P) root_int
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at hr
  exact (small_field _ hc hr).elim

end Tredecim


namespace Tredecim
open Polynomial NumberField

def lam : R := r+2
def poly : R[X] := X^6+13*X^5+65*X^4+156*X^3+182*X^2+91*X+13

lemma differentiates : r*(poly.derivative.eval r)=13*v := by
  unfold poly v
  simp only [derivative_add,derivative_mul,derivative_X_pow,derivative_X,
      derivative_ofNat,eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_one,eval_zero]
  norm_num
  linear_combination 6*root_int

lemma extract {z : ℤ} {t : ℕ} (ht : ¬13 ∣ t)
    (h : (t:ℤ)^5=z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1) :
    ∃ d : R, ∃ u : Rˣ, (z:R)+lam=d^5*(u:R) := by
  letI := pid
  let y := -(z:R)-2
  have h₀ : poly.IsRoot r := by
    simpa [IsRoot.def,poly] using root_int
  have h₁ : poly.eval y=(t:R)^5 := by
    have hv := congrArg (fun i : ℤ => (i:R)) h
    push_cast at hv
    simp only [poly,eval_pow,eval_X,eval_mul,eval_add,eval_ofNat,y]
    linear_combination -hv
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr h₀
  have hD := differentiates
  simp only [hP,derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,
    eval_mul,eval_sub,eval_X,eval_C,sub_zero,eval_one,eval_zero,
    sub_self,zero_mul,add_zero,one_mul] at hD
  have hd : P.eval r ∣ (13:R) := by
    obtain ⟨u,hu⟩ := unit_v
    refine ⟨r*(↑(u⁻¹):R),?_⟩
    rw [← hu] at hD
    rw [← mul_assoc,mul_comm _ r,hD,mul_assoc,Units.mul_inv, mul_one]
  have he : (r-y)*(-P.eval y)=(t:R)^5 := by
    rw [hP,eval_mul,eval_sub,eval_X,eval_C] at h₁
    linear_combination h₁
  have hc : IsCoprime (t:R) (13:R) := by
    have h' : Nat.Coprime t 13 := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr ht).symm
    simpa using h'.cast (R:=R)
  have hh := (hc.pow_left (m:=5)).of_isCoprime_of_dvd_left (show r-y ∣ (t:R)^5 from ⟨_,he.symm⟩)
  have hcop : IsCoprime (r-y) (P.eval y) := by
    obtain ⟨a,ha⟩ := Polynomial.sub_dvd_eval_sub r y P
    have hu := hh.of_isCoprime_of_dvd_right hd
    rw [show P.eval r=P.eval y+(r-y)*a by linear_combination ha] at hu
    exact hu.of_add_mul_left_right
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop.neg_right he
  exact ⟨d,u,by rw [hu];unfold y lam;ring⟩

end Tredecim


namespace Tredecim
open Polynomial NumberField

def e₁ := lam
def e₂ := lam^2-2
def e₃ := lam^4-4*lam^2+2
def e₄ := lam^5-5*lam^3+5*lam
def e₅ := lam^3-3*lam
def e₆ := -1-e₁-e₂-e₃-e₄-e₅

lemma core : lam^6+lam^5-5*lam^4-4*lam^3+6*lam^2+3*lam-1=0 := by
  unfold lam
  linear_combination root_int

lemma min_r : minpoly ℤ IB.gen=f := by
  rw [generator,← RingOfIntegers.minpoly_coe]
  exact minimal_int

lemma doubling : aeval (r*(r+4)) (minpoly ℤ IB.gen)=0 := by
  rw [min_r]
  simp only [f,map_add,map_mul,map_pow,aeval_C,aeval_X,map_ofNat]
  linear_combination ((-r-4)^6+13*(-r-4)^5+65*(-r-4)^4+156*(-r-4)^3+
    182*(-r-4)^2+91*(-r-4)+13)*root_int

def τ : R →ₐ[ℤ] R := IB.lift _ doubling

lemma double_r : τ r=r*(r+4) := by
  have h := IB.lift_gen (r*(r+4)) doubling
  rw [generator] at h
  exact h
lemma next₁ : τ e₁=e₂ := by
  unfold e₁ e₂ lam
  rw [map_add,double_r,map_ofNat]
  ring
lemma next₂ : τ e₂=e₃ := by
  change τ (e₁^2-2)=e₃
  rw [map_sub,map_pow,map_ofNat,next₁]
  unfold e₂ e₃
  ring
lemma next₃ : τ e₃=e₄ := by
  have h : τ lam=lam^2-2 := next₁
  unfold e₃ e₄
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,h]
  linear_combination (lam^2-lam-2)*core
lemma next₄ : τ e₄=e₅ := by
  have h : τ lam=lam^2-2 := next₁
  unfold e₄ e₅
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,h]
  linear_combination (lam-2)*(lam^3+lam^2-2*lam-1)*core
lemma next₅ : τ e₅=e₆ := by
  have h : τ lam=lam^2-2 := next₁
  unfold e₆ e₁ e₂ e₃ e₄ e₅
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,h]
  linear_combination core
lemma next₆ : τ e₆=e₁ := by
  unfold e₆
  rw [map_sub,map_sub,map_sub,map_sub,map_sub,map_neg,map_one,next₁,next₂,next₃,next₄,next₅]
  unfold e₆
  ring

def σ : R →ₐ[ℤ] R := τ.comp (τ.comp τ)
lemma reflect₁ : σ e₁=e₄ := by simp only [σ,AlgHom.comp_apply,next₁,next₂,next₃]
lemma reflect₄ : σ e₄=e₁ := by simp only [σ,AlgHom.comp_apply,next₄,next₅,next₆]

lemma cycle (x : R) : σ (σ x)=x := by
  have he : σ.comp σ=AlgHom.id ℤ R := by
    apply IB.algHom_ext
    rw [generator,show r=e₁-2 by unfold e₁ lam;ring]
    simp only [AlgHom.comp_apply,map_sub,map_ofNat,reflect₁,reflect₄,AlgHom.id_apply]
  exact DFunLike.congr_fun he x

lemma e₁_inv : e₁*(-e₂-e₅-e₆)=1 := by
  unfold e₆ e₁ e₂ e₃ e₄ e₅
  linear_combination core

def L₁ := -2*e₁-2*e₅-e₄
def L₂ := -2*e₂-2*e₆-e₅
def L₃ := -2*e₃-2*e₁-e₆
def L₄ := -2*e₄-2*e₂-e₁
def L₅ := -2*e₅-2*e₃-e₂

lemma first_identity : e₁^5 = σ e₁ * (1+5*L₁) := by
  have he : e₄*e₁=e₆+e₃ := by
    unfold e₆ e₁ e₂ e₃ e₄ e₅
    linear_combination core
  have hf : e₄*e₅=e₄+e₂ := by
    unfold e₂ e₄ e₅
    linear_combination (lam^2-lam-2)*core
  have hg : e₄^2=e₅+2 := by
    unfold e₄ e₅
    linear_combination (lam-2)*(lam^3+lam^2-2*lam-1)*core
  have hr : e₁^5=e₄+5*(2*e₁+e₅) := by unfold e₁ e₄ e₅;ring
  have hs : e₁+e₂+e₃+e₄+e₅+e₆= -1 := by unfold e₆;ring
  rw [reflect₁]
  unfold L₁
  linear_combination hr+10*he+10*hf+5*hg+10*hs

end Tredecim


namespace Tredecim
open Polynomial NumberField

def basis : Module.Basis (Fin 6) ℤ R := IB.basis.reindex (finCongr (dimIB.trans dimB))
lemma basis_pow (i : Fin 6) : basis i=r^i.val := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.coe_basis,generator]
  rfl

lemma coefficients (x : R) :
    ∃ a b c d e f : ℤ, x=a+b*r+c*r^2+d*r^3+e*r^4+f*r^5 := by
  let h := basis.repr x
  refine ⟨h 0,h 1,h 2,h 3,h 4,h 5,?_⟩
  have hh : x=∑ i, h i • basis i := (basis.sum_repr x).symm
  rw [hh]
  simp only [Fin.sum_univ_succ,basis_pow,zsmul_eq_mul]
  norm_num
  rw [show (2:Fin 5).succ = 3 from rfl,show (2:Fin 4).succ.succ=4 from rfl,
    show (2:Fin 3).succ.succ.succ=5 from rfl]
  ring

set_option maxHeartbeats 600000 in
lemma coeff_five {a b c d e f : ℤ}
    (h : (5:R) ∣ a+b*r+c*r^2+d*r^3+e*r^4+f*r^5) :
    5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d ∧ 5 ∣ e ∧ 5 ∣ f := by
  obtain ⟨x,hx⟩ := h
  have he : a • basis 0+b • basis 1+c • basis 2+d • basis 3+e • basis 4+f • basis 5 =
      (5:ℤ) • x := by
    simp only [basis_pow,zsmul_eq_mul]
    norm_num
    exact hx
  have H (i : Fin 6) := congrArg (fun y => basis.repr y i) he
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,
    Module.Basis.repr_self_apply,smul_eq_mul] at H
  exact ⟨⟨_,by simpa using H 0⟩,⟨_,by simpa using H 1⟩,⟨_,by simpa using H 2⟩,
    ⟨_,by simpa using H 3⟩,⟨_,by simpa using H 4⟩,⟨_,by simpa using H 5⟩⟩

set_option maxHeartbeats 800000 in
lemma normal_five {a b c d e f : ℤ}
    (h : (5:R) ∣ a*e₁+b*e₂+c*e₃+d*e₄+e*e₅+f*e₆) :
    5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d ∧ 5 ∣ e ∧ 5 ∣ f := by
  have h₀ := coeff_five
    (a:=2*a+2*b+2*c+2*d+2*e-11*f)
    (b:=a+4*b+16*c+25*d+9*e-55*f)
    (c:=b+20*c+50*d+6*e-77*f)
    (d:=8*c+35*d+e-44*f) (e:=c+10*d-11*f) (f:=d-f)
    (by
      unfold e₆ e₁ e₂ e₃ e₄ e₅ lam at h
      push_cast
      convert h using 1
      ring)
  obtain ⟨⟨t,ht⟩,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,⟨x,hx⟩,⟨y,hy⟩⟩ := h₀
  obtain ⟨q,hq⟩ : 5 ∣ c-f := ⟨x-10*y,by linear_combination hx-10*hy⟩
  obtain ⟨m,hm⟩ : 5 ∣ e-f := ⟨w-8*q-35*y,by linear_combination hw-8*hq-35*hy⟩
  obtain ⟨n,hn⟩ : 5 ∣ b-f := ⟨v-20*q-50*y-6*m,by linear_combination hv-20*hq-50*hy-6*hm⟩
  obtain ⟨r,hr⟩ : 5 ∣ a-f :=
    ⟨u-4*n-16*q-25*y-9*m,by linear_combination hu-4*hn-16*hq-25*hy-9*hm⟩
  have hf : 5 ∣ f :=
    ⟨2*(r+n+q+y+m)-t,by linear_combination -ht+2*(hr+hn+hq+hy+hm)⟩
  exact ⟨(dvd_sub_left hf).mp ⟨r,hr⟩,(dvd_sub_left hf).mp ⟨n,hn⟩,
    (dvd_sub_left hf).mp ⟨q,hq⟩,(dvd_sub_left hf).mp ⟨y,hy⟩,(dvd_sub_left hf).mp ⟨m,hm⟩,hf⟩

set_option maxHeartbeats 1200000 in
lemma five_rows {a b c d e : ℤ}
    (h : (5:R) ∣ a*L₁+b*L₂+c*L₃+d*L₄+e*L₅) :
    5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d ∧ 5 ∣ e := by
  have h₀ := normal_five
    (a:=-2*a-2*c-d) (b:=-2*b-2*d-e) (c:=-2*c-2*e)
    (d:=-a-2*d) (e:=-2*a-b-2*e) (f:=-2*b-c)
    (by
      unfold L₁ L₂ L₃ L₄ L₅ at h
      push_cast
      convert h using 1
      ring)
  obtain ⟨_,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩,⟨m,hm⟩⟩ := h₀
  obtain ⟨u,hu⟩ : 5 ∣ e-2*b := ⟨c+e+2*j+m,by linear_combination 2*hj+hm⟩
  obtain ⟨v,hv⟩ : 5 ∣ d+2*b := ⟨d+2*b+2*(i+u),by linear_combination 2*hi+2*hu⟩
  obtain ⟨w,hw⟩ : 5 ∣ a-4*b := ⟨-k-2*v,by linear_combination -hk-2*hv⟩
  have hb : 5 ∣ b :=
    ⟨-2*(l+2*w+2*u)-5*b,by linear_combination -2*hl-4*hw-4*hu⟩
  have ha := dvd_add (show 5 ∣ a-4*b from ⟨w,hw⟩) (dvd_mul_of_dvd_right hb 4)
  have he := dvd_add (show 5 ∣ e-2*b from ⟨u,hu⟩) (dvd_mul_of_dvd_right hb 2)
  have hc := dvd_sub (show 5 ∣ -2*b-c from ⟨m,hm⟩) (dvd_mul_of_dvd_right hb (-2))
  have hd := dvd_sub (show 5 ∣ d+2*b from ⟨v,hv⟩) (dvd_mul_of_dvd_right hb 2)
  rw [show -2*b-c- -2*b= -c by ring] at hc
  exact ⟨by simpa using ha,hb,dvd_neg.mp hc,by simpa using hd,by simpa using he⟩

end Tredecim


namespace Tredecim
open NumberField NumberField.InfinitePlace Finset

lemma r_dependent (z : Fin 6 → Rˣ) :
    ∃ a : Fin 6 → ℤ, (∏ i, z i^a i)=1 ∧ ∃ i, a i≠0 := by
  let U : Fin 6 → Additive Rˣ := fun i => Additive.ofMul (z i)
  have hd : ¬LinearIndependent ℤ U := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    have := rank_R
    omega
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨a,?_,i,hi⟩
  simpa only [U,toMul_sum,toMul_zsmul,toMul_ofMul,toMul_zero] using congrArg Additive.toMul ha

lemma r_fifth_eq {u : Rˣ} (h : u^5=1) : u=1 := by
  letI : IsTotallyReal K := nrComplexPlaces_eq_zero_iff.mp totally_real
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let ψ := (IsTotallyReal.complexEmbedding_isReal φ).embedding
  apply Units.ext
  apply RingOfIntegers.coe_injective
  apply ψ.injective
  apply (show Odd (5:ℕ) by decide).strictMono_pow.injective
  change (ψ (algebraMap R K (u:R)))^5=(ψ (algebraMap R K ((1:Rˣ):R)))^5
  rw [← map_pow,← map_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,map_one,map_one,one_pow]

lemma r_relation (z : Fin 6 → Rˣ) :
    ∃ a : Fin 6 → ℤ, (∏ i, z i^a i)=1 ∧ ∃ i, ¬5 ∣ a i := by
  by_contra! hh
  have hd (n : ℕ) (a : Fin 6 → ℤ) (ha : (∏ i, z i^a i)=1) :
      ∀ i, (5:ℤ)^n ∣ a i := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      choose b hb using hh a ha
      have h₅ : (∏ i, z i^b i)^5=1 := by
        rw [← Finset.prod_pow]
        refine Eq.trans ?_ ha
        apply prod_congr rfl
        intro i _
        rw [hb,← zpow_natCast (z i^b i) 5,← zpow_mul,Nat.cast_ofNat,mul_comm]
      have hi := ih b (r_fifth_eq h₅)
      intro i
      rw [pow_succ',hb]
      exact mul_dvd_mul_left _ (hi i)
  obtain ⟨a,ha,i,hi⟩ := r_dependent z
  have hk : ∀ n : ℕ, n<5^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have hb := Int.natAbs_dvd_natAbs.mpr (hd (a i).natAbs a ha i)
  rw [Int.natAbs_pow] at hb
  exact (hk _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hb)

/-- An element of 1+5mR with a specified linear term. -/
def LinearTerm {A : Type*} [CommRing A] (m : A) (u : Aˣ) (x : A) : Prop :=
  ∃ b : A, (u:A)=1+5*m*(x+5*b)

section ModFive
variable {A : Type*} [CommRing A] {m x y : A} {u v : Aˣ}

lemma LinearTerm.product (hu : LinearTerm m u x) (hv : LinearTerm m v y) :
    LinearTerm m (u*v) (x+y) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a+b+m*(x+5*a)*(y+5*b),?_⟩
  rw [Units.val_mul,ha,hb]
  ring

lemma LinearTerm.inverse (hu : LinearTerm m u x) :
    LinearTerm m u⁻¹ (-x) := by
  obtain ⟨a,ha⟩ := hu
  have ht : (u:A)*↑(u⁻¹)=1 := u.val_inv
  rw [ha] at ht
  refine ⟨-a+m*(x+5*a)^2*↑(u⁻¹),?_⟩
  linear_combination (1-5*m*(x+5*a))*ht

lemma LinearTerm.scale (hu : LinearTerm m u x) (a : ℤ) :
    LinearTerm m (u^a) (a*x) := by
  induction a using Int.induction_on with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    rw [zpow_add,zpow_one,Int.cast_add,Int.cast_one,add_mul,one_mul]
    exact ih.product hu
  | pred n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,Int.cast_add,
      show ((-1:ℤ):A)= -1 by norm_num,add_mul,neg_one_mul]
    exact ih.product hu.inverse

lemma LinearTerm.fifth (hu : LinearTerm m u x) : LinearTerm (5*m) (u^5) x := by
  obtain ⟨a,ha⟩ := hu
  let b := x+5*a
  refine ⟨a+2*m*b^2+10*m^2*b^3+25*m^3*b^4+25*m^4*b^5,?_⟩
  rw [Units.val_pow_eq_pow_val,ha]
  unfold b
  ring

lemma LinearTerm.lift (hu : LinearTerm 1 u x) (n : ℕ) :
    LinearTerm ((5:A)^n) (u^(5^n:ℕ)) x := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ' (5:A),pow_succ (5:ℕ),pow_mul]
    exact ih.fifth

end ModFive

def twist : Rˣ →* Rˣ where
  toFun u := u^5*(Units.map σ.toMonoidHom u)⁻¹
  map_one' := by simp
  map_mul' x y := by
    rw [mul_pow,map_mul,mul_inv_rev]
    ac_rfl

lemma linear_iff (u : Rˣ) (x : R) :
    LinearTerm 1 (twist u) x ↔ (25:R) ∣ (u:R)^5-σ (u:R)*(1+5*x) := by
  let v := Units.map σ.toMonoidHom u
  have h : (twist u:R)*(v:R)=(u:R)^5 := by
    change ((u^5*v⁻¹:Rˣ):R)*(v:R)=_
    rw [Units.val_mul,mul_assoc,Units.inv_mul,mul_one,Units.val_pow_eq_pow_val]
  change LinearTerm 1 (twist u) x ↔ (25:R) ∣ (u:R)^5-(v:R)*(1+5*x)
  rw [← h]
  constructor
  · rintro ⟨r,hr⟩
    rw [hr]
    exact ⟨r*v,by ring⟩
  rintro ⟨r,hr⟩
  refine ⟨r*↑(v⁻¹),?_⟩
  linear_combination ↑(v⁻¹)*hr+(-(twist u:R)+1+5*x)*v.val_inv

lemma fifth_of_power {v k : Rˣ} {c : ℤ} (hc : ¬5 ∣ c)
    (he : v^c=k^5) : ∃ y : Rˣ, v=y^5 := by
  obtain ⟨r,s,h⟩ : ∃ r s : ℤ, c*r+5*s=1 := by
    rcases (by omega : c%5=1 ∨ c%5=2 ∨ c%5=3 ∨ c%5=4) with h|h|h|h
    · exact ⟨1,(1-c)/5,by omega⟩
    · exact ⟨3,(1-3*c)/5,by omega⟩
    · exact ⟨2,(1-2*c)/5,by omega⟩
    exact ⟨4,(1-4*c)/5,by omega⟩
  refine ⟨k^r*v^s,?_⟩
  calc
    v = v^(c*r+5*s) := by rw [h,zpow_one]
    _ = (k^5)^r*(v^(5:ℤ))^s := by rw [zpow_add,zpow_mul,zpow_mul v 5,he]
    _ = _ := by
      rw [mul_pow,← zpow_natCast k 5,← zpow_natCast (k^r) 5,← zpow_natCast (v^s) 5]
      simp only [← zpow_mul,Nat.cast_ofNat,mul_comm (5:ℤ)]

end Tredecim


namespace Tredecim
open Finset

def U₁ : Rˣ := ⟨e₁, -e₂-e₅-e₆, e₁_inv, by rw [mul_comm,e₁_inv]⟩
def stepU := Units.map τ.toMonoidHom
def U₂ := stepU U₁
def U₃ := stepU U₂
def U₄ := stepU U₃
def U₅ := stepU U₄

lemma trace_next {u : Rˣ} {x y : R} (hu : (u:R)^5=σ (u:R)*(1+5*x)) (hy : τ x=y) :
    (stepU u:R)^5=σ (stepU u:R)*(1+5*y) := by
  have h := congrArg τ hu
  rw [map_pow,map_mul,map_add,map_one,map_mul,map_ofNat,hy] at h
  exact h

lemma row₁ : (U₁:R)^5=σ (U₁:R)*(1+5*L₁) := first_identity
lemma row₂ : (U₂:R)^5=σ (U₂:R)*(1+5*L₂) := by
  apply trace_next row₁
  simp only [L₁,L₂,map_sub,map_mul,map_neg,map_ofNat,next₁,next₅,next₄]
lemma row₃ : (U₃:R)^5=σ (U₃:R)*(1+5*L₃) := by
  apply trace_next row₂
  simp only [L₂,L₃,map_sub,map_mul,map_neg,map_ofNat,next₂,next₆,next₅]
lemma row₄ : (U₄:R)^5=σ (U₄:R)*(1+5*L₄) := by
  apply trace_next row₃
  simp only [L₃,L₄,map_sub,map_mul,map_neg,map_ofNat,next₃,next₁,next₆]
lemma row₅ : (U₅:R)^5=σ (U₅:R)*(1+5*L₅) := by
  apply trace_next row₄
  simp only [L₄,L₅,map_sub,map_mul,map_neg,map_ofNat,next₄,next₂,next₁]

set_option maxHeartbeats 1600000 in
lemma log_zero {u : Rˣ} (hu : LinearTerm 1 (twist u) 0) : ∃ w : Rˣ, u=w^5 := by
  obtain ⟨x,hx,j,hj⟩ := r_relation ![U₁,U₂,U₃,U₄,U₅,u]
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let k := x 5
  have hrel : U₁^a*(U₂^b*(U₃^c*(U₄^d*(U₅^e*u^k))))=1 := by
    simpa [Fin.prod_univ_succ,a,b,c,d,e,k] using hx
  have H (w : Rˣ) (y : R) (hw : (w:R)^5=σ (w:R)*(1+5*y)) :
      LinearTerm 1 (twist w) y := (linear_iff w y).mpr (by rw [hw,sub_self];exact dvd_zero _)
  have h₅ := ((H _ _ row₅).scale e).product (hu.scale k)
  have h₄ := ((H _ _ row₄).scale d).product h₅
  have h₃ := ((H _ _ row₃).scale c).product h₄
  have h₂ := ((H _ _ row₂).scale b).product h₃
  obtain ⟨r,hr⟩ := ((H _ _ row₁).scale a).product h₂
  have he := congrArg twist hrel
  simp only [map_mul,map_zpow,map_one] at he
  rw [he,Units.val_one,mul_zero,add_zero] at hr
  have hd : (5:R) ∣ a*L₁+b*L₂+c*L₃+d*L₄+e*L₅ := by
    refine ⟨-r,?_⟩
    apply mul_left_cancel₀ (by norm_num : (5:R)≠0)
    linear_combination -hr
  obtain ⟨ha,hb,hc,hd,he⟩ := five_rows hd
  have hk : ¬5 ∣ k := by
    intro h
    apply hj
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    exact h
  obtain ⟨l,hl⟩ := ha
  obtain ⟨m,hm⟩ := hb
  obtain ⟨n,hn⟩ := hc
  obtain ⟨o,ho⟩ := hd
  obtain ⟨q,hq⟩ := he
  apply fifth_of_power (k:=(U₁^l*U₂^m*U₃^n*U₄^o*U₅^q)⁻¹) hk
  rw [inv_pow]
  apply eq_inv_of_mul_eq_one_right
  have hh (v : Rˣ) (i : ℤ) : (v^i)^5=v^((5:ℤ)*i) := by
    rw [← zpow_natCast (v^i) 5,← zpow_mul,Nat.cast_ofNat,mul_comm]
  simp only [mul_pow,hh,← hl,← hm,← hn,← ho,← hq,mul_assoc]
  exact hrel

end Tredecim


namespace Tredecim

lemma frob_int (a : ℤ) : (5:R) ∣ (a:R)^5-σ (a:R) := by
  have h₅ : Nat.Prime 5 := by decide
  letI : Fact (Nat.Prime 5) := ⟨h₅⟩
  have h : ((5:ℕ):ℤ) ∣ a^5-a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,ZMod.pow_card,sub_self]
  obtain ⟨b,hb⟩ := h
  rw [map_intCast]
  refine ⟨(b:R),?_⟩
  simpa using congrArg (fun n : ℤ => (n:R)) hb

lemma frob_add {x y : R} (hx : 5 ∣ x^5-σ x) (hy : 5 ∣ y^5-σ y) :
    5 ∣ (x+y)^5-σ (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b+x^4*y+2*x^3*y^2+2*x^2*y^3+x*y^4,?_⟩
  rw [map_add]
  linear_combination ha+hb

lemma frob_mul {x y : R} (hx : 5 ∣ x^5-σ x) (hy : 5 ∣ y^5-σ y) :
    5 ∣ (x*y)^5-σ (x*y) := by
  rw [mul_pow,map_mul]
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*y^5+σ x*b,by linear_combination y^5*ha+σ x*hb⟩


lemma frob (x : R) : 5 ∣ x^5-σ x := by
  obtain ⟨a,b,c,d,e,f,hx⟩ := coefficients x
  have h : 5 ∣ e₁^5-σ e₁ := ⟨σ e₁*L₁,by rw [first_identity];ring⟩
  have hr := frob_add h (frob_int (-2))
  rw [show e₁+((-2:ℤ):R)=r by unfold e₁ lam;norm_num] at hr
  have hh (k : ℕ) : 5 ∣ (r^k)^5-σ (r^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ r k];exact frob_mul ih hr
  rw [hx]
  exact frob_add (frob_add (frob_add (frob_add (frob_add (frob_int a)
    (frob_mul (frob_int b) hr)) (frob_mul (frob_int c) (hh 2)))
    (frob_mul (frob_int d) (hh 3))) (frob_mul (frob_int e) (hh 4)))
    (frob_mul (frob_int f) (hh 5))

lemma lift_five {x y : R} (h : 5 ∣ x-y) : 25 ∣ x^5-y^5 := by
  obtain ⟨a,ha⟩ := h
  rw [show x=y+5*a by linear_combination ha]
  exact ⟨a*y^4+10*a^2*y^3+50*a^3*y^2+125*a^4*y+125*a^5,by ring⟩

lemma fifth_good (x : R) : 25 ∣ (x^5)^5-σ (x^5) := by
  rw [map_pow]
  exact lift_five (frob x)

def Good (x L : R) : Prop := (25:R) ∣ x^5-σ x*(1+5*L)

lemma transfer {x y L : R} (h : Good y L) (hd : 25 ∣ x-y) : Good x L := by
  have h₅ : 5 ∣ x-y := dvd_trans (show (5:R) ∣ 25 from ⟨5,by norm_num⟩) hd
  have h₁ := lift_five h₅
  have h₂ : (25:R) ∣ σ x-σ y := by
    simpa only [map_ofNat,map_sub] using map_dvd σ hd
  have hl := dvd_sub (dvd_add h₁ h) (dvd_mul_of_dvd_left h₂ (1+5*L))
  unfold Good
  convert hl using 1
  ring

lemma extract_good {x L d : R} (u : Rˣ) (h : Good x L) (he : x=d^5*(u:R))
    (hc : IsCoprime (25:R) x) : LinearTerm 1 (twist u) L := by
  have h₀ : IsCoprime (25:R) (d^5) := hc.of_isCoprime_of_dvd_right ⟨_,he⟩
  have h₁ : IsCoprime (25:R) (σ (d^5)) := by
    have hh := h₀.map σ.toRingHom
    change IsCoprime (σ (25:R)) (σ (d^5)) at hh
    rwa [map_ofNat] at hh
  rw [linear_iff]
  apply h₁.dvd_of_dvd_mul_left
  unfold Good at h
  rw [he,map_mul,mul_pow] at h
  have hl := dvd_sub h (dvd_mul_of_dvd_left (fifth_good d) ((u:R)^5))
  convert hl using 1
  ring

lemma decompose {x L d : R} {u v : Rˣ} (h : Good x L) (he : x=d^5*(u:R))
    (hc : IsCoprime (25:R) x) (hv : LinearTerm 1 (twist v) L) :
    ∃ w : R, x=(v:R)*w^5 := by
  have hu := extract_good u h he hc
  obtain ⟨a,ha⟩ := log_zero (u:=u*v⁻¹) (by rw [map_mul,map_inv,← sub_self L,sub_eq_add_neg];exact hu.product hv.inverse)
  refine ⟨d*(a:R),?_⟩
  have h' : u=a^5*v := by rw [← ha,mul_assoc,inv_mul_cancel,mul_one]
  rw [he,h',Units.val_mul,Units.val_pow_eq_pow_val]
  ring


lemma untwist {z : ℤ} {t : ℕ} (ht : ¬13 ∣ t) (hz : (25:R) ∣ z)
    (h : (t:ℤ)^5=z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1) :
    ∃ w : R, (z:R)+e₁=e₁*w^5 := by
  obtain ⟨d,u,hu⟩ := extract ht h
  have h₀ : Good e₁ L₁ := by unfold Good;rw [first_identity,sub_self];exact dvd_zero _
  have ha : (25:R) ∣ (z:R)+e₁-e₁ := by rwa [add_sub_cancel_right]
  have hb : IsCoprime (25:R) ((z:R)+e₁) := by
    obtain ⟨q,hq⟩ := hz
    rw [hq]
    exact (show IsCoprime (25:R) e₁ from
      ⟨0,-e₂-e₅-e₆,by rw [zero_mul,zero_add,mul_comm,e₁_inv]⟩).mul_add_left_right _
  exact decompose (transfer h₀ ha) hu hb ((linear_iff U₁ L₁).mpr h₀)

def invL : R := -e₂-e₅-e₆
lemma mul_invL : invL*e₁=1 := (mul_comm _ _).trans e₁_inv

lemma initial_div {z : ℤ} {h : R} (he : (z:R)+e₁=e₁*h^5) (hz : (25:R) ∣ z) :
    5 ∣ h-1 := by
  have hh : 5 ∣ h^5-1 := by
    obtain ⟨t,ht⟩ := hz
    exact ⟨5*t*invL,by linear_combination -invL*he+invL*ht+(1-h^5)*mul_invL⟩
  have hv : 5 ∣ σ h-1 := by simpa using dvd_sub hh (frob h)
  simpa only [map_ofNat,map_sub,cycle,map_one] using map_dvd σ hv

end Tredecim


namespace Tredecim
open NumberField Polynomial

def ratio : Rˣ := U₄ * U₁⁻¹
lemma ratio_mul : (ratio:R)*e₁=e₄ := by
  have he : (U₄:R)=e₄ := reflect₁
  change ((U₄*U₁⁻¹:Rˣ):R)*(U₁:R)=_
  rw [Units.val_mul,mul_assoc,Units.inv_mul,mul_one,he]

lemma ratio_not_fifth (x : K) : x^5≠((ratio:R):K) := by
  intro h
  have hx : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0<5) (by rw [h];exact (ratio:R).property)
  let y : R := ⟨x,hx⟩
  have hy : y^5=(ratio:R) := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,map_pow]
    exact h
  have hv : LinearTerm 1 (twist ratio) 0 := by
    rw [linear_iff,hy.symm, mul_zero,add_zero,mul_one]
    exact fifth_good y
  have hh : LinearTerm 1 (twist ratio) (L₄+ -L₁) := by
    have h₁ := (linear_iff U₁ L₁).mpr (by rw [row₁,sub_self];exact dvd_zero _)
    have h₄ := (linear_iff U₄ L₄).mpr (by rw [row₄,sub_self];exact dvd_zero _)
    rw [ratio,map_mul,map_inv]
    exact h₄.product h₁.inverse
  obtain ⟨u,hu⟩ := hv
  obtain ⟨v,hv⟩ := hh
  have hd := (five_rows (a:= -1) (b:=0) (c:=0) (d:=1) (e:=0) (by
    refine ⟨u-v,?_⟩
    push_cast
    apply mul_left_cancel₀ (by norm_num : (5:R)≠0)
    linear_combination hu-hv)).1
  norm_num at hd

def bin : K[X] := X^5-C ((ratio:R):K)
instance bin_irred : Fact (Irreducible bin) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_five ratio_not_fifth⟩
abbrev M := AdjoinRoot bin
def w : M := AdjoinRoot.root bin
def ψ : M := w+w⁻¹

lemma bin_deg : bin.natDegree=5 := natDegree_X_pow_sub_C
lemma deg_M : Module.finrank K M=5 := by
  rw [(AdjoinRoot.powerBasis bin_irred.out.ne_zero).finrank,AdjoinRoot.powerBasis_dim,bin_deg]

lemma w_fifth : w^5=algebraMap K M ((ratio:R):K) := by
  have h := AdjoinRoot.mk_self (f:=bin)
  change AdjoinRoot.mk bin (X^5-C ((ratio:R):K))=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

lemma w_ne : w≠0 := by
  intro h
  have hz := w_fifth
  rw [h,zero_pow (by decide : (5:ℕ)≠0)] at hz
  apply ratio.ne_zero
  apply RingOfIntegers.coe_injective
  apply (algebraMap K M).injective
  simp only [RingOfIntegers.coe_eq_algebraMap,map_zero]
  exact hz.symm

lemma degree_psi : (minpoly K ψ).natDegree=5 := by
  have hm' : bin.Monic := monic_X_pow_sub_C _ (by decide : (5:ℕ)≠0)
  letI : Module.Finite K M := hm'.finite_adjoinRoot
  have hd := minpoly.degree_dvd (K:=K) (IsIntegral.of_finite K ψ)
  rw [deg_M] at hd
  refine ((Nat.dvd_prime Nat.prime_five).mp hd).resolve_left ?_
  intro he
  obtain ⟨x,hx⟩ := minpoly.natDegree_eq_one_iff.mp he
  have hp : (minpoly K w).natDegree=5 := by
    have hm : bin.Monic := monic_X_pow_sub_C _ (by decide : (5:ℕ)≠0)
    rw [show minpoly K w=bin from AdjoinRoot.minpoly_powerBasis_gen_of_monic hm,bin_deg]
  let q : K[X] := X^2-C x*X+1
  have hq : q.natDegree=2 := by unfold q;compute_degree!
  have hh : aeval w q=0 := by
    rw [show q=X^2-C x*X+1 from rfl,map_add,map_sub,map_pow,map_mul,aeval_C,aeval_X,map_one,hx]
    unfold ψ
    rw [add_mul,inv_mul_cancel₀ w_ne,sq]
    ring
  have hn : q≠0 := by intro h;rw [h,natDegree_zero] at hq;omega
  have ht := Polynomial.natDegree_le_of_dvd (minpoly.dvd K w hh) hn
  omega

end Tredecim

namespace TreBase
open Polynomial NumberField NumberField.InfinitePlace

def f : ℤ[X] := X^3+X^2-4*X+1
def p := f.map (Int.castRingHom ℚ)
lemma fm : f.Monic := by unfold f;monicity <;> norm_num
lemma fd : f.natDegree=3 := by unfold f;compute_degree!

lemma irr : Irreducible f := by
  let g : ℤ[X] := X^3+C 13*X^2+C 52*X+C 65
  have hg : taylorEquiv (4:ℤ) f=g := by
    change taylor (4:ℤ) f=g
    rw [taylor_apply]
    unfold f g
    simp only [sub_comp,add_comp,mul_comp,pow_comp,X_comp,ofNat_comp,one_comp,map_ofNat,map_one]
    ring
  rw [← MulEquiv.irreducible_iff (taylorEquiv (4:ℤ)),hg]
  have gm : g.Monic := by unfold g;monicity <;> norm_num
  have gd : g.natDegree=3 := by unfold g;compute_degree!
  have hd : g.degree=(3:ℕ) := by rw [degree_eq_natDegree gm.ne_zero,gd]
  have hp : (Ideal.span {(13:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (13:ℤ)≠0)).mpr (by norm_num)
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ gm.isPrimitive
  · rw [gm.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hd,Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  · rw [hd];norm_num
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  norm_num [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

abbrev R := AdjoinRoot f
def l : R := AdjoinRoot.root f
instance dom : IsDomain R := AdjoinRoot.isDomain_of_prime irr.prime

lemma l_eq : l^3+l^2-4*l+1=0 := by
  have h := AdjoinRoot.mk_self (f:=f)
  change AdjoinRoot.mk f (X^3+X^2-4*X+1)=0 at h
  rw [map_add,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,AdjoinRoot.mk_X] at h
  exact h

lemma coordinates (x : R) : ∃ a b c : ℤ, x=(a:R)+b*l+c*l^2 := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  let h := g %ₘ f
  have he : AdjoinRoot.mk f h=AdjoinRoot.mk f g := AdjoinRoot.mk_leftInverse fm (AdjoinRoot.mk f g)
  have hd : f.degree≤(3:ℕ) := by rw [degree_eq_natDegree fm.ne_zero,fd]
  refine ⟨h.coeff 0,h.coeff 1,h.coeff 2,?_⟩
  have hs : (∑ i : Fin 3, monomial i (h.coeff i))=h := sum_modByMonic_coeff (p:=g) fm hd
  rw [← he]
  conv_lhs => rw [← hs]
  simp [Fin.sum_univ_succ,← C_mul_X_pow_eq_monomial,C_eq_intCast,l,add_assoc]

end TreBase

namespace TreBase
open Polynomial NumberField NumberField.InfinitePlace

instance p_irred : Fact (Irreducible p) := ⟨
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast fm.isPrimitive).mp irr⟩

abbrev K := AdjoinRoot p
def α : K := AdjoinRoot.root p
lemma alpha_cubic : α^3+α^2-4*α+1=0 := by
  have h := AdjoinRoot.mk_self (f:=p)
  have hf : p=X^3+X^2-4*X+1 := by simp [p,f]
  have ht : AdjoinRoot.mk p (X^3+X^2-4*X+1)=0 := by rw [← hf];exact h
  rw [map_add,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,AdjoinRoot.mk_X] at ht
  exact ht

lemma degree : Module.finrank ℚ K=3 := by
  rw [(AdjoinRoot.powerBasis p_irred.out.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact (fm.natDegree_map _).trans fd

lemma rank_units : Module.finrank ℤ (Additive (𝓞 K)ˣ)≤2 := by
  rw [NumberField.Units.finrank_eq,NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h := card_add_two_mul_card_eq_rank K
  rw [degree] at h
  omega

def integerRoot : 𝓞 K := ⟨α,by
  change IsIntegral ℤ α
  refine ⟨f,fm,?_⟩
  simpa [f] using alpha_cubic⟩

lemma integer_cubic : integerRoot^3+integerRoot^2-4*integerRoot+1=0 := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat,map_mul,map_add,map_sub,map_one,map_zero]
  exact alpha_cubic

def embed : R →+* 𝓞 K :=
  AdjoinRoot.lift (Int.castRingHom _) integerRoot (by
    simp only [f,eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_ofNat,eval₂_one]
    exact integer_cubic)

lemma embed_l : embed l=integerRoot := AdjoinRoot.lift_root _

lemma embed_mk (g : ℤ[X]) : (embed (AdjoinRoot.mk f g):K)=
    AdjoinRoot.mk p (g.map (Int.castRingHom ℚ)) := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [map_add,map_add,Polynomial.map_add,map_add]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_add] at *
    rw [hg,hh]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      map_mul (AdjoinRoot.mk p),map_pow (AdjoinRoot.mk p),AdjoinRoot.mk_X,AdjoinRoot.mk_C]
    have hc : AdjoinRoot.of f c=(c:R) := by simpa using map_intCast (AdjoinRoot.of f) c
    rw [hc]
    change (embed ((c:R)*l^n):K)=((c:ℚ):K)*α^n
    rw [map_mul,map_pow,embed_l,map_intCast]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_intCast]
    have h : ((c:ℚ):K)=(c:K) := by
      change AdjoinRoot.of p (c:ℚ)=(c:K)
      rw [map_intCast]
    rw [h];rfl

lemma embed_injective : Function.Injective embed := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  let v := g %ₘ f
  have h₁ : AdjoinRoot.mk f v=AdjoinRoot.mk f g := AdjoinRoot.mk_leftInverse fm (AdjoinRoot.mk f g)
  rw [← h₁] at hx ⊢
  have hv : AdjoinRoot.mk p (v.map (Int.castRingHom ℚ))=0 := by rw [← embed_mk,hx];rfl
  by_cases hz : v=0
  · rw [hz,map_zero]
  have hne : v.map (Int.castRingHom ℚ)≠0 :=
    (Polynomial.map_ne_zero_iff (f:=Int.castRingHom ℚ) (Int.cast_injective (α:=ℚ))).mpr hz
  have hdeg : (v.map (Int.castRingHom ℚ)).degree<p.degree := by
    unfold p
    rw [degree_map_eq_of_injective (f:=Int.castRingHom ℚ) (Int.cast_injective (α:=ℚ)),
      degree_map_eq_of_injective (f:=Int.castRingHom ℚ) (Int.cast_injective (α:=ℚ))]
    exact degree_modByMonic_lt g fm
  exact (AdjoinRoot.mk_ne_zero_of_degree_lt (fm.map _) hne hdeg hv).elim

lemma into_real : ∃ ι : R →+* ℝ, Function.Injective ι := by
  classical
  have ht := nrRealPlaces_pos_of_odd_finrank (K:=K) (by rw [degree];decide)
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp ht
  let φ := embedding_of_isReal w.property
  let ι := algebraMap (𝓞 K) K
  exact ⟨φ.comp (ι.comp embed),φ.injective.comp (RingOfIntegers.coe_injective.comp embed_injective)⟩

instance charZero : CharZero R := by
  obtain ⟨φ,_⟩ := into_real
  exact ⟨fun a b h => by
    have he := congrArg φ h
    rw [map_natCast,map_natCast] at he
    exact_mod_cast he⟩

end TreBase


namespace Tredecim
open Polynomial NumberField

def a : R := e₁+e₄
lemma a_fixed : σ a=a := by rw [a,map_add,reflect₁,reflect₄,add_comm]
lemma join_product : e₁*e₄=e₆+e₃ := by unfold e₆ e₁ e₂ e₃ e₄ e₅;linear_combination core
lemma norm_relative : e₁*e₄=a^2+a-3 := by
  have he : e₁^2=e₂+2 := by unfold e₂ e₁;ring
  have hf : e₄^2=e₅+2 := by
    unfold e₄ e₅
    linear_combination (lam-2)*(lam^3+lam^2-2*lam-1)*core
  have hs : e₁+e₂+e₃+e₄+e₅+e₆= -1 := by unfold e₆;ring
  unfold a
  linear_combination -he-hf-join_product-hs

lemma a_cubic : a^3+a^2-4*a+1=0 := by
  have hc : e₁*e₃=e₅+e₄ := by unfold e₁ e₃ e₄ e₅;ring
  have hf : e₁*e₆=e₄+e₆ := by unfold e₆ e₁ e₂ e₃ e₄ e₅;linear_combination -core
  have hd := congrArg σ hc
  have hb := congrArg σ hf
  have h₃ : σ e₃=e₆ := by simp only [σ,AlgHom.comp_apply,next₃,next₄,next₅]
  have h₅ : σ e₅=e₂ := by simp only [σ,AlgHom.comp_apply,next₅,next₆,next₁]
  have h₆ : σ e₆=e₃ := by simp only [σ,AlgHom.comp_apply,next₆,next₁,next₂]
  simp only [map_mul,map_add,reflect₁,reflect₄,h₃,h₅,h₆] at hd hb
  have hs : e₁+e₂+e₃+e₄+e₅+e₆= -1 := by unfold e₆;ring
  have hu : a*(e₆+e₃)=a-1 := by unfold a;linear_combination hc+hf+hd+hb+hs
  linear_combination hu+a*join_product-a*norm_relative

def j₀ : TreBase.R →+* R := AdjoinRoot.lift (Int.castRingHom _) a (by
  simp only [TreBase.f,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_one,eval₂_ofNat]
  exact a_cubic)
lemma j_zero : j₀ TreBase.l=a := AdjoinRoot.lift_root _
lemma scalar_fixed (x : TreBase.R) : σ (j₀ x)=j₀ x := by
  obtain ⟨a,b,c,rfl⟩ := TreBase.coordinates x
  simp only [map_add,map_mul,map_pow,map_intCast,j_zero,a_fixed]

lemma coe_cubic : (a:K)^3+(a:K)^2-4*(a:K)+1=0 := by
  simpa only [map_add,map_mul,map_pow,map_one,map_sub,map_ofNat,map_zero] using
    congrArg (algebraMap R K) a_cubic

def J : TreBase.K →+* K := AdjoinRoot.lift (algebraMap ℚ K) (a:K) (by
  have hp : TreBase.p=X^3+X^2-4*X+1 := by simp [TreBase.p,TreBase.f]
  rw [hp]
  simp only [eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_one,eval₂_ofNat]
  exact coe_cubic)

def baseFieldMap : TreBase.R →+* TreBase.K :=
  (algebraMap (𝓞 TreBase.K) TreBase.K).comp TreBase.embed
lemma base_l : baseFieldMap TreBase.l=TreBase.α := by
  rw [baseFieldMap,RingHom.comp_apply,TreBase.embed_l]
  rfl
lemma J_l : J TreBase.α=(a:K) := AdjoinRoot.lift_root _
lemma J_map (x : TreBase.R) : J (baseFieldMap x)=(j₀ x:K) := by
  obtain ⟨a,b,c,rfl⟩ := TreBase.coordinates x
  simp only [RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_pow,map_intCast,j_zero,base_l,J_l]

lemma j_injective : Function.Injective j₀ := by
  intro x y he
  apply TreBase.embed_injective
  apply RingOfIntegers.coe_injective
  apply J.injective
  change J (baseFieldMap x)=J (baseFieldMap y)
  rw [J_map,J_map,he]

lemma not_fixed : e₁≠e₄ := by
  intro h
  have hh : (5:R) ∣ (-1:ℤ)*e₁+(0:ℤ)*e₂+(0:ℤ)*e₃+(1:ℤ)*e₄+(0:ℤ)*e₅+(0:ℤ)*e₆ := by
    rw [h];simp
  have hn := (normal_five hh).1
  norm_num at hn

end Tredecim


namespace TreBase
open Polynomial NumberField

def c : R := l^2+l-3
def κ : R := 2*l^2+3*l-3
def ι := Tredecim.baseFieldMap
lemma i_l : ι l=α := Tredecim.base_l
lemma i_inj : Function.Injective ι := RingOfIntegers.coe_injective.comp embed_injective

lemma l_unit : l*(4-l-l^2)=1 := by linear_combination -l_eq
lemma c_unit : c*(l^2+2*l-1)=1 := by unfold c;linear_combination (l+2)*l_eq
lemma kap : κ*c=l^2-2*c := by unfold κ c;linear_combination (2*l+3)*l_eq
lemma lc : l*c=l-1 := by unfold c;linear_combination l_eq

def tPoly : R[X] := X^5-5*X^3+5*X-C κ
def kPoly : K[X] := X^5-5*X^3+5*X-C (ι κ)
lemma t_monic : tPoly.Monic := by unfold tPoly;monicity <;> norm_num
lemma k_monic : kPoly.Monic := by unfold kPoly;monicity <;> norm_num
lemma t_degree : tPoly.natDegree=5 := by unfold tPoly;compute_degree!
lemma k_degree : kPoly.natDegree=5 := by unfold kPoly;compute_degree!

end TreBase

namespace Tredecim
open NumberField Polynomial

lemma j_c : j₀ TreBase.c = e₁*e₄ := by
  rw [TreBase.c,map_sub,map_add,map_pow,j_zero,map_ofNat,norm_relative]

lemma rho_sum : (ratio:R)+((ratio⁻¹):Rˣ)=j₀ TreBase.κ := by
  have h₁ : e₁≠0 := U₁.ne_zero
  have h₄ : e₄≠0 := by
    intro h
    apply h₁
    rw [← reflect₄,h,map_zero]
  have h := congrArg j₀ TreBase.kap
  rw [map_mul,j_c,map_sub,map_mul,map_pow,map_ofNat,j_zero,j_c] at h
  have hv : (↑(ratio⁻¹):R)*e₄=e₁ := by
    rw [← ratio_mul,← mul_assoc,Units.inv_mul,one_mul]
  apply mul_right_cancel₀ (mul_ne_zero h₁ h₄)
  rw [h]
  unfold a
  linear_combination e₄*ratio_mul+e₁*hv

lemma psi_equation : ψ^5-5*ψ^3+5*ψ = algebraMap K M (j₀ TreBase.κ:K) := by
  have hh : (algebraMap K M (↑(ratio⁻¹):R))= (w^5)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [w_fifth,← map_mul,RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
      ← map_mul,Units.inv_mul,map_one,map_one]
  rw [← rho_sum,RingOfIntegers.coe_eq_algebraMap,map_add,map_add]
  rw [RingOfIntegers.coe_eq_algebraMap] at hh
  rw [hh,← w_fifth]
  unfold ψ
  have := w_ne
  field_simp
  ring

lemma irreducible_psi : Irreducible (TreBase.kPoly.map J) := by
  have hm := TreBase.k_monic.map J
  have hr : aeval ψ (TreBase.kPoly.map J)=0 := by
    simp only [TreBase.kPoly,TreBase.ι,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_C,Polynomial.map_X,
      map_sub,map_add,map_mul,map_ofNat,map_pow,aeval_X,aeval_C,J_map]
    exact sub_eq_zero.mpr psi_equation
  have hi : IsIntegral K ψ := ⟨_,hm,hr⟩
  have e := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd K ψ hr)
    (by rw [degree_psi,TreBase.k_monic.natDegree_map,TreBase.k_degree])
  rw [e]
  exact minpoly.irreducible hi

end Tredecim

namespace TreBase
open Polynomial NumberField

instance k_irr : Fact (Irreducible kPoly) := ⟨Monic.irreducible_of_irreducible_map Tredecim.J kPoly
  k_monic Tredecim.irreducible_psi⟩

end TreBase


namespace TreBase
open Polynomial NumberField

lemma kap_cubic : κ^3-6*κ^2-κ+31=0 := by
  have h : κ^2=5*l^2+10*l+1 := by unfold κ;linear_combination (4*l+8)*l_eq
  rw [pow_succ κ 2,h]
  unfold κ
  linear_combination (10*l+25)*l_eq

lemma outside {x : ℝ} (h : x^3-6*x^2-x+31=0) : 4<x^2 := by
  by_contra! hx
  have hg : -2≤x := by nlinarith
  have hm := mul_nonneg (by linarith : 0≤x+2) (by nlinarith [sq_nonneg (x-1)] : 0≤x^2-2*x+3)
  nlinarith

lemma ray {x : ℝ} (h : 4<(x^5-5*x^3+5*x)^2) : 4<x^2 := by
  by_contra! hh
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (by linarith : x^2-4≤0) (sq_nonneg (x^4-3*x^2+1))
  have he : (x^5-5*x^3+5*x)^2-4=(x^2-4)*(x^4-3*x^2+1)^2 := by ring
  linarith only [h,h₁,he]

lemma single_real {x y : ℝ} (hx : 4<(x^5-5*x^3+5*x)^2)
    (he : x^5-5*x^3+5*x=y^5-5*y^3+5*y) : x=y := by
  have hx' := ray hx
  rw [he] at hx
  have hy := ray hx
  let s := x^2+y^2
  have hs : 8<s := by unfold s;linarith
  let P := (s-8)*(s-2)+4+(x^2-y^2)^2+2*(s-5)*(x+y)^2
  have hp : 0<P := by
    have ht : 0<s-8 := by linarith
    have hu : 0<s-2 := by linarith
    have hv : 0<s-5 := by linarith
    unfold P
    positivity
  have h : (x-y)*P=0 := by unfold P s;linear_combination 4*he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')

end TreBase


namespace TreBase
open Polynomial NumberField NumberField.InfinitePlace

abbrev S := AdjoinRoot tPoly
abbrev L := AdjoinRoot kPoly
def j : R →+* S := AdjoinRoot.of tPoly
def w : S := AdjoinRoot.root tPoly
def τ : L := AdjoinRoot.root kPoly

lemma w_five : w^5-5*w^3+5*w=j κ := by
  have h := AdjoinRoot.mk_self (f:=tPoly)
  change AdjoinRoot.mk tPoly (X^5-5*X^3+5*X-C κ)=0 at h
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at h
  exact sub_eq_zero.mp h

lemma tau_five : τ^5-5*τ^3+5*τ=AdjoinRoot.of kPoly (ι κ) := by
  have h := AdjoinRoot.mk_self (f:=kPoly)
  change AdjoinRoot.mk kPoly (X^5-5*X^3+5*X-C (ι κ))=0 at h
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at h
  exact sub_eq_zero.mp h

instance Lfield : NumberField L := by
  letI : Module.Finite K L := k_monic.finite_adjoinRoot
  exact NumberField.of_module_finite K L

lemma degree_L : Module.finrank ℚ L=15 := by
  have hf : Module.finrank K L=5 := by
    rw [(AdjoinRoot.powerBasis k_irr.out.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
    exact k_degree
  rw [← Module.finrank_mul_finrank ℚ K L,degree,hf]

lemma extension_unique (φ ψ : L →+* ℝ)
    (h : φ.comp (AdjoinRoot.of kPoly)=ψ.comp (AdjoinRoot.of kPoly)) : φ=ψ := by
  apply AdjoinRoot.ringHom_ext h
  have ht (f : L →+* ℝ) :
      (f τ)^5-5*(f τ)^3+5*f τ=f (AdjoinRoot.of kPoly (ι κ)) := by
    simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat] using congrArg f tau_five
  have hs := congrArg ((φ.comp (AdjoinRoot.of kPoly)).comp ι) kap_cubic
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_zero, RingHom.comp_apply] at hs
  apply single_real (x:=φ τ) (y:=ψ τ)
  · rw [ht];exact outside hs
  rw [ht,ht]
  exact DFunLike.congr_fun h _

lemma real_bound : nrRealPlaces L≤3 := by
  classical
  let F := fun a : {a : InfinitePlace L // IsReal a} =>
    Complex.ofRealHom.comp ((embedding_of_isReal a.property).comp (AdjoinRoot.of kPoly))
  have hi : Function.Injective F := by
    intro a b h
    have he : embedding_of_isReal a.property=embedding_of_isReal b.property := by
      apply extension_unique
      exact RingHom.ext fun x => Complex.ofReal_injective (DFunLike.congr_fun h x)
    apply Subtype.ext
    apply embedding_injective L
    apply RingHom.ext
    intro x
    rw [← embedding_of_isReal_apply a.property,← embedding_of_isReal_apply b.property,he]
  have hc := Fintype.card_le_of_injective F hi
  rw [Embeddings.card K ℂ,degree] at hc
  exact hc

lemma rank_L : Module.finrank ℤ (Additive (𝓞 L)ˣ)≤8 := by
  rw [NumberField.Units.finrank_eq,NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h := card_add_two_mul_card_eq_rank L
  rw [degree_L] at h
  have := real_bound
  omega

def ι₂ : R →+* 𝓞 L := (RingOfIntegers.mapRingHom (AdjoinRoot.of kPoly)).comp embed
lemma i₂_apply (x : R) : (ι₂ x:L)=AdjoinRoot.of kPoly (ι x) := rfl
lemma tau_cubic :
    (τ^5-5*τ^3+5*τ)^3-6*(τ^5-5*τ^3+5*τ)^2-(τ^5-5*τ^3+5*τ)+31=0 := by
  rw [tau_five]
  have h := congrArg ((AdjoinRoot.of kPoly).comp ι) kap_cubic
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_zero,RingHom.comp_apply] at h
  exact h

def τ₀ : 𝓞 L := ⟨τ,by
  change IsIntegral ℤ τ
  let D : ℤ[X] := X^5-5*X^3+5*X
  refine ⟨D^3-6*D^2-D+31,by unfold D;monicity <;> norm_num,?_⟩
  simpa only [D,eval₂_pow,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_X] using tau_cubic⟩

lemma tau₀_five : τ₀^5-5*τ₀^3+5*τ₀=ι₂ κ := by
  apply RingOfIntegers.ext
  rw [i₂_apply]
  simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_add,map_sub,map_mul,map_ofNat]
  exact tau_five

def place : S →+* 𝓞 L :=
  AdjoinRoot.lift ι₂ τ₀ (by
    simp only [tPoly,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_mul,eval₂_ofNat,eval₂_C,
      tau₀_five,sub_self])

lemma place_j (x : R) : place (j x)=ι₂ x := AdjoinRoot.lift_of _
lemma place_w : place w=τ₀ := AdjoinRoot.lift_root _

lemma place_mk (g : R[X]) :
    (place (AdjoinRoot.mk tPoly g):L)=AdjoinRoot.mk kPoly (g.map ι) := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [map_add,map_add,Polynomial.map_add,map_add]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_add] at *
    rw [hg,hh]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      map_mul (AdjoinRoot.mk kPoly),map_pow (AdjoinRoot.mk kPoly),AdjoinRoot.mk_X,AdjoinRoot.mk_C]
    change (place (j c*w^n):L)=AdjoinRoot.of kPoly (ι c)*τ^n
    rw [map_mul,map_pow,place_j,place_w]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
    rfl

lemma place_inj : Function.Injective place := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  let v := g %ₘ tPoly
  have h₁ : AdjoinRoot.mk tPoly v=AdjoinRoot.mk tPoly g := AdjoinRoot.mk_leftInverse t_monic (AdjoinRoot.mk tPoly g)
  rw [← h₁] at hx ⊢
  have hv : AdjoinRoot.mk kPoly (v.map ι)=0 := by rw [← place_mk,hx];rfl
  by_cases hz : v=0
  · rw [hz,map_zero]
  have hn := (Polynomial.map_ne_zero_iff (f:=ι) i_inj).mpr hz
  have hd : (v.map ι).degree<kPoly.degree := by
    rw [degree_map_eq_of_injective (f:=ι) i_inj]
    have he : kPoly=tPoly.map ι := by simp [kPoly,tPoly]
    rw [he,degree_map_eq_of_injective (f:=ι) i_inj]
    exact degree_modByMonic_lt g t_monic
  exact (AdjoinRoot.mk_ne_zero_of_degree_lt k_monic hn hd hv).elim

lemma real_place : ∃ ψ : S →+* ℝ, Function.Injective ψ := by
  classical
  have ht := nrRealPlaces_pos_of_odd_finrank (K:=L) (by rw [degree_L];decide)
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp ht
  let φ := embedding_of_isReal v.property
  let i := algebraMap (𝓞 L) L
  exact ⟨φ.comp (i.comp place),φ.injective.comp (RingOfIntegers.coe_injective.comp place_inj)⟩

instance s_dom : IsDomain S := by
  obtain ⟨ψ,hψ⟩ := real_place
  exact Function.Injective.isDomain ψ hψ

instance s_char : CharZero S := by
  obtain ⟨ψ,hψ⟩ := real_place
  exact ⟨fun x y h => by
    have hh := congrArg ψ h
    rw [map_natCast,map_natCast] at hh
    exact_mod_cast hh⟩

lemma j_inj : Function.Injective j := by
  intro x y he
  have h := congrArg place he
  rw [place_j,place_j] at h
  apply i_inj
  apply (AdjoinRoot.of kPoly).injective
  rw [← i₂_apply,← i₂_apply,h]

end TreBase


namespace Tredecim
open Polynomial

abbrev A := TreBase.R

def pair (u v : A) : R := j₀ u + e₁*j₀ v

lemma pair_add (a b d e : A) : pair (a+d) (b+e)=pair a b+pair d e := by
  simp only [pair,map_add];ring

lemma pair_scale (n : ℤ) (a b : A) : pair (n*a) (n*b)=n*pair a b := by
  simp only [pair,map_mul,map_intCast];ring

lemma pair_mul (u v b d : A) :
    pair (u*b-TreBase.c*v*d) (u*d+v*b+TreBase.l*v*d)=pair u v*pair b d := by
  simp only [pair,map_sub,map_add,map_mul,j_zero,j_c,a]
  ring

lemma pair_unique {u v b d : A} (h : pair u v=pair b d) : u=b ∧ v=d := by
  have hf := congrArg σ h
  simp only [pair,map_add,map_mul,scalar_fixed,reflect₁] at hf
  unfold pair at h
  have ht : (e₁-e₄)*(j₀ v-j₀ d)=0 := by linear_combination h-hf
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr not_fixed))
  rw [hv] at h
  exact ⟨j_injective (add_right_cancel h),j_injective hv⟩

def HasPair (x : R) : Prop := ∃ u v, x=pair u v

lemma HasPair.add {x y : R} (hx : HasPair x) (hy : HasPair y) : HasPair (x+y) := by
  obtain ⟨u,v,rfl⟩ := hx
  obtain ⟨b,d,rfl⟩ := hy
  exact ⟨_,_,(pair_add u v b d).symm⟩

lemma HasPair.mul {x y : R} (hx : HasPair x) (hy : HasPair y) : HasPair (x*y) := by
  obtain ⟨u,v,rfl⟩ := hx
  obtain ⟨b,d,rfl⟩ := hy
  exact ⟨_,_,(pair_mul u v b d).symm⟩

lemma pair_const (x : ℤ) : HasPair (x:R) := ⟨x,0,by simp [pair]⟩

lemma all_pairs (x : R) : HasPair x := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := coefficients x
  have hr : HasPair r := ⟨-2,1,by simp [pair,e₁,lam,map_ofNat] <;> ring⟩
  have hp (n : ℕ) : HasPair (r^n) := by
    induction n with
    | zero => simpa using pair_const 1
    | succ n ih => rw [pow_succ];exact ih.mul hr
  have h₁ := (pair_const a).add ((pair_const b).mul hr)
  have h₂ := h₁.add ((pair_const c).mul (hp 2))
  have h₃ := h₂.add ((pair_const d).mul (hp 3))
  have h₄ := h₃.add ((pair_const e).mul (hp 4))
  exact h₄.add ((pair_const f).mul (hp 5))

lemma reciprocalPair :
    pair (TreBase.l*(TreBase.l^2+2*TreBase.l-1)) (-(TreBase.l^2+2*TreBase.l-1))=invL := by
  have h := congrArg j₀ TreBase.c_unit
  rw [map_mul,j_c,map_one] at h
  apply mul_right_cancel₀ (show e₁≠0 from U₁.ne_zero)
  rw [mul_invL,pair,map_mul,map_neg,j_zero]
  unfold a
  linear_combination h

end Tredecim


namespace TreBase
open Polynomial

def form {T : Type} [CommRing T] (a c x y : T) : T :=
  x^5+5*a*x^4*y+10*(a^2-c)*x^3*y^2+10*(a^3-2*a*c)*x^2*y^3+
  5*(a^4-3*a^2*c+c^2)*x*y^4+(a^5-4*a^3*c+3*a*c^2)*y^5

lemma form_map {T P : Type} [CommRing T] [CommRing P] (φ : T →+* P) (a c x y : T) :
    φ (form a c x y)=form (φ a) (φ c) (φ x) (φ y) := by
  simp only [form,map_add,map_sub,map_mul,map_pow,map_ofNat]

lemma form_eq {T : Type} [CommRing T] (l m x y : T) :
    (l-m)*form (l+m) (l*m) x y=l*(x+l*y)^5-m*(x+m*y)^5 := by
  unfold form;ring

lemma form_divides {T : Type} [CommRing T] (a c x y q : T)
    (hq : form a c (-q) 1=0) : x+q*y ∣ form a c x y := by
  let P := form (C a) (C c) X (C y)
  have he (z : T) : P.eval z=form a c z y := by
    change evalRingHom z (form _ _ _ _)=_
    rw [form_map]
    simp
  have hz : form a c (-(q*y)) y=0 := by
    have h : form a c (-(q*y)) y=y^5*form a c (-q) 1 := by unfold form;ring
    rw [h,hq,mul_zero]
  have h := Polynomial.sub_dvd_eval_sub x (-(q*y)) P
  rwa [he,he,hz,sub_zero,sub_neg_eq_add] at h

def divi := w^2-w-1
def dir : S := -j (4-l-l^2)*w*divi*(w+2)
def theta := j l-j c*dir

lemma denom : j c*(divi^2*(w+2))=(j l)^2 := by
  have hh : divi^2*(w+2)=j κ+2 := by unfold divi;linear_combination w_five
  have h := congrArg j kap
  simp only [map_mul,map_sub,map_pow,map_ofNat] at h
  rw [hh]
  linear_combination h

lemma divi_ne : divi≠0 := by
  have hu := congrArg j l_unit
  rw [map_mul,map_one] at hu
  intro e
  have h := denom
  rw [e,zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero] at h
  have h₀ := eq_zero_of_pow_eq_zero h.symm
  rw [h₀,zero_mul] at hu
  exact zero_ne_one hu

lemma theta_eq : divi*theta=j l*(divi+w) := by
  have h := congrArg j l_unit
  rw [map_mul,map_one] at h
  unfold theta dir
  linear_combination w*j (4-l-l^2)*denom+w*j l*h

set_option maxHeartbeats 1200000 in
lemma vanishes (A C q d x : S) (h : d*q=A*(d+x)) (k : C*(d^2*(x+2))=A^2)
    (hd : d=x^2-x-1) :
    d^5*form A C (-q) 1=0 := by
  let V := d^3+5*d^2*x+10*d*x^2+10*x^3
  have hc : d^5*form A C (-q) 1 =
      A*(-(A^2)^2*x^5+A^2*C*d^2*V-C^2*d^4*(2*d+5*x)) := by
    calc
      _ = (-(d*q))^5 + 5*A*(-(d*q))^4*d + 10*(A^2-C)*(-(d*q))^3*d^2
        + 10*(A^3-2*A*C)*(-(d*q))^2*d^3 + 5*(A^4-3*A^2*C+C^2)*(-(d*q))*d^4
        + (A^5-4*A^3*C+3*A*C^2)*d^5 := by unfold form;ring
      _ = _ := by rw [h];unfold V;ring
  rw [hc,← k]
  have hv : -(x+2)^2*x^5+(x+2)*V-(2*d+5*x)=0 := by unfold V;rw [hd];ring
  linear_combination A*C^2*d^4*hv

lemma theta_zero : form (j l) (j c) (-theta) 1=0 := by
  apply (mul_eq_zero.mp (vanishes _ _ _ _ _ theta_eq denom rfl)).resolve_left
  exact pow_ne_zero _ divi_ne

lemma direction : j (l*(l^2+2*l-1))+theta*j (-(l^2+2*l-1))=dir := by
  have hh := congrArg j c_unit
  rw [map_mul,map_one] at hh
  rw [map_mul,map_neg]
  unfold theta
  linear_combination dir*hh

end TreBase


namespace Tredecim

lemma pair_form {u v : A} {z : ℤ}
    (h : (z:R)+e₁=e₁*(pair u v)^5) : TreBase.form TreBase.l TreBase.c u v=1 := by
  have h' := congrArg σ h
  unfold pair at h h'
  simp only [map_add,map_intCast,map_pow,map_mul,reflect₁,scalar_fixed] at h'
  apply j_injective
  rw [TreBase.form_map,j_zero,j_c,map_one]
  apply mul_left_cancel₀ (sub_ne_zero.mpr not_fixed)
  unfold a
  rw [TreBase.form_eq]
  linear_combination h'-h

lemma pair_unit {u v : A} {z : ℤ}
    (h : (z:R)+e₁=e₁*(pair u v)^5) :
    IsUnit (TreBase.j u+TreBase.theta*TreBase.j v) := by
  have he := congrArg TreBase.j (pair_form h)
  rw [TreBase.form_map,map_one] at he
  have hd := TreBase.form_divides _ _ (TreBase.j u) (TreBase.j v) _ TreBase.theta_zero
  rw [he] at hd
  exact isUnit_of_dvd_one hd

lemma convert_dir {u v : A} {m : ℤ} (hd : (5:R) ∣ pair u v-m*invL) :
    (5:TreBase.S) ∣ TreBase.j u+TreBase.theta*TreBase.j v-m*TreBase.dir := by
  let e := TreBase.l^2+2*TreBase.l-1
  obtain ⟨t,ht⟩ := hd
  obtain ⟨r,s,he⟩ := all_pairs t
  have hp : pair u v = pair (m*(TreBase.l*e)+(5:ℤ)*r) (m*(-e)+(5:ℤ)*s) := by
    rw [pair_add,pair_scale,pair_scale]
    unfold e
    rw [reciprocalPair,← he,Int.cast_ofNat]
    linear_combination ht
  obtain ⟨hu,hv⟩ := pair_unique hp
  refine ⟨TreBase.j r+TreBase.theta*TreBase.j s,?_⟩
  rw [hu,hv,← TreBase.direction]
  simp only [e,map_add,map_mul,map_intCast,Int.cast_ofNat,map_ofNat]
  ring

lemma integer_multiple {a b : ℤ} (h : (a:R) ∣ b) : a ∣ b := by
  obtain ⟨x,hx⟩ := h
  rw [show (b:R) = b • basis 0 by simp [basis_pow,zsmul_eq_mul],← zsmul_eq_mul] at hx
  have h₀ := congrArg (fun z => basis.repr z (0:Fin 6)) hx
  simp only [map_smul,Finsupp.smul_apply,Module.Basis.repr_self_apply,if_true,
    smul_eq_mul,mul_one] at h₀
  exact ⟨_,h₀⟩

lemma scalar_param {x : R} {z : ℤ} (h : (z:R)+e₁=e₁*x^5) {n : ℕ} {t : R}
    (ha : x=1+5*5^n*t) : ∃ m : ℤ, (5:R) ∣ t-(m:R)*invL := by
  let b := 2*5^n*t^2+10*(5^n)^2*t^3+25*(5^n)^3*t^4+25*(5^n)^4*t^5
  have he : (z:R)=5^(n+2)*(e₁*(t+5*b)) := by
    rw [ha] at h
    unfold b
    rw [pow_add]
    linear_combination h
  have hd : (5:ℤ)^(n+2) ∣ z := integer_multiple (by
    rw [Int.cast_pow,Int.cast_ofNat];exact ⟨_,he⟩)
  obtain ⟨c,hc⟩ := hd
  rw [hc,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  have hu := mul_left_cancel₀ (by exact pow_ne_zero _ (by norm_num) : (5:R)^(n+2)≠0) he
  exact ⟨c,-b,by linear_combination -invL*hu-(t+5*b)*mul_invL⟩

end Tredecim


namespace TreBase
open NumberField Finset
open Tredecim

lemma s_dependent (z : Fin 9 → Sˣ) :
    ∃ a : Fin 9 → ℤ, (∏ i, z i^a i)=1 ∧ ∃ i, a i≠0 := by
  let E : Sˣ →* (𝓞 L)ˣ := Units.map place.toMonoidHom
  let U : Fin 9 → Additive (𝓞 L)ˣ := fun i => Additive.ofMul (E (z i))
  have hd : ¬LinearIndependent ℤ U := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    have := rank_L
    omega
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨a,?_,i,hi⟩
  have hh := congrArg Additive.toMul ha
  have he : E (∏ i, z i^a i)=E 1 := by
    rw [map_prod,map_one]
    simp only [map_zpow]
    simpa only [U,toMul_sum,toMul_zsmul,toMul_ofMul,toMul_zero] using hh
  exact Units.ext (place_inj (congrArg Units.val he))

lemma s_fifth_eq {u : Sˣ} (h : u^5=1) : u=1 := by
  obtain ⟨φ,hφ⟩ := real_place
  apply Units.ext
  apply hφ
  apply (show Odd (5:ℕ) by decide).strictMono_pow.injective
  change (φ (u:S))^5=(φ ((1:Sˣ):S))^5
  rw [← map_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,map_one,one_pow]

lemma s_relation (z : Fin 9 → Sˣ) :
    ∃ a : Fin 9 → ℤ, (∏ i, z i^a i)=1 ∧ ∃ i, ¬5 ∣ a i := by
  by_contra! hh
  have hd (n : ℕ) (a : Fin 9 → ℤ) (ha : (∏ i, z i^a i)=1) :
      ∀ i, (5:ℤ)^n ∣ a i := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      choose b hb using hh a ha
      have h₅ : (∏ i, z i^b i)^5=1 := by
        rw [← Finset.prod_pow]
        refine Eq.trans ?_ ha
        apply prod_congr rfl
        intro i _
        rw [hb,← zpow_natCast (z i^b i) 5,← zpow_mul,Nat.cast_ofNat,mul_comm]
      have hi := ih b (s_fifth_eq h₅)
      intro i
      rw [pow_succ',hb]
      exact mul_dvd_mul_left _ (hi i)
  obtain ⟨a,ha,i,hi⟩ := s_dependent z
  have hk : ∀ n : ℕ, n<5^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have hb := Int.natAbs_dvd_natAbs.mpr (hd (a i).natAbs a ha i)
  rw [Int.natAbs_pow] at hb
  exact (hk _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hb)

lemma s_prod (z : Fin 9 → Sˣ) (x : Fin 9 → S) (c : Fin 9 → ℤ) (m : S)
    (hz : ∀ i, LinearTerm m (z i) (x i)) (s : Finset (Fin 9)) :
    LinearTerm m (∏ i ∈ s, z i^c i) (∑ i ∈ s, c i*x i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact ⟨0,by simp⟩
  | @insert a u h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h]
    exact ((hz a).scale _).product ih

lemma s_linear (A : Fin 8 → Sˣ) (F : Fin 8 → S)
    (h : ∀ i, LinearTerm 1 (A i) (F i))
    {n : ℕ} {u : Sˣ} {x : S} (hu : LinearTerm ((5:S)^n) u x) :
    ∃ c : ℤ, ∃ a : Fin 8 → ℤ, (¬5 ∣ c ∨ ∃ i, ¬5 ∣ a i) ∧
      (5:S) ∣ c*x+∑ i, (a i:S)*F i := by
  let z : Fin 9 → Sˣ := Fin.cons u (fun i => A i^(5^n:ℕ))
  let X : Fin 9 → S := Fin.cons x F
  have hz (i : Fin 9) : LinearTerm ((5:S)^n) (z i) (X i) := by
    cases i using Fin.cases with
    | zero => exact hu
    | succ i => exact (h i).lift n
  obtain ⟨a,ha,i,hi⟩ := s_relation z
  refine ⟨a 0,fun i => a i.succ,?_,?_⟩
  · cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr ⟨i,hi⟩
  obtain ⟨r,hr⟩ := s_prod z X a ((5:S)^n) hz univ
  rw [ha,Units.val_one,Fin.sum_univ_succ] at hr
  simp only [X,Fin.cons_zero,Fin.cons_succ] at hr
  refine ⟨-r,mul_left_cancel₀ (by exact mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num)) : (5:S)*5^n≠0) ?_⟩
  linear_combination -hr

end TreBase


namespace TreBase
open Tredecim

def IndependentAtFive (F : Fin 8 → S) : Prop :=
  ∀ d : ℤ, ∀ a : Fin 8 → ℤ, (5:S) ∣ d*dir+∑ i,(a i:S)*F i →
    5 ∣ d ∧ ∀ i, 5 ∣ a i

variable (U : Fin 8 → Sˣ) (F : Fin 8 → S)
variable (hU : ∀ i, LinearTerm 1 (U i) (F i)) (hF : IndependentAtFive F)
include hU hF

lemma force_scalar {n : ℕ} {u : Sˣ} {y : S} {c : ℤ}
    (hy : LinearTerm ((5:S)^n) u y) (hc : (5:S) ∣ y-c*dir) : 5 ∣ c := by
  obtain ⟨d,a,hn,hd⟩ := s_linear U F hU hy
  have he := dvd_sub hd (dvd_mul_of_dvd_right hc (d:S))
  have hi : (5:S) ∣ ((d*c:ℤ):S)*dir+∑ i,(a i:S)*F i := by
    rw [Int.cast_mul]
    convert he using 1
    ring
  obtain ⟨hdc,ha⟩ := hF _ _ hi
  have hnd : ¬5 ∣ d := hn.resolve_right (fun ⟨i,h⟩ => h (ha i))
  exact ((show Prime (5:ℤ) by norm_num).dvd_mul.mp hdc).resolve_left hnd

lemma descend {z : ℤ} {x : Tredecim.R} (he : (z:Tredecim.R)+e₁=e₁*x^5)
    (hz : (25:Tredecim.R) ∣ z) (n : ℕ) : 5*5^n ∣ x-1 := by
  induction n with
  | zero => simpa using initial_div he hz
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨u,v,rfl⟩ := all_pairs a
    have hx : x=1+5*5^n*pair u v := by linear_combination ha
    let m : ℤ := 5*5^n
    have hpair : x=pair (1+m*u) (0+m*v) := by
      rw [pair_add,pair_scale]
      have h₁ : pair 1 0=1 := by simp [pair]
      simp only [h₁,m,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      exact hx
    have hc : (z:Tredecim.R)+e₁=e₁*(pair (1+m*u) (0+m*v))^5 := by rwa [← hpair]
    obtain ⟨W,hW⟩ := pair_unit hc
    have hw : LinearTerm ((5:S)^n) W (j u+theta*j v) := by
      refine ⟨0,?_⟩
      rw [hW]
      simp only [map_add,map_one,map_zero,map_mul,map_intCast,m,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,map_pow,map_ofNat]
      ring
    obtain ⟨c,hc⟩ := scalar_param he hx
    obtain ⟨d,hd⟩ := force_scalar U F hU hF hw (convert_dir hc)
    obtain ⟨b,hb⟩ := hc
    rw [hd,Int.cast_mul,Int.cast_ofNat] at hb
    rw [ha,pow_succ]
    exact ⟨b+(d:Tredecim.R)*invL,by linear_combination (5:Tredecim.R)*5^n*hb⟩

theorem thirteen {z : ℤ} {t : ℕ} (ht : ¬13 ∣ t) (hz : (25:ℤ) ∣ z)
    (h : (t:ℤ)^5=z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1) : z=0 := by
  have hm : (25:Tredecim.R) ∣ (z:Tredecim.R) := by
    simpa using map_dvd (Int.castRingHom Tredecim.R) hz
  obtain ⟨x,hx⟩ := untwist ht hm h
  have hd (n : ℕ) : (5:ℤ)^(n+1) ∣ z := by
    have hh : x-1 ∣ (z:Tredecim.R) := ⟨e₁*(x^4+x^3+x^2+x+1),by linear_combination hx⟩
    have hv := dvd_trans (descend U F hU hF hx hm n) hh
    exact integer_multiple (by rw [Int.cast_pow,Int.cast_ofNat,pow_succ'];exact hv)
  by_contra hn
  have high : ∀ n : ℕ, n<5^(n+1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have hb := Int.natAbs_dvd_natAbs.mpr (hd z.natAbs)
  rw [Int.natAbs_pow] at hb
  exact (high _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hb)

end TreBase


namespace TreBase
open Polynomial
abbrev Row3 := Fin 3 → ℤ
abbrev Block := Fin 5 → Row3

def cubicValue (x : Row3) : R := (x 0:R)+x 1*l+x 2*l^2

def mul3 (x y : Row3) : Row3 :=
  let e := x 1*y 2+x 2*y 1
  let f := x 2*y 2
  ![x 0*y 0-e+f,x 0*y 1+x 1*y 0+4*e-5*f,x 0*y 2+x 1*y 1+x 2*y 0-e+5*f]

lemma eval_add3 (x y : Row3) : cubicValue (x+y)=cubicValue x+cubicValue y := by
  simp only [cubicValue,Pi.add_apply,Int.cast_add]
  ring
lemma eval_mul3 (x y : Row3) : cubicValue (mul3 x y)=cubicValue x*cubicValue y := by
  simp only [cubicValue,mul3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  linear_combination -((x 1:R)*y 2+(x 2:R)*y 1+(x 2:R)*y 2*(l-1))*l_eq

def B (x : Block) : S := j (cubicValue (x 0))+j (cubicValue (x 1))*w+j (cubicValue (x 2))*w^2+
  j (cubicValue (x 3))*w^3+j (cubicValue (x 4))*w^4

def single (x : Row3) : Block := ![x,0,0,0,0]
def first : Block := single ![1,0,0]

lemma eval_single (x : Row3) : B (single x)=j (cubicValue x) := by
  have he : cubicValue 0=0 := by simp [cubicValue]
  simp [B,single,he,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]

lemma eval_first : B first=1 := by rw [first,eval_single];norm_num [cubicValue,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

def addB : Block →+ S where
  toFun := B
  map_zero' := by simp [B,cubicValue]
  map_add' x y := by simp only [B,Pi.add_apply,eval_add3,map_add];ring


def kap3 : Row3 := ![-3,3,2]
def plusFive (x : Row3) : Row3 := fun i => 5*x i

lemma eval_kap : cubicValue kap3=κ := by
  norm_num [κ,kap3,cubicValue,Matrix.cons_val_two]
  ring

lemma eval_five (x : Row3) : cubicValue (plusFive x)=5*cubicValue x := by
  simp only [cubicValue,plusFive,Int.cast_mul,Int.cast_ofNat];ring

lemma eval_sub3 (x y : Row3) : cubicValue (x-y)=cubicValue x-cubicValue y := by
  simp only [cubicValue,Pi.sub_apply,Int.cast_sub]
  ring

def rot (x : Block) : Block :=
  ![mul3 kap3 (x 4),x 0-plusFive (x 4),x 1,x 2+plusFive (x 4),x 3]

lemma eval_rot (x : Block) : B (rot x)=w*B x := by
  simp only [rot,B,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,
    eval_add3,eval_sub3,eval_mul3,eval_five,eval_kap,map_add,map_sub,map_mul,map_ofNat]
  linear_combination -j (cubicValue (x 4))*w_five

def scale (x : Row3) (y : Block) : Block := fun i => mul3 x (y i)

lemma eval_scale (x : Row3) (y : Block) : B (scale x y)=j (cubicValue x)*B y := by
  simp only [scale,B,eval_mul3,map_mul]
  ring

lemma eval_plus (x y : Block) : B (x+y)=B x+B y := map_add addB x y

def times (x y : Block) : Block :=
  scale (x 0) y+rot (scale (x 1) y+rot (scale (x 2) y+rot (scale (x 3) y+rot (scale (x 4) y))))

lemma eval_times (x y : Block) : B (times x y)=B x*B y := by
  simp only [times,eval_plus,eval_rot,eval_scale]
  unfold B
  ring

end TreBase


namespace TreBase
open Tredecim
open Polynomial

lemma mk_int (a : ℤ) : AdjoinRoot.mk f (C a)=(a:R) := by
  rw [AdjoinRoot.mk_C]
  simpa using map_intCast (AdjoinRoot.of f) a

lemma coeff_div (a b c k : ℤ) (h : (k:R) ∣ (a:R)+b*l+c*l^2) :
    k ∣ a ∧ k ∣ b ∧ k ∣ c := by
  let g : ℤ[X] := C a+C b*X+C c*X^2
  have hg : AdjoinRoot.mk f g=(a:R)+b*l+c*l^2 := by
    simp only [g,map_add,map_mul,map_pow,mk_int,AdjoinRoot.mk_X,l]
  have hd : g.degree<f.degree := by
    rw [degree_eq_natDegree fm.ne_zero,fd]
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt]
    exact lt_of_le_of_lt (show g.natDegree≤2 by unfold g;compute_degree) (by decide)
  rw [← hg] at h
  obtain ⟨r,hr⟩ := h
  have he := congrArg (AdjoinRoot.modByMonicHom fm) hr
  rw [AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff fm).mpr hd,
    show (k:R)*r=k • r by rw [zsmul_eq_mul],map_smul] at he
  have ht (i : ℕ) : k ∣ g.coeff i := by
    rw [he,coeff_smul,smul_eq_mul]
    exact dvd_mul_right _ _
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := ht 2
  simp only [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

lemma top_coeff (A B C D E : R)
    (h : (5:S) ∣ j A+j B*w+j C*w^2+j D*w^3+j E*w^4) :
    (5:R) ∣ A ∧ (5:R) ∣ B ∧ (5:R) ∣ C ∧ (5:R) ∣ D ∧ (5:R) ∣ E := by
  let g : R[X] := Polynomial.C A+Polynomial.C B*X+Polynomial.C C*X^2+
    Polynomial.C D*X^3+Polynomial.C E*X^4
  have hg : AdjoinRoot.mk tPoly g=j A+j B*w+j C*w^2+j D*w^3+j E*w^4 := by
    simp only [g,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,w,j]
  have hd : g.degree<tPoly.degree := by
    have ht : tPoly.natDegree=5 := t_degree
    rw [degree_eq_natDegree t_monic.ne_zero,ht]
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt]
    exact lt_of_le_of_lt (show g.natDegree≤4 by unfold g;compute_degree) (by decide)
  rw [← hg] at h
  obtain ⟨r,hr⟩ := h
  have he := congrArg (AdjoinRoot.modByMonicHom t_monic) hr
  have hs : (5:S)*r=(5:R) • r := by rw [Algebra.smul_def,map_ofNat]
  rw [AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff t_monic).mpr hd,hs,map_smul] at he
  have ht (i : ℕ) : (5:R) ∣ g.coeff i := by
    rw [he,coeff_smul,smul_eq_mul]
    exact dvd_mul_right _ _
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := ht 2
  have h₃ := ht 3
  have h₄ := ht 4
  norm_num [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀,h₁,h₂,h₃,h₄⟩

lemma vector_div {x : Block} (h : (5:S) ∣ B x) (i : Fin 5) (k : Fin 3) :
    5 ∣ x i k := by
  have h₀ : (5:R) ∣ cubicValue (x i) := by
    have hh := top_coeff (cubicValue (x 0)) (cubicValue (x 1)) (cubicValue (x 2))
      (cubicValue (x 3)) (cubicValue (x 4)) h
    fin_cases i
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2.1
    exact hh.2.2.2.2
  have he := coeff_div (x i 0) (x i 1) (x i 2) 5 (by rw [Int.cast_ofNat];exact h₀)
  fin_cases k
  · exact he.1
  · exact he.2.1
  exact he.2.2

lemma vector_lift {x y : Block} (h : ∀ i k, (25:ℤ) ∣ x i k-first i k-5*y i k)
    {u : Sˣ} (hz : (u:S)=B x) : LinearTerm 1 u (B y) := by
  choose z h₀ using h
  have he : x=first+(5:ℤ) • y+(25:ℤ) • z := by
    funext i k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have := h₀ i k
    omega
  refine ⟨B z,?_⟩
  have hm := congrArg addB he
  rw [map_add,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_ofNat,Int.cast_ofNat] at hm
  change B x=B first+5*B y+25*B z at hm
  rw [hz,hm,eval_first]
  ring


def fourth (x : Block) := times (times x x) (times x x)
def twentieth (x : Block) :=
  let y := fourth x
  times (fourth y) y

lemma eval_fourth (x : Block) : B (fourth x)=(B x)^4 := by
  simp only [fourth,eval_times];ring
lemma eval_twentieth (x : Block) : B (twentieth x)=(B x)^20 := by
  simp only [twentieth,eval_fourth,eval_times];ring

lemma verify {a b d : Block} (op : Block → Block) (n : ℕ) (he : ∀ x, B (op x)=(B x)^n)
    (hm : times a b=first) (hd : ∀ i k, (25:ℤ) ∣ op a i k-first i k-5*d i k) :
    ∃ u : Sˣ, LinearTerm 1 u (B d) := by
  have ha : B a*B b=1 := by rw [← eval_times,hm,eval_first]
  let u : Sˣ := ⟨_,_,ha,by rw [mul_comm,ha]⟩
  refine ⟨u^n,vector_lift hd ?_⟩
  rw [Units.val_pow_eq_pow_val,he]

def dirBlock : Block := ![0, ![8,-2,-2], ![12,-3,-3], ![-4,1,1], ![-4,1,1]]

lemma eval_dirBlock : B dirBlock=dir := by
  norm_num [B,cubicValue,dir,divi,dirBlock,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,map_pow,map_ofNat]
  ring

end TreBase


namespace TreBase
open Tredecim
open Matrix

abbrev Minor := Matrix (Fin 9) (Fin 9) (ZMod 5)
abbrev Slots := Fin 9 → Fin 5 × Fin 3

def vectors (F : Fin 8 → Block) : Fin 9 → Block :=
  Fin.cons dirBlock F

def minor (F : Fin 8 → Block) (I : Slots) : Minor :=
  Matrix.of fun i k => ((vectors F k (I i).1 (I i).2 : ℤ):ZMod 5)

lemma coeff_null (F : Fin 8 → Block) (I : Slots)
    (a : Fin 9 → ℤ) (ha : (5:S) ∣ ∑ i, (a i:S)*B (vectors F i)) :
    (minor F I).mulVec (fun i => (a i : ZMod 5))=0 := by
  let v : Block := ∑ i, a i • vectors F i
  have h : (5:S) ∣ B v := by
    change (5:S) ∣ addB v
    unfold v
    simp only [map_sum,map_zsmul]
    simp only [zsmul_eq_mul]
    exact ha
  funext i
  have hh : ((5:ℕ):ℤ) ∣ v (I i).1 (I i).2 := vector_div h _ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul] at hh
  rw [mulVec_apply_eq_sum,Pi.zero_apply]
  simp only [minor,Matrix.of_apply]
  refine Eq.trans ?_ hh
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma independence (F : Fin 8 → Block) (I : Slots) (M : Minor)
    (h : M*minor F I=1) : IndependentAtFive (fun i => B (F i)) := by
  intro c a ha
  let b : Fin 9 → ℤ := Fin.cons c a
  have hd : (5:S) ∣ ∑ i, (b i:S)*B (vectors F i) := by
    rw [Fin.sum_univ_succ]
    simp only [b,Fin.cons_zero,Fin.cons_succ,vectors,eval_dirBlock]
    exact ha
  have hk := congrArg M.mulVec (coeff_null F I b hd)
  rw [mulVec_mulVec,h,one_mulVec,mulVec_zero] at hk
  have hu (i : Fin 9) : 5 ∣ b i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (b i) 5).mp (congrFun hk i)
  exact ⟨hu 0,fun i => hu i.succ⟩

lemma thirteen_via_minor (F : Fin 8 → Block)
    (hF : ∀ i, ∃ u : Sˣ, LinearTerm 1 u (B (F i)))
    (I : Slots) (M : Minor) (h : M*minor F I=1)
    {z : ℤ} {t : ℕ} (ht : ¬13 ∣ t) (hz : (25:ℤ) ∣ z)
    (he : (t:ℤ)^5=z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1) : z=0 := by
  choose U hU using hF
  exact thirteen U _ hU (independence F I M h) ht hz he

end TreBase


namespace TreBase
open Tredecim

def u0a : Block := ![![0,1,0],![0,0,0],![0,0,0],![0,0,0],![0,0,0]]
def u0b : Block := ![![4,-1,-1],![0,0,0],![0,0,0],![0,0,0],![0,0,0]]
def u0d : Block := ![![0,4,1],![0,0,0],![0,0,0],![0,0,0],![0,0,0]]

set_option maxHeartbeats 2800000 in
lemma check0 : ∃ u : Sˣ, LinearTerm 1 u (B u0d) := by
  exact verify (a:=u0a) (b:=u0b) fourth 4 eval_fourth
    (by decide +kernel) (by decide +kernel)

def u1a : Block := ![![-3,1,1],![0,0,0],![0,0,0],![0,0,0],![0,0,0]]
def u1b : Block := ![![-1,2,1],![0,0,0],![0,0,0],![0,0,0],![0,0,0]]
def u1d : Block := ![![1,1,2],![0,0,0],![0,0,0],![0,0,0],![0,0,0]]

set_option maxHeartbeats 2800000 in
lemma check1 : ∃ u : Sˣ, LinearTerm 1 u (B u1d) := by
  exact verify (a:=u1a) (b:=u1b) fourth 4 eval_fourth
    (by decide +kernel) (by decide +kernel)

def u2a : Block := ![![-1,6,3],![2,-3,-2],![2,-6,-3],![-1,0,1],![-1,1,1]]
def u2b : Block := ![![1,-1,1],![-3,2,0],![1,0,-2],![0,2,1],![0,-1,0]]
def u2d : Block := ![![3,4,1],![3,4,1],![0,4,2],![4,0,2],![0,1,1]]

set_option maxHeartbeats 2800000 in
lemma check2 : ∃ u : Sˣ, LinearTerm 1 u (B u2d) := by
  exact verify (a:=u2a) (b:=u2b) twentieth 20 eval_twentieth
    (by decide +kernel) (by decide +kernel)

def u3a : Block := ![![-3,3,1],![-2,-1,1],![6,-2,-2],![0,2,0],![-2,1,1]]
def u3b : Block := ![![3,-1,1],![-1,1,-2],![-8,5,0],![1,-1,0],![2,-1,0]]
def u3d : Block := ![![0,3,4],![3,4,2],![4,2,0],![1,1,0],![0,0,3]]

set_option maxHeartbeats 2800000 in
lemma check3 : ∃ u : Sˣ, LinearTerm 1 u (B u3d) := by
  exact verify (a:=u3a) (b:=u3b) twentieth 20 eval_twentieth
    (by decide +kernel) (by decide +kernel)

def u4a : Block := ![![-4,-2,-1],![-12,1,2],![-7,3,3],![5,-1,-1],![3,-1,-1]]
def u4b : Block := ![![2,-2,1],![5,0,-3],![-3,2,0],![0,-2,2],![0,-1,1]]
def u4d : Block := ![![2,0,2],![0,3,2],![4,2,0],![2,0,0],![2,3,2]]

set_option maxHeartbeats 2800000 in
lemma check4 : ∃ u : Sˣ, LinearTerm 1 u (B u4d) := by
  exact verify (a:=u4a) (b:=u4b) twentieth 20 eval_twentieth
    (by decide +kernel) (by decide +kernel)

def u5a : Block := ![![5,-6,-4],![8,-10,-3],![2,-1,-1],![-3,4,0],![-1,0,1]]
def u5b : Block := ![![3,-6,1],![1,-1,1],![-3,3,0],![-3,0,0],![3,-2,-1]]
def u5d : Block := ![![3,1,3],![1,2,1],![3,0,4],![3,3,2],![0,1,4]]

set_option maxHeartbeats 2800000 in
lemma check5 : ∃ u : Sˣ, LinearTerm 1 u (B u5d) := by
  exact verify (a:=u5a) (b:=u5b) twentieth 20 eval_twentieth
    (by decide +kernel) (by decide +kernel)

def u6a : Block := ![![0,1,0],![0,2,-1],![-2,-2,2],![-2,0,1],![2,0,-1]]
def u6b : Block := ![![8,-11,-3],![17,0,-5],![-1,3,0],![-4,-7,1],![0,-4,0]]
def u6d : Block := ![![3,2,3],![0,3,2],![4,1,1],![2,1,4],![2,1,4]]

set_option maxHeartbeats 2800000 in
lemma check6 : ∃ u : Sˣ, LinearTerm 1 u (B u6d) := by
  exact verify (a:=u6a) (b:=u6b) twentieth 20 eval_twentieth
    (by decide +kernel) (by decide +kernel)

def u7a : Block := ![![-1,0,0],![3,1,0],![9,-5,-3],![0,0,0],![-2,2,1]]
def u7b : Block := ![![9,1,-1],![15,-8,-5],![-14,1,2],![-7,3,2],![5,-1,-1]]
def u7d : Block := ![![4,4,3],![4,4,3],![0,4,1],![3,3,2],![2,2,4]]

set_option maxHeartbeats 2800000 in
lemma check7 : ∃ u : Sˣ, LinearTerm 1 u (B u7d) := by
  exact verify (a:=u7a) (b:=u7b) twentieth 20 eval_twentieth
    (by decide +kernel) (by decide +kernel)

def inputVectors : Fin 8 → Block := ![u0d,u1d,u2d,u3d,u4d,u5d,u6d,u7d]

lemma checked_rows : ∀ i, ∃ u : Sˣ, LinearTerm 1 u (B (inputVectors i)) := by
  intro i
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  exact check7

def pivots : Slots := ![(1,0),(0,1),(0,0),(0,2),(1,1),(2,0),(1,2),(2,1),(2,2)]
def sample : Minor := Matrix.of ![![3,0,0,3,3,0,1,0,4],
    ![0,4,1,4,3,0,1,2,4],
    ![0,0,1,3,0,2,3,3,4],
    ![0,1,2,1,4,2,3,3,3],
    ![3,0,0,4,4,3,2,3,4],
    ![2,0,0,0,4,4,3,4,0],
    ![3,0,0,1,2,2,1,2,3],
    ![2,0,0,4,2,2,0,1,4],
    ![2,0,0,2,0,0,4,1,1]]
def leftInv : Minor := Matrix.of ![![3,0,0,0,1,2,3,4,4],
    ![2,3,4,4,0,4,2,2,3],
    ![2,4,4,4,2,4,2,4,3],
    ![1,0,0,0,2,1,1,4,4],
    ![0,0,0,0,1,0,2,4,4],
    ![3,1,2,1,4,4,1,0,4],
    ![1,2,4,2,0,2,2,3,3],
    ![1,0,0,0,2,0,4,3,4],
    ![2,2,4,2,2,1,0,4,4]]

set_option maxHeartbeats 2800000 in
lemma actual_minor : minor inputVectors pivots=sample := by
  ext i k
  fin_cases i <;> fin_cases k <;> decide +kernel

set_option maxHeartbeats 2800000 in
lemma left_inverse : leftInv*sample=1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> decide +kernel

theorem exclude {z : ℤ} {t : ℕ} (ht : ¬13 ∣ t) (hz : (25:ℤ) ∣ z)
    (he : (t:ℤ)^5=z^6-z^5-5*z^4+4*z^3+6*z^2-3*z-1) : z=0 :=
  thirteen_via_minor inputVectors checked_rows pivots leftInv
    (by rw [actual_minor,left_inverse]) ht hz he

end TreBase

end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1_H4_R1.H1 := by
  intro z t hz ht hd he
  exact hz.ne' (TwoLogs.TreBase.exclude ht hd he)
