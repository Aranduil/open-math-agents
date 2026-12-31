import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H1_R1
import Mathlib

/-!
# Four fixed odd indices in the tenth-power trace

At 3 and 5, the two equations give units in quintic orders of rank two.
Compare the first local coefficients with two explicit independent units
and descend by powers of three and five, respectively.

At 7, extract a fifth power in the real cubic field of conductor seven.
The two possible twists are distinguished modulo 25 and one is excluded
modulo 41. Pass to a degree-fifteen order. Eight units and one tangent
direction give a nine by nine matrix over the field of five elements.
The integer inverses and a left inverse of the matrix are included below.

At 17, factor over the quadratic field and remove its unit twist modulo 25.
The nonconstant coefficient of the resulting fifth power is too large.
-/

-- Credit: @Antimony67
-- Source: https://arxiv.org/abs/1801.04770

noncomputable section
namespace TwoLogs
open Set Real

/-! ## Cubic index, fifth-power quotient

We use the rank-two unit group of the pure quintic field. A first-order
calculation at 3 will force arbitrarily high divisibility of both residual
coordinates. A system of fundamental units is not needed.
-/
namespace PureQuintic

open Polynomial NumberField NumberField.InfinitePlace

def f : ℤ[X] := X^5-2
def p := f.map (Int.castRingHom ℚ)
lemma fm : f.Monic := by unfold f;monicity <;> norm_num
lemma fd : f.natDegree=5 := by unfold f;compute_degree!

lemma irreducible_int : Irreducible f := by
  have hd : f.degree=(5:ℕ) := by rw [degree_eq_natDegree fm.ne_zero,fd]
  have hp : (Ideal.span {(2:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2:ℤ)≠0)).mpr (by norm_num)
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ fm.isPrimitive
  · rw [fm.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hd,Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [f,coeff_sub,coeff_X_pow]
  · rw [hd];norm_num
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  norm_num [f,coeff_sub,coeff_X_pow]

instance p_irred : Fact (Irreducible p) := ⟨
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast fm.isPrimitive).mp irreducible_int⟩

abbrev K := AdjoinRoot p
abbrev R := AdjoinRoot f
def root : R := AdjoinRoot.root f
def α : K := AdjoinRoot.root p

lemma root_five : root^5=2 := by
  have h := AdjoinRoot.mk_self (f:=f)
  change AdjoinRoot.mk f (X^5-2)=0 at h
  rw [map_sub,map_pow,map_ofNat,AdjoinRoot.mk_X,sub_eq_zero] at h
  exact h

lemma alpha_five : α^5=2 := by
  have h := AdjoinRoot.mk_self (f:=p)
  have hf : p=X^5-2 := by simp [p,f]
  have ht : AdjoinRoot.mk p (X^5-2)=0 := by rw [← hf];exact h
  replace h := ht
  rw [map_sub,map_pow,map_ofNat,AdjoinRoot.mk_X,sub_eq_zero] at h
  exact h

lemma degree : Module.finrank ℚ K=5 := by
  rw [(AdjoinRoot.powerBasis p_irred.out.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact (fm.natDegree_map _).trans fd

lemma real_unique (φ ψ : K →+* ℝ) : φ=ψ := by
  apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
  change φ α=ψ α
  apply (show Odd (5:ℕ) by decide).strictMono_pow.injective
  change (φ α)^5=(ψ α)^5
  rw [← map_pow,← map_pow,alpha_five,map_ofNat,map_ofNat]

lemma real_places : nrRealPlaces K=1 := by
  classical
  have ht := nrRealPlaces_pos_of_odd_finrank (K:=K) (by rw [degree];decide)
  have hm : nrRealPlaces K≤1 := by
    apply Fintype.card_le_one_iff.mpr
    intro a b
    apply Subtype.ext
    apply embedding_injective K
    apply RingHom.ext
    intro x
    rw [← embedding_of_isReal_apply a.property,← embedding_of_isReal_apply b.property,
      real_unique (embedding_of_isReal a.property) (embedding_of_isReal b.property)]
  omega

lemma rank_units : Module.finrank ℤ (Additive (𝓞 K)ˣ)=2 := by
  rw [NumberField.Units.finrank_eq,NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h := card_add_two_mul_card_eq_rank K
  rw [degree,real_places] at h
  rw [real_places];omega

def integerRoot : 𝓞 K := ⟨α,by
  change IsIntegral ℤ α
  refine ⟨f,fm,?_⟩
  simp [f,alpha_five]⟩

lemma integerRoot_pow : integerRoot^5=2 := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
  exact alpha_five

def embed : R →+* 𝓞 K :=
  AdjoinRoot.lift (Int.castRingHom _) integerRoot (by
    simp [f,eval₂_sub,integerRoot_pow])

lemma embed_root : embed root=integerRoot := AdjoinRoot.lift_root _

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
    change (embed ((c:R)*root^n):K)=AdjoinRoot.of p (c:ℚ)*α^n
    rw [map_mul,map_pow,embed_root,map_intCast]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_intCast] <;> rfl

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

lemma into_real : ∃ σ : R →+* ℝ, Function.Injective σ := by
  classical
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0<nrRealPlaces K from by rw [real_places];decide)
  let ρ := embedding_of_isReal w.property
  let ι := algebraMap (𝓞 K) K
  exact ⟨ρ.comp (ι.comp embed),ρ.injective.comp (RingOfIntegers.coe_injective.comp embed_injective)⟩

end PureQuintic

namespace PureQuintic

open NumberField

/-- We need one primitive relation, without a basis or regulator of the order. -/
lemma unit_dependence (u v w : Rˣ) :
    ∃ a b c : ℤ, u^a*v^b*w^c=1 ∧ (a≠0 ∨ b≠0 ∨ c≠0) := by
  let e : Rˣ →* (𝓞 K)ˣ := Units.map embed.toMonoidHom
  let U : Fin 3 → Additive (𝓞 K)ˣ :=
    ![Additive.ofMul (e u),Additive.ofMul (e v),Additive.ofMul (e w)]
  have hd : ¬LinearIndependent ℤ U := by
    intro he
    have hh := he.fintype_card_le_finrank
    rw [Fintype.card_fin,rank_units] at hh
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨g 0,g 1,g 2,?_,?_⟩
  · have hu : e u^g 0*(e v^g 1*e w^g 2)=1 := by
      have h := congrArg Additive.toMul hg
      simpa [Fin.sum_univ_succ,U,mul_assoc] using h
    apply Units.ext
    apply embed_injective
    have hh : e (u^g 0*v^g 1*w^g 2)=e 1 := by
      rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow,map_one,mul_assoc,hu]
    exact congrArg Units.val hh
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  exact Or.inr (Or.inr hi)

lemma cube_eq {z : Rˣ} (h : z^3=1) : z=1 := by
  obtain ⟨σ,hσ⟩ := into_real
  apply Units.ext
  apply hσ
  apply (show Odd (3:ℕ) by decide).strictMono_pow.injective
  change (σ (z:R))^3=(σ ((1:Rˣ):R))^3
  rw [← map_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,map_one,one_pow]

lemma primitive_relation (u v w : Rˣ) :
    ∃ a b c : ℤ, u^a*v^b*w^c=1 ∧ ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) := by
  by_contra! h
  have hd (n : ℕ) (a b c : ℤ) (he : u^a*v^b*w^c=1) :
      (3:ℤ)^n ∣ a ∧ (3:ℤ)^n ∣ b ∧ (3:ℤ)^n ∣ c := by
    induction n generalizing a b c with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc⟩⟩ := h a b c he
      rw [ha,hb,hc] at he ⊢
      have eh : (u^a'*v^b'*w^c')^3=1 := by
        rw [← zpow_natCast (u^a'*v^b'*w^c') 3,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,← zpow_mul]
        simpa only [Nat.cast_ofNat,mul_comm 3 a',mul_comm 3 b',mul_comm 3 c'] using he
      obtain ⟨h₁,h₂,h₃⟩ := ih a' b' c' (cube_eq eh)
      rw [pow_succ']
      exact ⟨mul_dvd_mul_left _ h₁,mul_dvd_mul_left _ h₂,mul_dvd_mul_left _ h₃⟩
  have hzero (d : ℤ) (hh : ∀ n : ℕ, (3:ℤ)^n ∣ d) : d=0 := by
    by_contra hn
    have hi : ∀ n : ℕ, n<3^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ];omega
    have hv := Int.natAbs_dvd_natAbs.mpr (hh d.natAbs)
    rw [Int.natAbs_pow] at hv
    exact (hi _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hv)
  obtain ⟨a,b,c,he,hne⟩ := unit_dependence u v w
  have ha := hzero a fun n => (hd n a b c he).1
  have hb := hzero b fun n => (hd n a b c he).2.1
  have hc := hzero c fun n => (hd n a b c he).2.2
  exact hne.elim (fun h' => h' ha) (fun h' => h'.elim (fun t => t hb) (fun t => t hc))

end PureQuintic

namespace PureQuintic

/-- An element of 1+3mR with a specified linear term. -/
def LinearTerm {A : Type*} [CommRing A] (m : A) (u : Aˣ) (x : A) : Prop :=
  ∃ b : A, (u:A)=1+3*m*(x+3*b)

section ModThree
variable {A : Type*} [CommRing A] {m x y : A} {u v : Aˣ}

lemma LinearTerm.product (hu : LinearTerm m u x) (hv : LinearTerm m v y) :
    LinearTerm m (u*v) (x+y) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a+b+m*(x+3*a)*(y+3*b),?_⟩
  rw [Units.val_mul,ha,hb]
  ring

lemma LinearTerm.inverse (hu : LinearTerm m u x) :
    LinearTerm m u⁻¹ (-x) := by
  obtain ⟨a,ha⟩ := hu
  have ht : (u:A)*↑(u⁻¹)=1 := u.val_inv
  rw [ha] at ht
  refine ⟨-a+m*(x+3*a)^2*↑(u⁻¹),?_⟩
  linear_combination (1-3*m*(x+3*a))*ht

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

lemma LinearTerm.cube (hu : LinearTerm m u x) : LinearTerm (3*m) (u^3) x := by
  obtain ⟨a,ha⟩ := hu
  let b := x+3*a
  refine ⟨a+m*b^2+m^2*b^3,?_⟩
  rw [Units.val_pow_eq_pow_val,ha]
  unfold b
  ring

lemma LinearTerm.lift (hu : LinearTerm 1 u x) (n : ℕ) :
    LinearTerm ((3:A)^n) (u^(3^n:ℕ)) x := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ' (3:A),pow_succ (3:ℕ),pow_mul]
    exact ih.cube

end ModThree

lemma cancel_three (n : ℕ) {x : R} (h : 3*(3:R)^n*x=0) : x=0 := by
  obtain ⟨σ,hσ⟩ := into_real
  apply hσ
  have he := congrArg σ h
  rw [map_mul,map_mul,map_pow,map_ofNat,map_zero] at he
  rw [map_zero]
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma linear_relation {U V W : Rˣ} {x y z : R}
    (hu : LinearTerm 1 U x) (hv : LinearTerm 1 V y) {n : ℕ}
    (hw : LinearTerm ((3:R)^n) W z) :
    ∃ a b c : ℤ, ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) ∧ (3:R) ∣ a*x+b*y+c*z := by
  obtain ⟨a,b,c,hr,hn⟩ := primitive_relation (U^(3^n:ℕ)) (V^(3^n:ℕ)) W
  obtain ⟨r,h⟩ := ((((hu.lift n).scale a).product ((hv.lift n).scale b)).product (hw.scale c))
  rw [hr,Units.val_one] at h
  have h₀ := cancel_three n (show 3*(3:R)^n*(a*x+b*y+c*z+3*r)=0 by linear_combination -h)
  exact ⟨a,b,c,hn,-r,by linear_combination h₀⟩

end PureQuintic

namespace PureQuintic

abbrev Five := Fin 5 → ℤ

def product (a b : Five) : Five :=
  ![a 0*b 0+2*(a 1*b 4+a 2*b 3+a 3*b 2+a 4*b 1),
    a 0*b 1+a 1*b 0+2*(a 2*b 4+a 3*b 3+a 4*b 2),
    a 0*b 2+a 1*b 1+a 2*b 0+2*(a 3*b 4+a 4*b 3),
    a 0*b 3+a 1*b 2+a 2*b 1+a 3*b 0+2*a 4*b 4,
    a 0*b 4+a 1*b 3+a 2*b 2+a 3*b 1+a 4*b 0]

def value (a : Five) : R :=
  (a 0:R)+a 1*root+a 2*root^2+a 3*root^3+a 4*root^4

lemma value_product (a b : Five) : value (product a b)=value a*value b := by
  simp only [value,product,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -((a 1:R)*b 4+(a 2:R)*b 3+(a 3:R)*b 2+(a 4:R)*b 1+
    ((a 2:R)*b 4+(a 3:R)*b 3+(a 4:R)*b 2)*root+((a 3:R)*b 4+(a 4:R)*b 3)*root^2+
    (a 4:R)*b 4*root^3)*root_five

def squareVec (x : Five) := product x x

def p80 (x : Five) : Five :=
  let z := squareVec (squareVec (squareVec (squareVec x)))
  product z (squareVec (squareVec z))

lemma value_p80 (a : Five) : value (p80 a)=value a^80 := by
  simp only [p80,squareVec,value_product,← sq]
  ring

def ua : Five := ![-1,1,0,0,0]
def ub : Five := ![1,1,1,1,1]
def va : Five := ![-1,0,1,-1,1]
def vb : Five := ![-1,0,1,1,0]
def logU : Five := ![0,1,-1,-1,0]
def logV : Five := ![0,-1,-1,0,1]
def first : Five := ![1,0,0,0,0]

lemma value_first : value first=1 := by norm_num [value,first,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

lemma units0 : product ua ub=first ∧ product va vb=first := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

def U : Rˣ :=
  ⟨value ua,value ub,by rw [← value_product,units0.1,value_first],
    by rw [mul_comm,← value_product,units0.1,value_first]⟩
def V : Rˣ :=
  ⟨value va,value vb,by rw [← value_product,units0.2,value_first],
    by rw [mul_comm,← value_product,units0.2,value_first]⟩

set_option maxHeartbeats 2800000 in
lemma local_table :
    (∀ i, 9 ∣ p80 ua i-first i-3*logU i) ∧
    (∀ i, 9 ∣ p80 va i-first i-3*logV i) := by decide +kernel

lemma value_linear (a b : Five) (ha : ∀ i, 9 ∣ p80 a i-first i-3*b i)
    (u : Rˣ) (hu : (u:R)=value a) : LinearTerm 1 (u^80) (value b) := by
  choose d hd using ha
  refine ⟨value d,?_⟩
  rw [Units.val_pow_eq_pow_val,hu,← value_p80]
  have h (i : Fin 5) : (p80 a i:R)=first i+3*(b i:R)+9*(d i:R) := by
    have hi : p80 a i=first i+3*b i+9*d i := by have := hd i;omega
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] using congrArg (fun n : ℤ => (n:R)) hi
  have hc := value_first
  unfold value at *
  rw [h,h,h,h,h]
  linear_combination hc

lemma log_u : LinearTerm 1 (U^80) (value logU) := value_linear ua _ local_table.1 U rfl
lemma log_v : LinearTerm 1 (V^80) (value logV) := value_linear va _ local_table.2 V rfl

end PureQuintic

namespace PureQuintic
open Polynomial

lemma mk_int (a : ℤ) : AdjoinRoot.mk f (C a) = (a:R) := by
  rw [AdjoinRoot.mk_C]
  simpa using map_intCast (AdjoinRoot.of f) a

lemma three_coeff (a b c d e : ℤ)
    (h : (3:R) ∣ (a:R)+b*root+c*root^2+d*root^3+e*root^4) :
    3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d ∧ 3 ∣ e := by
  let g : ℤ[X] := C a+C b*X+C c*X^2+C d*X^3+C e*X^4
  have hg : AdjoinRoot.mk f g=(a:R)+b*root+c*root^2+d*root^3+e*root^4 := by
    unfold g
    simp only [map_add,map_mul,map_pow,mk_int,AdjoinRoot.mk_X,root]
  have hd : g.degree<f.degree := by
    rw [degree_eq_natDegree fm.ne_zero,fd]
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt]
    exact lt_of_le_of_lt (show g.natDegree≤4 by unfold g;compute_degree) (by decide)
  rw [← hg] at h
  obtain ⟨r,hr⟩ := h
  have he := congrArg (AdjoinRoot.modByMonicHom fm) hr
  rw [AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff fm).mpr hd,
    show (3:R)*r=(3:ℤ) • r by rw [zsmul_eq_mul];norm_num,map_smul] at he
  have ht (i : ℕ) : 3 ∣ g.coeff i := by
    rw [he,coeff_smul,smul_eq_mul]
    exact dvd_mul_right _ _
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := ht 2
  have h₃ := ht 3
  have h₄ := ht 4
  simp only [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₀ h₁ h₂ h₃ h₄
  norm_num at h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀,h₁,h₂,h₃,h₄⟩

def H : R := root^4-root^3+root^2-root+1

lemma next_coeff {a b : ℤ} {n : ℕ} {z : Rˣ}
    (hz : LinearTerm ((3:R)^n) z ((a:R)-b*H)) : 3 ∣ a ∧ 3 ∣ b := by
  obtain ⟨u,v,w,hneq,hv⟩ := linear_relation log_u log_v hz
  have hh : (3:R) ∣
      ((w*(a-b):ℤ):R)+(u-v+w*b:ℤ)*root+(-u-v-w*b:ℤ)*root^2+
        (-u+w*b:ℤ)*root^3+(v-w*b:ℤ)*root^4 := by
    have hs : (u:R)*value logU+v*value logV+w*((a:R)-b*H)=
        ((w*(a-b):ℤ):R)+(u-v+w*b:ℤ)*root+(-u-v-w*b:ℤ)*root^2+
        (-u+w*b:ℤ)*root^3+(v-w*b:ℤ)*root^4 := by
      norm_num [value,logU,logV,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,H]
      ring
    rwa [← hs]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := three_coeff _ _ _ _ _ hh
  have hw : ¬3 ∣ w := by omega
  have hc : (3:ℤ) ∣ w*b := by omega
  have hp : Prime (3:ℤ) := by norm_num
  have hb := (hp.dvd_mul.mp hc).resolve_left hw
  exact ⟨(dvd_sub_left hb).mp ((hp.dvd_mul.mp h₀).resolve_left hw),hb⟩

lemma all_threes {a b : ℤ} {z : Rˣ} (he : (z:R)=1+(a:R)-b*H)
    (ha : 3 ∣ a) (hb : 3 ∣ b) (n : ℕ) : (3:ℤ)^(n+1) ∣ a ∧ (3:ℤ)^(n+1) ∣ b := by
  induction n with
  | zero => rw [pow_one];exact ⟨ha,hb⟩
  | succ n ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    have ht : LinearTerm ((3:R)^n) z ((u:R)-v*H) := by
      refine ⟨0,?_⟩
      rw [he,hu,hv,pow_succ' (3:ℤ)]
      push_cast
      ring
    have hh := next_coeff ht
    rw [hu,hv,pow_succ (3:ℤ) (n+1)]
    exact ⟨mul_dvd_mul_left _ hh.1,mul_dvd_mul_left _ hh.2⟩

lemma rigidity {a b : ℤ} {z : Rˣ} (he : (z:R)=1+(a:R)-b*H)
    (ha : 3 ∣ a) (hb : 3 ∣ b) : a=0 := by
  by_contra hh
  have h := Int.natAbs_dvd_natAbs.mpr (all_threes he ha hb a.natAbs).1
  rw [Int.natAbs_pow] at h
  have hi : ∀ i : ℕ, i<3^(i+1) := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ];omega
  exact (hi _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hh) h)

end PureQuintic

namespace PureQuintic

lemma local_solution {g t : ℕ} (h : 2*g^10=t^5+3) :
    (3:ℤ) ∣ (g:ℤ)^2-1 ∧ (9:ℤ) ∣ (g:ℤ)^2+t ∧
    (3:ℤ) ∣ 2*((g:ℤ)^2)^4+(t:ℤ)^4 := by
  have h' : 2*(g:ZMod 9)^10=(t:ZMod 9)^5+3 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:ZMod 9)) h
  have tab : ∀ a b : ZMod 9, 2*a^10=b^5+3 →
      (a^2-1).val%3=0 ∧ a^2+b=0 ∧ (2*(a^2)^4+b^4).val%3=0 := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := tab g t h'
  constructor
  · have he := ZMod.val_intCast (n:=9) ((g:ℤ)^2-1)
    push_cast at he
    omega
  constructor
  · change ((9:ℕ):ℤ) ∣ (g:ℤ)^2+t
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hb
  have he := ZMod.val_intCast (n:=9) (2*((g:ℤ)^2)^4+(t:ℤ)^4)
  push_cast at he
  omega

lemma extracted_unit (x y d w : ℤ) (he : 2*x^5=y^5+3) (hd : x+y=3*d)
    (hw : 2*x^4+y^4=3*w) : ∃ z : Rˣ, (z:R)=1+((x-1:ℤ):R)-d*H := by
  let z : R := (x:R)-d*H
  let q : R := (w:R)+d*((y:R)^3*root+x*y^2*root^2+x^2*y*root^3+x^3*root^4)
  let r : R := ((x:R)*root)^4+((x:R)*root)^3*y+((x:R)*root)^2*y^2+x*root*y^3+(y:R)^4
  have he' : 2*(x:R)^5=(y:R)^5+3 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] using congrArg (fun n : ℤ => (n:R)) he
  have hd' : (x:R)+y=3*d := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] using congrArg (fun n : ℤ => (n:R)) hd
  have hw' : 2*(x:R)^4+(y:R)^4=3*w := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] using congrArg (fun n : ℤ => (n:R)) hw
  have hz : (1+root)*z=(x:R)*root-y := by
    unfold z H
    linear_combination hd'-(d:R)*root_five
  have hq : (1+root)*r=3*q := by
    unfold r q
    linear_combination hw'+((y:R)^3*root+(x:R)*y^2*root^2+(x:R)^2*y*root^3+(x:R)^3*root^4)*hd'+(x:R)^4*root_five
  have hr : ((x:R)*root-y)*r=3 := by
    unfold r
    linear_combination he'+(x:R)^5*root_five
  have hc : z*q=1 := by
    apply sub_eq_zero.mp
    apply cancel_three 0
    rw [pow_zero, mul_one]
    linear_combination r*hz+hr-z*hq
  refine ⟨⟨z,q,hc,by rw [mul_comm,hc]⟩,?_⟩
  change z=_
  unfold z
  push_cast
  ring

theorem cubic_index {g t : ℕ} (h : 2*g^10=t^5+3) : g=1 := by
  obtain ⟨h₁,⟨r,hr⟩,w,hw⟩ := local_solution h
  have he : 2*((g:ℤ)^2)^5=(t:ℤ)^5+3 := by rw [← pow_mul];exact_mod_cast h
  obtain ⟨z,hz⟩ := extracted_unit _ _ (3*r) w he (by omega) hw
  have hg := rigidity hz h₁ (by omega)
  nlinarith only [hg,show (0:ℤ)≤g by positivity]

end PureQuintic

namespace GoldenIndex

open QuadraticAlgebra
abbrev G := QuadraticAlgebra ℤ 1 1
def phi : G := ⟨0,1⟩

lemma norm_shape (z : G) : z.norm=z.re^2+z.re*z.im-z.im^2 := by
  rw [norm_def];ring

lemma norm_factor (z : G) : (z.norm:G)=z*star z := by
  ext <;> simp [norm_shape,sq] <;> ring

lemma norm_nonzero {z : G} (h : z≠0) : z.norm≠0 := by
  intro he
  rw [norm_shape] at he
  have ev : (2*z.re+z.im)^2=5*z.im^2 := by linear_combination 4*he
  by_cases hz : z.im=0
  · have hr : z.re=0 := by rw [hz] at he;nlinarith
    exact h (by ext <;> simp [hz,hr])
  have hq : IsSquare ((5:ℕ):ℚ) := by
    have hne : (z.im:ℚ)≠0 := by exact_mod_cast hz
    have eq : (2*(z.re:ℚ)+z.im)^2=5*(z.im:ℚ)^2 := by exact_mod_cast ev
    refine ⟨(2*(z.re:ℚ)+z.im)/z.im,?_⟩
    rw [← sq,div_pow,eq_div_iff (by positivity),eq]
    norm_num
  exact ((by decide : Nat.Prime 5).prime.not_isSquare) (Rat.isSquare_natCast_iff.mp hq)

instance domain : IsDomain G := by
  letI : NoZeroDivisors G := ⟨fun {a b} hab => by
    by_contra! hs
    have h := mul_ne_zero (norm_nonzero hs.1) (norm_nonzero hs.2)
    exact h (by rw [← map_mul,hab,QuadraticAlgebra.norm_zero])⟩
  exact NoZeroDivisors.to_isDomain G

lemma nearby (a b : ℤ) (hb : b≠0) :
    ∃ k : ℤ, 2*|a-k*b|≤|b| := by
  have hh := Int.emod_add_ediv_mul a b
  have hr := Int.emod_nonneg a hb
  have ht := Int.emod_lt_abs a hb
  by_cases h : 2*(a%b)≤|b|
  · refine ⟨a/b,?_⟩
    rw [show a-a/b*b=a%b by omega,abs_of_nonneg hr]
    exact h
  rcases lt_or_gt_of_ne hb with h₁|h₁
  · rw [abs_of_neg h₁] at h ht ⊢
    refine ⟨a/b-1,?_⟩
    rw [sub_mul,one_mul,abs_of_neg (by omega : a-(a/b*b-b)<0)]
    omega
  rw [abs_of_pos h₁] at h ht ⊢
  refine ⟨a/b+1,?_⟩
  rw [add_mul,one_mul,abs_of_neg (by omega : a-(a/b*b+b)<0)]
  omega

lemma norm_box (x : G) (b : ℤ) (hb : b≠0)
    (h₁ : 2*|x.re|≤|b|) (h₂ : 2*|x.im|≤|b|) : |x.norm| < |b|^2 := by
  have hp := sq_pos_of_ne_zero hb
  have wx := mul_self_le_mul_self (by positivity) h₁
  have wy := mul_self_le_mul_self (by positivity) h₂
  have h₃ : 4*x.re^2≤b^2 := by
    rw [← sq,← sq, mul_pow,sq_abs,sq_abs] at wx
    linarith
  have h₄ : 4*x.im^2≤b^2 := by
    rw [← sq,← sq,mul_pow,sq_abs,sq_abs] at wy
    linarith
  rw [norm_shape,sq_abs,abs_lt]
  constructor <;> nlinarith only [hp,h₃,h₄,sq_nonneg (x.re+x.im),sq_nonneg (x.re-x.im),
    sq_nonneg x.re,sq_nonneg x.im]

lemma division (x y : G) (hy : y≠0) :
    ∃ q : G, (x-q*y).norm.natAbs<y.norm.natAbs := by
  have hb := norm_nonzero hy
  obtain ⟨r,hr⟩ := nearby (x*star y).re y.norm hb
  obtain ⟨t,ht⟩ := nearby (x*star y).im y.norm hb
  let q : G := ⟨r,t⟩
  have hn := norm_box (x*star y-q*(y.norm:G)) y.norm hb
    (by simpa [q] using hr) (by simpa [q] using ht)
  rw [norm_factor,← mul_assoc,← sub_mul,map_mul,QuadraticAlgebra.norm_star,abs_mul,sq] at hn
  have hu := lt_of_mul_lt_mul_right hn (abs_nonneg _)
  exact ⟨q,by rw [← Nat.cast_lt (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs];exact hu⟩

lemma bezout (x y : G) (hx : x≠0) :
    ∃ d : G, d≠0 ∧ d ∣ x ∧ d ∣ y ∧ ∃ a b : G, d=a*x+b*y := by
  classical
  let P := fun n : ℕ => ∃ a b : G, a*x+b*y≠0 ∧ (a*x+b*y).norm.natAbs=n
  have hn : ∃ n, P n := ⟨x.norm.natAbs,1,0,by simpa using hx,by simp⟩
  obtain ⟨a,b,h₀,hmin⟩ := Nat.find_spec hn
  let d := a*x+b*y
  have good (c t : G) : d ∣ c*x+t*y := by
    obtain ⟨q,hq⟩ := division (c*x+t*y) d h₀
    have hz : c*x+t*y-q*d=0 := by
      by_contra he
      have hh : Nat.find hn≤(c*x+t*y-q*d).norm.natAbs := by
        apply Nat.find_min' hn
        refine ⟨c-q*a,t-q*b,?_⟩
        rw [show (c-q*a)*x+(t-q*b)*y=c*x+t*y-q*d by unfold d;ring]
        exact ⟨he,rfl⟩
      exact hq.not_ge ((le_of_eq hmin).trans hh)
    exact ⟨q,by rw [mul_comm d q];exact sub_eq_zero.mp hz⟩
  exact ⟨d,h₀,by simpa using good 1 0,by simpa using good 0 1,a,b,rfl⟩

lemma fifth_factor {x y z : G} (hx : x≠0) (hy : y≠0)
    (hc : IsCoprime x y) (he : x*y=z^5) :
    ∃ d u : G, IsUnit u ∧ x=d^5*u := by
  obtain ⟨d,hd,⟨h,hh⟩,⟨k,hk⟩,a,b,ha⟩ := bezout x z hx
  have hco : IsCoprime h k := by
    refine ⟨a,b,mul_left_cancel₀ hd ?_⟩
    rw [hh,hk] at ha
    linear_combination -ha
  have hp : IsCoprime d y := hc.of_isCoprime_of_dvd_left ⟨_,hh⟩
  have h₁ : d^5 ∣ x := hp.pow_left.dvd_of_dvd_mul_right (by rw [he,hk,mul_pow];exact dvd_mul_right _ _)
  have h₂ : k^5 ∣ y := by
    apply (hco.symm.pow_left).dvd_of_dvd_mul_left (y:=h)
    rw [hh,hk,mul_pow] at he
    refine ⟨d^4,mul_left_cancel₀ hd ?_⟩
    linear_combination he
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  have hz : z≠0 := by intro hz;rw [hz,zero_pow (by decide : (5:ℕ)≠0)] at he;exact mul_ne_zero hx hy he
  refine ⟨d,u,?_,hu⟩
  have huv : u*v=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hz)
    rw [hu,hv] at he
    rw [hk,mul_pow] at he ⊢
    linear_combination he
  exact isUnit_iff_exists_inv.mpr ⟨v,huv⟩

end GoldenIndex

namespace GoldenIndex

open QuadraticAlgebra

def θ : Gˣ :=
  ⟨phi,phi-1,by ext <;> norm_num [phi],by ext <;> norm_num [phi]⟩

def height (x : G) := (2*x.re+x.im).natAbs+2*x.im.natAbs

lemma decrease_pos (a b : ℤ) (hb : 0<b)
    (hu : a^2+a*b-b^2=1 ∨ a^2+a*b-b^2= -1) :
    (3*b+a).natAbs+2*(a+b).natAbs < (2*a+b).natAbs+2*b.natAbs ∨
    (2*b-a).natAbs+2*a.natAbs < (2*a+b).natAbs+2*b.natAbs := by
  have hm : -1≤a^2+a*b-b^2 ∧ a^2+a*b-b^2≤1 := by omega
  have hz : a*(a+b)≥0 := by nlinarith only [hm.1,hb]
  have hu' : a≤b := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hb]
  have hl : -(2*b)≤a := by
    by_contra! h
    have hh : 0< -a-2*b := by omega
    nlinarith [mul_pos hh hb,sq_nonneg (-a-2*b)]
  have h : a≤ -b ∨ 0≤a := by
    by_contra! h
    have ht : a*(a+b)<0 := mul_neg_of_neg_of_pos h.2 (by omega)
    exact hz.not_gt ht
  omega

lemma decrease (x : G) (h : IsUnit x) (hn : x.im≠0) :
    height (x*↑θ)<height x ∨ height (x*↑(θ⁻¹))<height x := by
  have hu : x.re^2+x.re*x.im-x.im^2=1 ∨ x.re^2+x.re*x.im-x.im^2= -1 := by
    rw [← norm_shape]
    exact Int.isUnit_iff.mp (h.map QuadraticAlgebra.norm)
  change height (x*phi)<height x ∨ height (x*(phi-1))<height x
  simp only [height,phi,re_mul,im_mul,re_sub,im_sub,re_one,im_one]
  rcases lt_or_gt_of_ne hn with hh|hh
  · have ht := decrease_pos (-x.re) (-x.im) (by omega) (by
      rw [show (-x.re)^2+ -x.re* -x.im-(-x.im)^2=x.re^2+x.re*x.im-x.im^2 by ring];exact hu)
    omega
  have ht := decrease_pos x.re x.im hh hu
  omega

lemma unit_expansion (z : G) (h : IsUnit z) : ∃ (w : G) (i : ℤ), z=w^5*↑(θ^i) := by
  suffices aux : ∀ n : ℕ, ∀ x : G, height x=n → IsUnit x → ∃ (w : G) (i : ℤ), x=w^5*↑(θ^i) from
    aux _ z rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hu
    by_cases he : x.im=0
    · have hh := Int.isUnit_iff.mp (hu.map QuadraticAlgebra.norm)
      rw [norm_shape,he] at hh
      have hsq : x.re^2=1 := by rcases hh with hh|hh <;> nlinarith
      have hr : x.re=1 ∨ x.re= -1 := by
        exact sq_eq_one_iff.mp hsq
      rcases hr with hr|hr
      · have h₁ : x=1 := by ext <;> simp [hr,he]
        exact ⟨1,0,by simp [h₁]⟩
      have h₁ : x= -1 := by ext <;> simp [hr,he]
      exact ⟨-1,0,by norm_num [h₁]⟩
    rcases decrease x hu he with h₁|h₁
    · obtain ⟨w,i,hwi⟩ := ih _ (h₁.trans_eq hx) _ rfl (hu.mul θ.isUnit)
      refine ⟨w,i+ -1,?_⟩
      rw [zpow_add,zpow_neg_one,Units.val_mul,← mul_assoc,← hwi,mul_assoc,Units.mul_inv,mul_one]
    obtain ⟨w,i,hwi⟩ := ih _ (h₁.trans_eq hx) _ rfl (hu.mul (θ⁻¹).isUnit)
    refine ⟨w,i+1,?_⟩
    rw [zpow_add,zpow_one,Units.val_mul,← mul_assoc,← hwi,mul_assoc,Units.inv_mul,mul_one]

lemma unit_reduce {x y z : G} (hx : x≠0) (hy : y≠0)
    (hc : IsCoprime x y) (he : x*y=z^5) :
    ∃ (w : G) (i : ℕ), i≤4 ∧ x=w^5*phi^i := by
  obtain ⟨d,u,hu,h⟩ := fifth_factor hx hy hc he
  obtain ⟨w,n,hn⟩ := unit_expansion _ hu
  obtain ⟨a,k,hh,ha⟩ : ∃ (a : ℕ) (k : ℤ), n=k*5+a ∧ a≤4 :=
    ⟨(n%5).toNat,n/5,by omega,by omega⟩
  refine ⟨d*w*↑(θ^k),a,ha,?_⟩
  have hz : θ^(k*5)=(θ^k)^5 := by rw [zpow_mul];norm_num
  rw [h,hn,hh,zpow_add,hz,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,show (θ:G)=phi by rfl]
  ring

end GoldenIndex

namespace GoldenIndex
open QuadraticAlgebra

lemma residue {g t : ℕ} (hg : ¬5 ∣ g) (he : 4*g^20+5=10*g^10+t^5) :
    (25:ℤ) ∣ (g:ℤ)^10-1 := by
  have h : 4*(g:ZMod 25)^20+5=10*(g:ZMod 25)^10+(t:ZMod 25)^5 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun j : ℕ => (j:ZMod 25)) he
  have h₀ : ∀ z : ZMod 25, ¬5 ∣ z.val → z^10=1 ∨ z^10= -1 := by decide +kernel
  have h₁ : ∀ z : ZMod 25, 4*(-1)^2+5≠10*(-1)+z^5 := by decide +kernel
  have h₂ : (g:ZMod 25)^10=1 := by
    rcases h₀ g (by rw [ZMod.val_natCast];omega) with h₂|h₂
    · exact h₂
    rw [show (g:ZMod 25)^20=((g:ZMod 25)^10)^2 by ring,h₂] at h
    exact (h₁ t h).elim
  change ((25:ℕ):ℤ) ∣ (g:ℤ)^10-1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr h₂

lemma coordinates_five (z : G) :
    (z^5).re=z.re^5+10*z.re^3*z.im^2+10*z.re^2*z.im^3+10*z.re*z.im^4+3*z.im^5 ∧
    (z^5).im=5*(z.re^4*z.im+2*z.re^3*z.im^2+4*z.re^2*z.im^3+3*z.re*z.im^4+z.im^5) := by
  rw [show z^5=z*z*z*z*z by ring]
  simp only [re_mul,im_mul]
  constructor <;> ring

lemma twist_zero {d w : G} {i : ℕ} (hi : i≤4)
    (hr : d.re=1) (hu : 25 ∣ d.im) (h : d=w^5*phi^i) : i=0 := by
  have hw : 5 ∣ (w^5).im := by rw [(coordinates_five w).2];exact dvd_mul_right _ _
  have h₀ : 5 ∣ (phi^i).im := by
    have hh : (phi^i).im=d.im*(phi^i).re-(w^5).im*(phi^i).norm := by
      rw [h,im_mul,norm_shape]
      rw [h,re_mul] at hr
      linear_combination -(phi^i).im*hr
    rw [hh]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_trans (by decide : (5:ℤ) ∣ 25) hu) _)
      (dvd_mul_of_dvd_left hw _)
  interval_cases i <;> first | rfl | (exfalso; revert h₀; decide +kernel)

lemma primitive_root {z : G} (he : (z^5).re=1) (h : 25 ∣ (z^5).im) :
    (5:ℤ) ∣ z.re-1 ∧ (5:ℤ) ∣ z.im := by
  rw [(coordinates_five z).1] at he
  rw [(coordinates_five z).2] at h
  have hm : (5:ℤ) ∣ z.re^4*z.im+2*z.re^3*z.im^2+4*z.re^2*z.im^3+3*z.re*z.im^4+z.im^5 :=
    by omega
  have hn : ((5:ℕ):ℤ) ∣ z.re^4*z.im+2*z.re^3*z.im^2+4*z.re^2*z.im^3+3*z.re*z.im^4+z.im^5 := hm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  have hv := congrArg (fun a : ℤ => (a:ZMod 5)) he
  push_cast at hn hv
  have hh : ∀ x y : ZMod 5, x^5+10*x^3*y^2+10*x^2*y^3+10*x*y^4+3*y^5=1 →
      x^4*y+2*x^3*y^2+4*x^2*y^3+3*x*y^4+y^5=0 → x=1 ∧ y=0 := by decide +kernel
  obtain ⟨a,b⟩ := hh z.re z.im hv hn
  change ((5:ℕ):ℤ) ∣ z.re-1 ∧ ((5:ℕ):ℤ) ∣ z.im
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact ⟨sub_eq_zero.mpr a,b⟩

lemma extract {g t : ℕ} (hg : ¬5 ∣ g) (he : 4*g^20+5=10*g^10+t^5) :
    ∃ z : G, z^5=⟨1,2*((g:ℤ)^10-1)⟩ ∧ (5:ℤ) ∣ z.re-1 ∧ (5:ℤ) ∣ z.im := by
  let c := 2*((g:ℤ)^10-1)
  let x : G := ⟨1,c⟩
  have hx : x≠0 := fun h => absurd (congrArg QuadraticAlgebra.re h) (by change (1:ℤ)≠0;decide)
  have hy : star x≠0 := by simpa using hx
  have hd : 25 ∣ c := dvd_mul_of_dvd_right (residue hg he) _
  have hf : x*star x=(-(t:G))^5 := by
    have hv : 4*(g:ℤ)^20+5=10*(g:ℤ)^10+(t:ℤ)^5 := by exact_mod_cast he
    have hn : x.norm= -(t:ℤ)^5 := by
      rw [norm_shape]
      dsimp [x,c]
      linear_combination -hv
    rw [← norm_factor,hn]
    push_cast
    ring
  have hb : IsCoprime x (c:G) := by
    refine ⟨1,-phi,?_⟩
    ext <;> simp [x,phi] <;> ring
  have hr : (2*phi-1)^2=(5:G) := by rw [sq];ext <;> norm_num [phi]
  have hc : IsCoprime x (star x) := by
    have hcd : (2*phi-1) ∣ (c:G) := by
      apply dvd_trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))
      rw [hr]
      have hs : (5:ℤ) ∣ c := by omega
      obtain ⟨v,hv⟩ := hs
      exact ⟨v,by rw [hv];push_cast;rfl⟩
    have hcop := hb.mul_right (hb.of_isCoprime_of_dvd_right hcd)
    obtain ⟨a,b,hh⟩ := hcop
    have hr' : (c:G)*(2*phi-1)=x-star x := by ext <;> simp [x,phi] <;> ring
    rw [hr'] at hh
    exact ⟨a+b,-b,by linear_combination hh⟩
  obtain ⟨z,i,hi,hz⟩ := unit_reduce hx hy hc hf
  have h₀ := twist_zero hi (show x.re=1 from rfl) hd hz
  rw [h₀,pow_zero,mul_one] at hz
  refine ⟨z,hz.symm,primitive_root (by rw [← hz]) ?_⟩
  rw [← hz];exact hd

end GoldenIndex

namespace GoldQuintic

open Polynomial NumberField NumberField.InfinitePlace

def f : ℤ[X] := X^5+5*X^3+5*X-1
def p := f.map (Int.castRingHom ℚ)
lemma fm : f.Monic := by unfold f;monicity <;> norm_num
lemma fd : f.natDegree=5 := by unfold f;compute_degree!

lemma irreducible_int : Irreducible f := by
  let g : ℤ[X] := X^5+C 5*X^4+C 15*X^3+C 25*X^2+C 25*X+C 10
  have hg : taylorEquiv (1:ℤ) f=g := by
    change taylor (1:ℤ) f=g
    rw [taylor_apply]
    unfold f g
    simp only [sub_comp,add_comp,pow_comp,mul_comp,X_comp,ofNat_comp,one_comp,map_ofNat,map_one]
    ring
  rw [← MulEquiv.irreducible_iff (taylorEquiv (1:ℤ)),hg]
  have gm : g.Monic := by unfold g;monicity <;> norm_num
  have hd : g.degree=(5:ℕ) := by rw [degree_eq_natDegree gm.ne_zero];congr 1;unfold g;compute_degree!
  have hp : (Ideal.span {(5:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (5:ℤ)≠0)).mpr (by norm_num)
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

instance p_irred : Fact (Irreducible p) := ⟨
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast fm.isPrimitive).mp irreducible_int⟩

abbrev K := AdjoinRoot p
abbrev R := AdjoinRoot f
def root : R := AdjoinRoot.root f
def α : K := AdjoinRoot.root p

lemma root_five : root^5=1-5*root-5*root^3 := by
  have h := AdjoinRoot.mk_self (f:=f)
  change AdjoinRoot.mk f (X^5+5*X^3+5*X-1)=0 at h
  simp only [map_sub,map_one,map_add,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  unfold root
  linear_combination h

lemma alpha_five : α^5+5*α^3+5*α-1=0 := by
  have hp : p=X^5+5*X^3+5*X-1 := by simp [p,f]
  have h : AdjoinRoot.mk p (X^5+5*X^3+5*X-1)=0 := by rw [← hp];exact AdjoinRoot.mk_self (f:=p)
  simp only [map_sub,map_one,map_add,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

lemma degree : Module.finrank ℚ K=5 := by
  rw [(AdjoinRoot.powerBasis p_irred.out.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact (fm.natDegree_map _).trans fd

lemma real_unique (φ ψ : K →+* ℝ) : φ=ψ := by
  apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
  change φ α=ψ α
  have hm (x : K →+* ℝ) : (x α)^5+5*(x α)^3+5*(x α)-1=0 := by
    simpa only [map_pow,map_add,map_sub,map_zero,map_mul,map_ofNat,map_one] using congrArg x alpha_five
  have hd (a b : ℝ) (h : a<b) : a^5+5*a^3+5*a-1 < b^5+5*b^3+5*b-1 := by
    have hh : a^5<b^5 := (show Odd (5:ℕ) by decide).pow_lt_pow.mpr h
    have ht : a^3<b^3 := (show Odd (3:ℕ) by decide).pow_lt_pow.mpr h
    linarith
  rcases lt_trichotomy (φ α) (ψ α) with h|h|h
  · exact ((hd _ _ h).ne ((hm φ).trans (hm ψ).symm)).elim
  · exact h
  exact ((hd _ _ h).ne ((hm ψ).trans (hm φ).symm)).elim

lemma real_places : nrRealPlaces K=1 := by
  classical
  have ht := nrRealPlaces_pos_of_odd_finrank (K:=K) (by rw [degree];decide)
  have hm : nrRealPlaces K≤1 := by
    apply Fintype.card_le_one_iff.mpr
    intro a b
    apply Subtype.ext
    apply embedding_injective K
    apply RingHom.ext
    intro x
    rw [← embedding_of_isReal_apply a.property,← embedding_of_isReal_apply b.property,
      real_unique (embedding_of_isReal a.property) (embedding_of_isReal b.property)]
  omega

lemma rank_units : Module.finrank ℤ (Additive (𝓞 K)ˣ)=2 := by
  rw [NumberField.Units.finrank_eq,NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h := card_add_two_mul_card_eq_rank K
  rw [degree,real_places] at h
  rw [real_places];omega

def integerRoot : 𝓞 K := ⟨α,by
  change IsIntegral ℤ α
  refine ⟨f,fm,?_⟩
  simp [f,alpha_five]⟩

lemma integerRoot_pow : integerRoot^5+5*integerRoot^3+5*integerRoot-1=0 := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat,map_sub,map_add,map_mul,map_one,map_zero]
  exact alpha_five

def embed : R →+* 𝓞 K :=
  AdjoinRoot.lift (Int.castRingHom _) integerRoot (by
    simp [f,eval₂_sub,integerRoot_pow])

lemma embed_root : embed root=integerRoot := AdjoinRoot.lift_root _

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
    change (embed ((c:R)*root^n):K)=AdjoinRoot.of p (c:ℚ)*α^n
    rw [map_mul,map_pow,embed_root,map_intCast]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_intCast] <;> rfl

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

lemma into_real : ∃ σ : R →+* ℝ, Function.Injective σ := by
  classical
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0<nrRealPlaces K from by rw [real_places];decide)
  let ρ := embedding_of_isReal w.property
  let ι := algebraMap (𝓞 K) K
  exact ⟨ρ.comp (ι.comp embed),ρ.injective.comp (RingOfIntegers.coe_injective.comp embed_injective)⟩

end GoldQuintic

namespace GoldQuintic

open NumberField

/-- We need one primitive relation, without a basis or regulator of the order. -/
lemma unit_dependence (u v w : Rˣ) :
    ∃ a b c : ℤ, u^a*v^b*w^c=1 ∧ (a≠0 ∨ b≠0 ∨ c≠0) := by
  let e : Rˣ →* (𝓞 K)ˣ := Units.map embed.toMonoidHom
  let U : Fin 3 → Additive (𝓞 K)ˣ :=
    ![Additive.ofMul (e u),Additive.ofMul (e v),Additive.ofMul (e w)]
  have hd : ¬LinearIndependent ℤ U := by
    intro he
    have hh := he.fintype_card_le_finrank
    rw [Fintype.card_fin,rank_units] at hh
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨g 0,g 1,g 2,?_,?_⟩
  · have hu : e u^g 0*(e v^g 1*e w^g 2)=1 := by
      have h := congrArg Additive.toMul hg
      simpa [Fin.sum_univ_succ,U,mul_assoc] using h
    apply Units.ext
    apply embed_injective
    have hh : e (u^g 0*v^g 1*w^g 2)=e 1 := by
      rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow,map_one,mul_assoc,hu]
    exact congrArg Units.val hh
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  exact Or.inr (Or.inr hi)

lemma fifth_eq {z : Rˣ} (h : z^5=1) : z=1 := by
  obtain ⟨σ,hσ⟩ := into_real
  apply Units.ext
  apply hσ
  apply (show Odd (5:ℕ) by decide).strictMono_pow.injective
  change (σ (z:R))^5=(σ ((1:Rˣ):R))^5
  rw [← map_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,map_one,one_pow]

lemma primitive_relation (u v w : Rˣ) :
    ∃ a b c : ℤ, u^a*v^b*w^c=1 ∧ ¬(5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c) := by
  by_contra! h
  have hd (n : ℕ) (a b c : ℤ) (he : u^a*v^b*w^c=1) :
      (5:ℤ)^n ∣ a ∧ (5:ℤ)^n ∣ b ∧ (5:ℤ)^n ∣ c := by
    induction n generalizing a b c with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc⟩⟩ := h a b c he
      rw [ha,hb,hc] at he ⊢
      have eh : (u^a'*v^b'*w^c')^5=1 := by
        rw [← zpow_natCast (u^a'*v^b'*w^c') 5,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,← zpow_mul]
        simpa only [Nat.cast_ofNat,mul_comm 5 a',mul_comm 5 b',mul_comm 5 c'] using he
      obtain ⟨h₁,h₂,h₃⟩ := ih a' b' c' (fifth_eq eh)
      rw [pow_succ']
      exact ⟨mul_dvd_mul_left _ h₁,mul_dvd_mul_left _ h₂,mul_dvd_mul_left _ h₃⟩
  have hzero (d : ℤ) (hh : ∀ n : ℕ, (5:ℤ)^n ∣ d) : d=0 := by
    by_contra hn
    have hi : ∀ n : ℕ, n<5^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ];omega
    have hv := Int.natAbs_dvd_natAbs.mpr (hh d.natAbs)
    rw [Int.natAbs_pow] at hv
    exact (hi _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hv)
  obtain ⟨a,b,c,he,hne⟩ := unit_dependence u v w
  have ha := hzero a fun n => (hd n a b c he).1
  have hb := hzero b fun n => (hd n a b c he).2.1
  have hc := hzero c fun n => (hd n a b c he).2.2
  exact hne.elim (fun h' => h' ha) (fun h' => h'.elim (fun t => t hb) (fun t => t hc))

end GoldQuintic

namespace GoldQuintic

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

lemma cancel_five (n : ℕ) {x : R} (h : 5*(5:R)^n*x=0) : x=0 := by
  obtain ⟨σ,hσ⟩ := into_real
  apply hσ
  have he := congrArg σ h
  rw [map_mul,map_mul,map_pow,map_ofNat,map_zero] at he
  rw [map_zero]
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma linear_relation {U V W : Rˣ} {x y z : R}
    (hu : LinearTerm 1 U x) (hv : LinearTerm 1 V y) {n : ℕ}
    (hw : LinearTerm ((5:R)^n) W z) :
    ∃ a b c : ℤ, ¬(5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c) ∧ (5:R) ∣ a*x+b*y+c*z := by
  obtain ⟨a,b,c,hr,hn⟩ := primitive_relation (U^(5^n:ℕ)) (V^(5^n:ℕ)) W
  obtain ⟨r,h⟩ := ((((hu.lift n).scale a).product ((hv.lift n).scale b)).product (hw.scale c))
  rw [hr,Units.val_one] at h
  have h₀ := cancel_five n (show 5*(5:R)^n*(a*x+b*y+c*z+5*r)=0 by linear_combination -h)
  exact ⟨a,b,c,hn,-r,by linear_combination h₀⟩

end GoldQuintic

namespace GoldQuintic
open Polynomial

lemma mk_int (a : ℤ) : AdjoinRoot.mk f (C a) = (a:R) := by
  rw [AdjoinRoot.mk_C]
  simpa using map_intCast (AdjoinRoot.of f) a

lemma five_coeff (a b c d e : ℤ)
    (h : (5:R) ∣ (a:R)+b*root+c*root^2+d*root^3+e*root^4) :
    5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d ∧ 5 ∣ e := by
  let g : ℤ[X] := C a+C b*X+C c*X^2+C d*X^3+C e*X^4
  have hg : AdjoinRoot.mk f g=(a:R)+b*root+c*root^2+d*root^3+e*root^4 := by
    unfold g
    simp only [map_add,map_mul,map_pow,mk_int,AdjoinRoot.mk_X,root]
  have hd : g.degree<f.degree := by
    rw [degree_eq_natDegree fm.ne_zero,fd]
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt]
    exact lt_of_le_of_lt (show g.natDegree≤4 by unfold g;compute_degree) (by decide)
  rw [← hg] at h
  obtain ⟨r,hr⟩ := h
  have he := congrArg (AdjoinRoot.modByMonicHom fm) hr
  rw [AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff fm).mpr hd,
    show (5:R)*r=(5:ℤ) • r by rw [zsmul_eq_mul];norm_num,map_smul] at he
  have ht (i : ℕ) : 5 ∣ g.coeff i := by
    rw [he,coeff_smul,smul_eq_mul]
    exact dvd_mul_right _ _
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := ht 2
  have h₃ := ht 3
  have h₄ := ht 4
  simp only [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₀ h₁ h₂ h₃ h₄
  norm_num at h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀,h₁,h₂,h₃,h₄⟩


end GoldQuintic

namespace GoldQuintic

abbrev Five := Fin 5 → ℤ

def product (a b : Five) : Five :=
  let w := a 1*b 4+a 2*b 3+a 3*b 2+a 4*b 1
  let x := a 2*b 4+a 3*b 3+a 4*b 2
  let y := a 3*b 4+a 4*b 3
  let z := a 4*b 4
  ![a 0*b 0+w-5*y,
    a 0*b 1+a 1*b 0-5*w+x+25*y-5*z,
    a 0*b 2+a 1*b 1+a 2*b 0-5*x+y+25*z,
    a 0*b 3+a 1*b 2+a 2*b 1+a 3*b 0-5*w+20*y+z,
    a 0*b 4+a 1*b 3+a 2*b 2+a 3*b 1+a 4*b 0-5*x+20*z]

def value (a : Five) : R :=
  (a 0:R)+a 1*root+a 2*root^2+a 3*root^3+a 4*root^4

set_option maxHeartbeats 700000 in
lemma value_product (a b : Five) : value (product a b)=value a*value b := by
  have h₆ : root^6=root-5*root^2-5*root^4 := by linear_combination root*root_five
  have h₇ : root^7= -5+25*root+root^2+20*root^3 := by
    linear_combination (root^2-5)*root_five
  have h₈ : root^8= -5*root+25*root^2+root^3+20*root^4 := by linear_combination root*h₇
  simp [value,product]
  ring_nf
  rw [root_five,h₆,h₇,h₈]
  ring

def pow5 (x : Five) : Five := product x (product (product x x) (product x x))

lemma value_pow5 (x : Five) : value (pow5 x)=value x^5 := by
  simp only [pow5,value_product]
  ring

def ua : Five := ![0,1,0,0,0]
def ub : Five := ![5,0,5,0,1]
def va : Five := ![0,2,-1,1,-1]
def vb : Five := ![4,-7,5,-2,1]
def logU : Five := ![0,-1,0,-1,0]
def logV : Five := ![3,1,2,0,1]
def first : Five := ![1,0,0,0,0]

lemma value_first : value first=1 := by norm_num [value,first,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

lemma units0 : product ua ub=first ∧ product va vb=first := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

def U : Rˣ :=
  ⟨value ua,value ub,by rw [← value_product,units0.1,value_first],
    by rw [mul_comm,← value_product,units0.1,value_first]⟩
def V : Rˣ :=
  ⟨value va,value vb,by rw [← value_product,units0.2,value_first],
    by rw [mul_comm,← value_product,units0.2,value_first]⟩

lemma local_table :
    (∀ i, 25 ∣ pow5 ua i-first i-5*logU i) ∧
    (∀ i, 25 ∣ pow5 va i-first i-5*logV i) := by decide +kernel

lemma value_linear (a b : Five) (ha : ∀ i, 25 ∣ pow5 a i-first i-5*b i)
    (u : Rˣ) (hu : (u:R)=value a) : LinearTerm 1 (u^5) (value b) := by
  choose d hd using ha
  refine ⟨value d,?_⟩
  rw [Units.val_pow_eq_pow_val,hu,← value_pow5]
  have h (i : Fin 5) : (pow5 a i:R)=first i+5*(b i:R)+25*(d i:R) := by
    have hi : pow5 a i=first i+5*b i+25*d i := by have := hd i;omega
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] using congrArg (fun n : ℤ => (n:R)) hi
  have hc := value_first
  unfold value at *
  rw [h,h,h,h,h]
  linear_combination hc

lemma log_u : LinearTerm 1 (U^5) (value logU) := value_linear ua _ local_table.1 U rfl
lemma log_v : LinearTerm 1 (V^5) (value logV) := value_linear va _ local_table.2 V rfl

def betaRoot := root^3+2*root

lemma charpoly : betaRoot^5+10*betaRoot^3-10*betaRoot^2+10*betaRoot-3=0 := by
  unfold betaRoot
  linear_combination (root^10+5*root^8+10*root^6+root^5+15*root^4+15*root^2-5*root+3)*root_five

end GoldQuintic

namespace GoldQuintic

lemma step {a b : ℤ} {n : ℕ} {z : Rˣ}
    (hz : LinearTerm ((5:R)^n) z ((a:R)+b*betaRoot)) : 5 ∣ a ∧ 5 ∣ b := by
  obtain ⟨u,v,w,hneq,hv⟩ := linear_relation log_u log_v hz
  have hh : (5:R) ∣
      ((3*v+w*a:ℤ):R)+(-u+v+2*w*b:ℤ)*root+(2*v:ℤ)*root^2+
        (-u+w*b:ℤ)*root^3+v*root^4 := by
    have hs : (u:R)*value logU+v*value logV+w*((a:R)+b*betaRoot)=
        ((3*v+w*a:ℤ):R)+(-u+v+2*w*b:ℤ)*root+(2*v:ℤ)*root^2+
        (-u+w*b:ℤ)*root^3+v*root^4 := by
      norm_num [value,logU,logV,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,betaRoot]
      ring
    rwa [← hs]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := five_coeff _ _ _ _ _ hh
  have huu : (5:ℤ) ∣ w*b := by
    rw [show 2*w*b=2*(w*b) by ring] at h₁
    omega
  have hw : ¬5 ∣ w := by omega
  have hp : Prime (5:ℤ) := by norm_num
  exact ⟨(hp.dvd_mul.mp (by omega : (5:ℤ) ∣ w*a)).resolve_left hw,
    (hp.dvd_mul.mp huu).resolve_left hw⟩

lemma all_fives {a b : ℤ} {z : Rˣ} (he : (z:R)=1+(a:R)+b*betaRoot)
    (ha : 5 ∣ a) (hb : 5 ∣ b) (n : ℕ) : (5:ℤ)^(n+1) ∣ a ∧ (5:ℤ)^(n+1) ∣ b := by
  induction n with
  | zero => rw [pow_one];exact ⟨ha,hb⟩
  | succ n ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    have ht : LinearTerm ((5:R)^n) z ((u:R)+v*betaRoot) := by
      refine ⟨0,?_⟩
      rw [he,hu,hv,pow_succ' (5:ℤ)]
      push_cast
      ring
    have hh := step ht
    rw [hu,hv,pow_succ (5:ℤ) (n+1)]
    exact ⟨mul_dvd_mul_left _ hh.1,mul_dvd_mul_left _ hh.2⟩

lemma quintic_solution (a b : ℤ) (ha : 5 ∣ a-1) (hb : 5 ∣ b)
    (he : a^5+10*a^3*b^2+10*a^2*b^3+10*a*b^4+3*b^5=1) : b=0 := by
  let x := (a:R)
  let y := (b:R)
  let L := betaRoot
  let z := x+y*L
  let w := x^4-x^3*y*L+x^2*y^2*L^2-x*y^3*L^3+y^4*L^4+
    10*y^2*(x^2-x*y*L+y^2*L^2)+10*y^3*(x-y*L)+10*y^4
  have h : x^5+10*x^3*y^2+10*x^2*y^3+10*x*y^4+3*y^5=1 := by
    simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_one] using
      congrArg (fun n : ℤ => (n:R)) he
  have hz : z*w=1 := by
    unfold z w L
    linear_combination h+y^5*charpoly
  let U₀ : Rˣ := ⟨z,w,hz,by rw [mul_comm,hz]⟩
  have he' : (U₀:R)=1+((a-1:ℤ):R)+b*betaRoot := by
    change (a:R)+b*betaRoot=_
    push_cast
    ring
  by_contra hne
  have hd := Int.natAbs_dvd_natAbs.mpr (all_fives he' ha hb b.natAbs).2
  rw [Int.natAbs_pow] at hd
  have hi : ∀ i : ℕ, i<5^(i+1) := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ];omega
  exact (hi _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd)

theorem fifth_index {g t : ℕ} (hg : ¬5 ∣ g) (he : 4*g^20+5=10*g^10+t^5) : g=1 := by
  obtain ⟨z,hz,ha,hb⟩ := GoldenIndex.extract hg he
  have hf := GoldenIndex.coordinates_five z
  rw [hz] at hf
  have hi := quintic_solution z.re z.im ha hb hf.1.symm
  have hh : 2*((g:ℤ)^10-1)=0 := by simpa [hi] using hf.2
  have h₀ : g^10=1 := by exact_mod_cast (show (g:ℤ)^10=1 by omega)
  apply Nat.pow_left_injective (by decide : (10:ℕ)≠0)
  simpa using h₀

end GoldQuintic

/-! ## The cubic trace at index seven -/
namespace Hept
open Polynomial NumberField NumberField.InfinitePlace

def f : ℤ[X] := X^3+X^2-2*X-1
def p := f.map (Int.castRingHom ℚ)
lemma fm : f.Monic := by unfold f;monicity <;> norm_num
lemma fd : f.natDegree=3 := by unfold f;compute_degree!

lemma irr : Irreducible f := by
  let g : ℤ[X] := X^3+C 7*X^2+C 14*X+C 7
  have hg : taylorEquiv (2:ℤ) f=g := by
    change taylor (2:ℤ) f=g
    rw [taylor_apply]
    unfold f g
    simp only [sub_comp,add_comp,mul_comp,pow_comp,X_comp,ofNat_comp,one_comp,map_ofNat,map_one]
    ring
  rw [← MulEquiv.irreducible_iff (taylorEquiv (2:ℤ)),hg]
  have gm : g.Monic := by unfold g;monicity <;> norm_num
  have gd : g.natDegree=3 := by unfold g;compute_degree!
  have hd : g.degree=(3:ℕ) := by rw [degree_eq_natDegree gm.ne_zero,gd]
  have hp : (Ideal.span {(7:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (7:ℤ)≠0)).mpr (by norm_num)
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

lemma l_eq : l^3+l^2-2*l-1=0 := by
  have h := AdjoinRoot.mk_self (f:=f)
  change AdjoinRoot.mk f (X^3+X^2-2*X-1)=0 at h
  rw [map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,AdjoinRoot.mk_X] at h
  exact h

lemma cubic {A : Type*} [CommRing A] {a : A} (h : a^3+a^2-2*a-1=0) :
    (a^2-2)^3+(a^2-2)^2-2*(a^2-2)-1=0 ∧ (a^2-2)^2-2=1-a-a^2 ∧
    (1-a-a^2)^2-2=a := by
  have h₃ : a^3= -a^2+2*a+1 := by linear_combination h
  have h₄ : a^4=3*a^2-a-1 := by linear_combination (a-1)*h
  have h₆ : a^6=9*a^2-5*a-4 := by
    linear_combination (a^3-a^2+3*a-4)*h
  constructor
  · ring_nf
    rw [h₆,h₄]
    ring
  constructor
  · linear_combination h₄
  linear_combination h₄+2*h₃

def σ : R →+* R := AdjoinRoot.lift (Int.castRingHom _) (l^2-2) (by
    simp only [f,eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_ofNat,eval₂_one]
    exact (cubic l_eq).1)

lemma sig_l : σ l=l^2-2 := AdjoinRoot.lift_root _
lemma sig2_l : σ (σ l)=1-l-l^2 := by rw [sig_l,map_sub,map_pow,map_ofNat,sig_l,(cubic l_eq).2.1]
lemma sig3_l : σ (σ (σ l))=l := by
  rw [sig_l,map_sub,map_pow,map_ofNat,map_sub,map_pow,map_ofNat,sig2_l,(cubic l_eq).2.2]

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

lemma cycle (x : R) : σ (σ (σ x))=x := by
  obtain ⟨a,b,c,rfl⟩ := coordinates x
  simp only [map_add,map_mul,map_pow,map_intCast,sig3_l]

lemma sig_ne_zero {x : R} (hx : x≠0) : σ x≠0 := by
  intro he
  apply hx
  rw [← cycle x,he,map_zero,map_zero]

end Hept

namespace Hept
open Polynomial NumberField NumberField.InfinitePlace

instance p_irred : Fact (Irreducible p) := ⟨
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast fm.isPrimitive).mp irr⟩

abbrev K := AdjoinRoot p
def α : K := AdjoinRoot.root p
lemma alpha_cubic : α^3+α^2-2*α-1=0 := by
  have h := AdjoinRoot.mk_self (f:=p)
  have hf : p=X^3+X^2-2*X-1 := by simp [p,f]
  have ht : AdjoinRoot.mk p (X^3+X^2-2*X-1)=0 := by rw [← hf];exact h
  rw [map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,AdjoinRoot.mk_X] at ht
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

lemma integer_cubic : integerRoot^3+integerRoot^2-2*integerRoot-1=0 := by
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

end Hept

namespace Hept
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

lemma sig_expansion (a b c : ℤ) :
    σ ((a:R)+b*l+c*l^2)=((a-2*b+3*c:ℤ):R)+(-c:ℤ)*l+(b-c:ℤ)*l^2 := by
  have he : (σ l)^2-2=1-l-l^2 := by rw [sig_l,(cubic l_eq).2.1]
  simp only [map_add,map_mul,map_intCast,map_pow]
  push_cast
  linear_combination (b:R)*sig_l+(c:R)*he

lemma fixed_point {x : R} (he : σ x=x) : ∃ a : ℤ, (a:R)=x := by
  obtain ⟨a,b,c,rfl⟩ := coordinates x
  rw [sig_expansion] at he
  have H := coeff_div (-2*b+3*c) (-c-b) (b-2*c) 0 (by
    rw [Int.cast_zero,zero_dvd_iff]
    push_cast at he ⊢
    linear_combination he)
  simp only [zero_dvd_iff] at H
  exact ⟨a,by simp [show b=0 by omega,show c=0 by omega]⟩

lemma norm_exists (x : R) : ∃ n : ℤ, (n:R)=x*σ x*σ (σ x) := by
  apply fixed_point
  rw [map_mul,map_mul,cycle]
  ring

def N (x : R) : ℤ := (norm_exists x).choose

lemma norm_factor (x : R) : (N x:R)=x*σ x*σ (σ x) := (norm_exists x).choose_spec

lemma norm_mul (x y : R) : N (x*y)=N x*N y := by
  apply Int.cast_injective (α:=R)
  simp only [norm_factor,Int.cast_mul,map_mul]
  ring

lemma norm_sig (x : R) : N (σ x)=N x := by
  apply Int.cast_injective (α:=R)
  rw [norm_factor,norm_factor,cycle]
  ring

lemma norm_nonzero {x : R} (h : x≠0) : N x≠0 := by
  intro he
  have hh := norm_factor x
  rw [he,Int.cast_zero] at hh
  exact mul_ne_zero (mul_ne_zero h (sig_ne_zero h)) (sig_ne_zero (sig_ne_zero h)) hh.symm

lemma trace_square (a b c : ℤ) :
    let u := (a:R)+b*l+c*l^2
    3*(u^2+(σ u)^2+(σ (σ u))^2)=
      ((3*a-b+5*c:ℤ):R)^2+14*((b:R)^2-b*c+(c:R)^2) := by
  have h₃ : l^3= -l^2+2*l+1 := by linear_combination l_eq
  have h₄ : l^4=3*l^2-l-1 := by linear_combination (l-1)*l_eq
  dsimp only
  rw [sig_expansion,sig_expansion]
  push_cast
  ring_nf
  rw [h₄,h₃]
  ring

end Hept

namespace Hept

-- Credit: @Antimony67
lemma nearby (a b : ℤ) (hb : b≠0) :
    ∃ k : ℤ, 2*|a-k*b|≤|b| := by
  have hh := Int.emod_add_ediv_mul a b
  have hr := Int.emod_nonneg a hb
  have ht := Int.emod_lt_abs a hb
  by_cases h : 2*(a%b)≤|b|
  · refine ⟨a/b,?_⟩
    rw [show a-a/b*b=a%b by omega,abs_of_nonneg hr]
    exact h
  rcases lt_or_gt_of_ne hb with h₁|h₁
  · rw [abs_of_neg h₁] at h ht ⊢
    refine ⟨a/b-1,?_⟩
    rw [sub_mul,one_mul,abs_of_neg (by omega : a-(a/b*b-b)<0)]
    omega
  rw [abs_of_pos h₁] at h ht ⊢
  refine ⟨a/b+1,?_⟩
  rw [add_mul,one_mul,abs_of_neg (by omega : a-(a/b*b+b)<0)]
  omega

lemma choose_pair {d : ℤ} (hd : 0<d) (b c : ℤ) :
    ∃ B C : ℤ, d ∣ b-B ∧ d ∣ c-C ∧ 3*|B|≤2*d ∧ 3*|C|≤2*d ∧ 3*|B-C|≤2*d := by
  have hb := Int.emod_nonneg b hd.ne'
  have hc := Int.emod_nonneg c hd.ne'
  have hb' := Int.emod_lt_of_pos b hd
  have hc' := Int.emod_lt_of_pos c hd
  have hh (n : ℤ) : d ∣ n-n%d := ⟨n/d,by
    have h := Int.emod_add_ediv_mul n d
    rw [mul_comm]
    omega⟩
  have ht (n : ℤ) : d ∣ n-(n%d-d) := by
    rw [show n-(n%d-d)=n-n%d+d by ring]
    exact dvd_add (hh n) (dvd_refl d)
  have bound (x : ℤ) (hl : -(2*d)≤3*x) (hr : 3*x≤2*d) : 3*|x|≤2*d := by
    rw [show (3:ℤ)*|x|=|3*x| by rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)],abs_le]
    exact ⟨hl,hr⟩
  by_cases h₀ : 3*(b%d)≤2*d ∧ 3*(c%d)≤2*d
  · exact ⟨b%d,c%d,hh b,hh c,by apply bound <;> omega,by apply bound <;> omega,by apply bound <;> omega⟩
  by_cases h₁ : d≤3*(b%d) ∧ d≤3*(c%d)
  · exact ⟨b%d-d,c%d-d,ht b,ht c,by apply bound <;> omega,by apply bound <;> omega,by apply bound <;> omega⟩
  rcases le_total (3*(b%d)) (3*(c%d)) with h|h
  · exact ⟨b%d,c%d-d,hh b,ht c,by apply bound <;> omega,by apply bound <;> omega,by apply bound <;> omega⟩
  exact ⟨b%d-d,c%d,ht b,hh c,by apply bound <;> omega,by apply bound <;> omega,by apply bound <;> omega⟩

lemma hexagon {d b c : ℤ} (hb : 3*|b|≤2*d) (hc : 3*|c|≤2*d)
    (hd : 3*|b-c|≤2*d) : 9*(b^2-b*c+c^2)≤4*d^2 := by
  have h (x : ℤ) (hx : 3*|x|≤2*d) : 9*x^2≤4*d^2 := by
    have hw := mul_self_le_mul_self (by positivity) hx
    rw [← sq,← sq,mul_pow,sq_abs] at hw
    linarith
  rcases le_total b 0 with h₁|h₁ <;> rcases le_total c 0 with h₂|h₂
  · rcases le_total b c with h₃|h₃
    · nlinarith only [h b hb,mul_nonneg_of_nonpos_of_nonpos h₂ (sub_nonpos.mpr h₃)]
    nlinarith only [h c hc,mul_nonneg_of_nonpos_of_nonpos h₁ (sub_nonpos.mpr h₃)]
  · nlinarith only [h (b-c) hd,mul_nonpos_of_nonpos_of_nonneg h₁ h₂]
  · nlinarith only [h (b-c) hd,mul_nonpos_of_nonneg_of_nonpos h₁ h₂]
  rcases le_total b c with h₃|h₃
  · nlinarith only [h c hc,mul_nonneg h₁ (sub_nonneg.mpr h₃)]
  nlinarith only [h b hb,mul_nonneg h₂ (sub_nonneg.mpr h₃)]

lemma cubic_mean (x y z : ℝ) : 27*(x*y*z)^2≤(x^2+y^2+z^2)^3 := by
  have h₀ : 0≤(x^2+y^2-2*z^2)^2*(4*(x^2+y^2)+z^2) := by positivity
  have h₁ : 0≤27*z^2*(x^2-y^2)^2 := by positivity
  linarith only [h₀,h₁]

lemma norm_box {a b c n : ℤ} (hn : n≠0) (ha : 2*|3*a-b+5*c|≤3*|n|)
    (hb : 3*|b|≤2*|n|) (hc : 3*|c|≤2*|n|) (hd : 3*|b-c|≤2*|n|) :
    |N ((a:R)+b*l+c*l^2)| < |n|^3 := by
  let u : R := (a:R)+b*l+c*l^2
  obtain ⟨φ,_⟩ := into_real
  have h₀ : (N u:ℝ)=φ u * φ (σ u) * φ (σ (σ u)) := by
    simpa only [map_intCast,map_mul] using congrArg φ (norm_factor u)
  have h₁ : 3*((φ u)^2+(φ (σ u))^2+(φ (σ (σ u)))^2)=
      ((3*a-b+5*c:ℤ):ℝ)^2+14*((b:ℝ)^2-b*c+(c:ℝ)^2) := by
    have h := trace_square a b c
    dsimp only at h
    simpa only [u,map_mul,map_pow,map_add,map_intCast,map_ofNat,map_sub] using congrArg φ h
  have h₂ := mul_self_le_mul_self (by positivity) ha
  rw [← sq,← sq,mul_pow,mul_pow,sq_abs,sq_abs] at h₂
  have h₃ : (3*a-b+5*c)^2+14*(b^2-b*c+c^2)<9*n^2 := by
    have hu := hexagon hb hc hd
    rw [sq_abs] at hu
    linarith only [hu,h₂,sq_pos_of_ne_zero hn]
  have h₄ : (φ u)^2+(φ (σ u))^2+(φ (σ (σ u)))^2<3*(n:ℝ)^2 := by
    have h : ((3*a-b+5*c:ℤ):ℝ)^2+14*((b:ℝ)^2-b*c+(c:ℝ)^2)<9*(n:ℝ)^2 := by
      exact_mod_cast h₃
    linarith only [h,h₁]
  have h₅ := cubic_mean (φ u) (φ (σ u)) (φ (σ (σ u)))
  rw [← h₀] at h₅
  have h₆ : |(N u:ℝ)| < |(n:ℝ)|^3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs,← pow_mul,show 3*2=2*3 by decide,pow_mul,sq_abs]
    linarith only [h₅,pow_lt_pow_left₀ h₄ (by positivity) (by decide : (3:ℕ)≠0)]
  change |N u| < |n|^3
  exact_mod_cast h₆

end Hept

namespace Hept

lemma round (r : R) {n : ℤ} (hn : n≠0) :
    ∃ q : R, |N (r-q*n)| < |n|^3 := by
  obtain ⟨a,b,c,rfl⟩ := coordinates r
  obtain ⟨B,C,hB,hC,hb,hc,hd⟩ := choose_pair (abs_pos.mpr hn) b c
  obtain ⟨v,hv⟩ := (abs_dvd _ _).mp hB
  obtain ⟨w,hw⟩ := (abs_dvd _ _).mp hC
  obtain ⟨u,hu⟩ := nearby (3*a-B+5*C) (3*n) (by exact mul_ne_zero (by decide) hn)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at hu
  have ha : 2*|3*(a-u*n)-B+5*C|≤3*|n| := by
    rw [show 3*(a-u*n)-B+5*C=3*a-B+5*C-u*(3*n) by ring]
    exact hu
  refine ⟨(u:R)+v*l+w*l^2,?_⟩
  have he : (a:R)+b*l+c*l^2-((u:R)+v*l+w*l^2)*n=
      ((a-u*n:ℤ):R)+B*l+C*l^2 := by
    rw [show b=B+n*v by omega,show c=C+n*w by omega]
    push_cast
    ring
  rw [he]
  exact norm_box hn ha hb hc hd

lemma division (x y : R) (hy : y≠0) :
    ∃ q : R, (N (x-q*y)).natAbs<(N y).natAbs := by
  have hn := norm_nonzero hy
  obtain ⟨q,hq⟩ := round (x*σ y*σ (σ y)) hn
  rw [norm_factor,show x*σ y*σ (σ y)-q*(y*σ y*σ (σ y))=(x-q*y)*σ y*σ (σ y) by ring,
    norm_mul,norm_mul,norm_sig,norm_sig,norm_sig,abs_mul,abs_mul] at hq
  rw [mul_assoc,← sq,show |N y|^3=|N y| * |N y|^2 by ring] at hq
  have hh := lt_of_mul_lt_mul_right hq (sq_nonneg _)
  exact ⟨q,by rw [← Nat.cast_lt (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs];exact hh⟩

lemma bezout (x y : R) (hx : x≠0) :
    ∃ d : R, d≠0 ∧ d ∣ x ∧ d ∣ y ∧ ∃ a b : R, d=a*x+b*y := by
  classical
  let P := fun n : ℕ => ∃ a b : R, a*x+b*y≠0 ∧ (N (a*x+b*y)).natAbs=n
  have hn : ∃ n, P n := ⟨(N x).natAbs,1,0,by simpa using hx,by simp⟩
  obtain ⟨a,b,h₀,hmin⟩ := Nat.find_spec hn
  let d := a*x+b*y
  have good (c t : R) : d ∣ c*x+t*y := by
    obtain ⟨q,hq⟩ := division (c*x+t*y) d h₀
    have hz : c*x+t*y-q*d=0 := by
      by_contra he
      have hh : Nat.find hn≤(N (c*x+t*y-q*d)).natAbs := by
        apply Nat.find_min' hn
        refine ⟨c-q*a,t-q*b,?_⟩
        rw [show (c-q*a)*x+(t-q*b)*y=c*x+t*y-q*d by unfold d;ring]
        exact ⟨he,rfl⟩
      exact hq.not_ge ((le_of_eq hmin).trans hh)
    exact ⟨q,by rw [mul_comm d q];exact sub_eq_zero.mp hz⟩
  exact ⟨d,h₀,by simpa using good 1 0,by simpa using good 0 1,a,b,rfl⟩

lemma fifth_factor {x y z : R} (hx : x≠0) (hy : y≠0)
    (hc : IsCoprime x y) (he : x*y=z^5) :
    ∃ d u : R, IsUnit u ∧ x=d^5*u := by
  obtain ⟨d,hd,⟨h,hh⟩,⟨k,hk⟩,a,b,ha⟩ := bezout x z hx
  have hco : IsCoprime h k := by
    refine ⟨a,b,mul_left_cancel₀ hd ?_⟩
    rw [hh,hk] at ha
    linear_combination -ha
  have hp : IsCoprime d y := hc.of_isCoprime_of_dvd_left ⟨_,hh⟩
  have h₁ : d^5 ∣ x := hp.pow_left.dvd_of_dvd_mul_right (by rw [he,hk,mul_pow];exact dvd_mul_right _ _)
  have h₂ : k^5 ∣ y := by
    apply (hco.symm.pow_left).dvd_of_dvd_mul_left (y:=h)
    rw [hh,hk,mul_pow] at he
    refine ⟨d^4,mul_left_cancel₀ hd ?_⟩
    linear_combination he
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  have hz : z≠0 := by intro hz;rw [hz,zero_pow (by decide : (5:ℕ)≠0)] at he;exact mul_ne_zero hx hy he
  refine ⟨d,u,?_,hu⟩
  have huv : u*v=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hz)
    rw [hu,hv] at he
    rw [hk,mul_pow] at he ⊢
    linear_combination he
  exact isUnit_iff_exists_inv.mpr ⟨v,huv⟩

end Hept

namespace Hept

lemma symmetrics :
    l+σ l+σ (σ l)= -1 ∧
    l*σ l+(l+σ l)*σ (σ l)= -2 ∧
    l*σ l*σ (σ l)=1 := by
  rw [sig2_l,sig_l]
  refine ⟨by ring,?_,?_⟩
  · linear_combination (-l)*l_eq
  linear_combination (1-l^2)*l_eq

lemma twisted_norm (z : ℤ) :
    ((z:R)+l)*(σ ((z:R)+l)*σ (σ ((z:R)+l)))=(z:R)^3-z^2-2*z+1 := by
  simp only [map_add,map_intCast]
  linear_combination (z:R)^2*symmetrics.1+(z:R)*symmetrics.2.1+symmetrics.2.2

lemma difference : (σ l-l) ∣ (7:R) := by
  refine ⟨2*l^2-l-6,?_⟩
  rw [sig_l]
  linear_combination (5-2*l)*l_eq

lemma conjugate_coprime {z : ℤ} (h : IsCoprime ((z:R)+l) 7) :
    IsCoprime ((z:R)+l) (σ ((z:R)+l)*σ (σ ((z:R)+l))) := by
  let y := (z:R)+l
  have hc : IsCoprime y (σ y) := by
    have h₀ := h.of_isCoprime_of_dvd_right difference
    have hh := h₀.add_mul_left_right 1
    rw [mul_one,show σ l-l+((z:R)+l)=σ ((z:R)+l) by rw [map_add,map_intCast];ring] at hh
    exact hh
  have h₂ : IsCoprime y (σ (σ y)) := by
    have ht := (hc.map σ).map σ
    rw [cycle] at ht
    exact ht.symm
  exact hc.mul_right h₂

lemma seven_free {g t : ℕ} (hg : ¬7 ∣ g)
    (he : (t:ℤ)^5=8*(g:ℤ)^30-28*(g:ℤ)^20+28*(g:ℤ)^10-7) : ¬7 ∣ t := by
  intro ht
  have h : (7:ℤ) ∣ (t:ℤ)^5 := dvd_pow (by exact_mod_cast ht) (by decide : 5≠0)
  have hp : (7:ℤ) ∣ 8*(g:ℤ)^30 := by omega
  have hd : 7 ∣ 8*g^30 := by exact_mod_cast hp
  have h₇ : Nat.Prime 7 := by decide
  exact hg (h₇.dvd_of_dvd_pow ((h₇.dvd_mul.mp hd).resolve_left (by decide)))

lemma extract {g t : ℕ} (hg : ¬7 ∣ g)
    (he : (t:ℤ)^5=8*(g:ℤ)^30-28*(g:ℤ)^20+28*(g:ℤ)^10-7) :
    ∃ d : R, ∃ ε : Rˣ, 2*((g:R)^10-1)+l=d^5*(ε:R) := by
  have ht := seven_free hg he
  let z := 2*((g:ℤ)^10-1)
  let y := (z:R)+l
  have h : y*(σ y*σ (σ y))=(t:R)^5 := by
    rw [show y=(z:R)+l from rfl,twisted_norm]
    have he' := congrArg (fun v : ℤ => (v:R)) he
    simp only [Int.cast_pow,Int.cast_add,Int.cast_natCast,Int.cast_sub,
      Int.cast_ofNat,Int.cast_mul] at he'
    unfold z
    push_cast
    linear_combination -he'
  have hnt : (t:R)^5≠0 := by
    have ht' : t≠0 := fun ht' => ht (ht' ▸ dvd_zero _)
    exact pow_ne_zero _ (by exact_mod_cast ht')
  have h₀ : IsCoprime (t:R) 7 := by
    have ht' := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr ht).symm.isCoprime
    simpa using ht'.map (Int.castRingHom R)
  have h₅ : IsCoprime ((t:R)^5) 7 := h₀.pow_left
  have hy : IsCoprime y 7 := h₅.of_isCoprime_of_dvd_left ⟨_,h.symm⟩
  have hny : y≠0 := by intro hh;rw [hh,zero_mul] at h;exact hnt h.symm
  obtain ⟨d,u,hu,heq⟩ := fifth_factor hny
    (mul_ne_zero (sig_ne_zero hny) (sig_ne_zero (sig_ne_zero hny))) (conjugate_coprime hy) h
  refine ⟨d,hu.unit,?_⟩
  change 2*((g:R)^10-1)+l=d^5*u
  rw [← heq]
  unfold y z
  push_cast
  rfl

end Hept

namespace Hept

open NumberField

/-- We need one primitive relation, without a basis or regulator of the order. -/
lemma unit_dependence (u v w : Rˣ) :
    ∃ a b c : ℤ, u^a*v^b*w^c=1 ∧ (a≠0 ∨ b≠0 ∨ c≠0) := by
  let e : Rˣ →* (𝓞 K)ˣ := Units.map embed.toMonoidHom
  let U : Fin 3 → Additive (𝓞 K)ˣ :=
    ![Additive.ofMul (e u),Additive.ofMul (e v),Additive.ofMul (e w)]
  have hd : ¬LinearIndependent ℤ U := by
    intro he
    have hh := he.fintype_card_le_finrank
    rw [Fintype.card_fin] at hh
    have := rank_units
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨g 0,g 1,g 2,?_,?_⟩
  · have hu : e u^g 0*(e v^g 1*e w^g 2)=1 := by
      have h := congrArg Additive.toMul hg
      simpa [Fin.sum_univ_succ,U,mul_assoc] using h
    apply Units.ext
    apply embed_injective
    have hh : e (u^g 0*v^g 1*w^g 2)=e 1 := by
      rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow,map_one,mul_assoc,hu]
    exact congrArg Units.val hh
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  exact Or.inr (Or.inr hi)

lemma fifth_eq {z : Rˣ} (h : z^5=1) : z=1 := by
  obtain ⟨σ,hσ⟩ := into_real
  apply Units.ext
  apply hσ
  apply (show Odd (5:ℕ) by decide).strictMono_pow.injective
  change (σ (z:R))^5=(σ ((1:Rˣ):R))^5
  rw [← map_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,map_one,one_pow]

lemma primitive_relation (u v w : Rˣ) :
    ∃ a b c : ℤ, u^a*v^b*w^c=1 ∧ ¬(5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c) := by
  by_contra! h
  have hd (n : ℕ) (a b c : ℤ) (he : u^a*v^b*w^c=1) :
      (5:ℤ)^n ∣ a ∧ (5:ℤ)^n ∣ b ∧ (5:ℤ)^n ∣ c := by
    induction n generalizing a b c with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc⟩⟩ := h a b c he
      rw [ha,hb,hc] at he ⊢
      have eh : (u^a'*v^b'*w^c')^5=1 := by
        rw [← zpow_natCast (u^a'*v^b'*w^c') 5,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,← zpow_mul]
        simpa only [Nat.cast_ofNat,mul_comm 5 a',mul_comm 5 b',mul_comm 5 c'] using he
      obtain ⟨h₁,h₂,h₃⟩ := ih a' b' c' (fifth_eq eh)
      rw [pow_succ']
      exact ⟨mul_dvd_mul_left _ h₁,mul_dvd_mul_left _ h₂,mul_dvd_mul_left _ h₃⟩
  have hzero (d : ℤ) (hh : ∀ n : ℕ, (5:ℤ)^n ∣ d) : d=0 := by
    by_contra hn
    have hi : ∀ n : ℕ, n<5^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ];omega
    have hv := Int.natAbs_dvd_natAbs.mpr (hh d.natAbs)
    rw [Int.natAbs_pow] at hv
    exact (hi _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hv)
  obtain ⟨a,b,c,he,hne⟩ := unit_dependence u v w
  have ha := hzero a fun n => (hd n a b c he).1
  have hb := hzero b fun n => (hd n a b c he).2.1
  have hc := hzero c fun n => (hd n a b c he).2.2
  exact hne.elim (fun h' => h' ha) (fun h' => h'.elim (fun t => t hb) (fun t => t hc))

end Hept

namespace Hept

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

lemma cancel_five (n : ℕ) {x : R} (h : 5*(5:R)^n*x=0) : x=0 := by
  obtain ⟨σ,hσ⟩ := into_real
  apply hσ
  have he := congrArg σ h
  rw [map_mul,map_mul,map_pow,map_ofNat,map_zero] at he
  rw [map_zero]
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

end Hept

namespace Hept

def U : Rˣ :=
  ⟨l,σ l*σ (σ l),by rw [← mul_assoc];exact symmetrics.2.2,
    by rw [mul_comm,← mul_assoc];exact symmetrics.2.2⟩
def V : Rˣ := Units.map σ.toMonoidHom U
def C : R := -l^2
def D : R := -(σ l)^2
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

lemma l_five : l^5=σ l*(1+5*C) := by
  rw [sig_l]
  unfold C
  linear_combination (l^2+4*l-2)*l_eq

lemma log_U : LinearTerm 1 (twist U) C := by
  rw [linear_iff]
  change (25:R) ∣ l^5-σ l*(1+5*C)
  rw [l_five,sub_self]
  exact dvd_zero _

lemma log_V : LinearTerm 1 (twist V) D := by
  rw [linear_iff]
  change (25:R) ∣ (σ l)^5-σ (σ l)*(1+5*D)
  have h := congrArg σ l_five
  unfold C at h
  rw [map_pow,map_mul,map_add,map_mul,map_one,map_ofNat,map_neg,map_pow] at h
  unfold D
  rw [h,sub_self]
  exact dvd_zero _

lemma log_indep (a b : ℤ) (h : (5:R) ∣ a*C+b*D) : 5 ∣ a ∧ 5 ∣ b := by
  have hd : D= -3+l+l^2 := by
    unfold D
    have he : (σ l)^2-2=1-l-l^2 := by rw [sig_l,(cubic l_eq).2.1]
    linear_combination -he
  have hp := coeff_div (-3*b) b (b-a) 5 (by
    rw [show ((5:ℤ):R)=5 by norm_num]
    have he : ((-3*b:ℤ):R)+b*l+(b-a:ℤ)*l^2=a*C+b*D := by
      rw [hd]
      unfold C
      push_cast
      ring
    rwa [he])
  omega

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

lemma log_zero {u : Rˣ} (hu : LinearTerm 1 (twist u) 0) : ∃ w : Rˣ, u=w^5 := by
  obtain ⟨a,b,c,hr,hn⟩ := primitive_relation U V u
  have ht := (((log_U.scale a).product (log_V.scale b)).product (hu.scale c))
  have he := congrArg twist hr
  rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow,map_one] at he
  obtain ⟨r,h⟩ := ht
  rw [he,Units.val_one,mul_zero,add_zero] at h
  have hl := cancel_five 0 (show 5*(5:R)^0*(a*C+b*D+5*r)=0 by linear_combination -h)
  obtain ⟨ha,hb⟩ := log_indep a b ⟨-r,by linear_combination hl⟩
  have hc : ¬5 ∣ c := fun h => hn ⟨ha,hb,h⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  apply fifth_of_power (k:=(U^i*V^j)⁻¹) hc
  rw [inv_pow]
  apply eq_inv_of_mul_eq_one_right
  rw [mul_pow,← zpow_natCast (U^i) 5,← zpow_natCast (V^j) 5,← zpow_mul,← zpow_mul,
    Nat.cast_ofNat,mul_comm i,mul_comm j,← hi,← hj]
  exact hr

end Hept

namespace Hept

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
  obtain ⟨a,b,c,rfl⟩ := coordinates x
  have h : 5 ∣ l^5-σ l := ⟨σ l*C,by rw [l_five];ring⟩
  rw [sq]
  exact frob_add (frob_add (frob_int a) (frob_mul (frob_int b) h)) (frob_mul (frob_int c) (frob_mul h h))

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
  have h₁ : IsCoprime (25:R) (σ (d^5)) := by simpa only [map_ofNat] using h₀.map σ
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

end Hept

namespace Hept

lemma check_l : Good l C := (linear_iff U C).mp log_U
lemma check_shift : Good (l-2) (4*C+3*D) := by
  have h₃ : l^3= -l^2+2*l+1 := by linear_combination l_eq
  have h₄ : l^4=3*l^2-l-1 := by linear_combination (l-1)*l_eq
  have h₅ : l^5=3+5*l-4*l^2 := by linear_combination (l^2-l+3)*l_eq
  have hd : D= -3+l+l^2 := by
    unfold D
    have he : (σ l)^2-2=1-l-l^2 := by rw [sig_l,(cubic l_eq).2.1]
    linear_combination -he
  refine ⟨-7+8*l-4*l^2,?_⟩
  rw [map_sub,map_ofNat,sig_l,hd]
  unfold C
  ring_nf
  rw [h₅,h₄,h₃]
  ring

lemma at_shift : IsCoprime (25:R) (l-2) := by
  have h : (l-2)*(l^2+3*l+4)= -7 := by linear_combination l_eq
  exact ⟨2,7*(l^2+3*l+4),by linear_combination 7*h⟩

lemma move_coprime {x y : R} (h : IsCoprime 25 y) (hd : 25 ∣ x-y) : IsCoprime 25 x := by
  obtain ⟨a,ha⟩ := hd
  rw [show x=y+25*a by linear_combination ha]
  exact h.add_mul_left_right a

def Pass (x a : ZMod 41) : Prop :=
  (2*(x^10-1)+a)^8=0 ∨ (2*(x^10-1)+a)^8=(a^4*(a^2-2)^3)^8

lemma passes {g : ℕ} {w : R}
    (h : 2*((g:R)^10-1)+l=l^4*(σ l)^3*w^5) (a : ZMod 41) (ha : a^3+a^2-2*a-1=0) :
    Pass g a := by
  let φ : R →+* ZMod 41 := AdjoinRoot.lift (Int.castRingHom (ZMod 41)) a
    (by simp only [f,Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_mul,
      Polynomial.eval₂_X,Polynomial.eval₂_ofNat,Polynomial.eval₂_pow,Polynomial.eval₂_one];exact ha)
  have hl : φ l=a := AdjoinRoot.lift_root _
  rw [sig_l] at h
  have he := congrArg φ h
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_natCast,map_one,hl] at he
  unfold Pass
  rw [he,mul_pow,← pow_mul]
  by_cases hz : φ w=0
  · left
    rw [hz,zero_pow (by decide : 5*8≠0),mul_zero]
  haveI : Fact (Nat.Prime 41) := ⟨by decide⟩
  right
  rw [show 5*8=41-1 by decide,ZMod.pow_card_sub_one_eq_one hz,mul_one]

set_option maxHeartbeats 950000 in
lemma no_shift {g : ℕ} {w : R} (h : 2*((g:R)^10-1)+l=l^4*(σ l)^3*w^5) : False := by
  have ht : ∀ x : ZMod 41, ¬ ((2*(x^10-1)+(-4))^8=0 ∨
      (2*(x^10-1)+(-4))^8=((-4)^4*((-4)^2-2)^3)^8) ∨
      ¬ ((2*(x^10-1)+14)^8=0 ∨ (2*(x^10-1)+14)^8=(14^4*(14^2-2)^3)^8) := by decide +kernel
  exact (ht g).elim (fun he => he (passes h (-4) (by decide))) (fun he => he (passes h 14 (by decide)))

lemma power_class {g t : ℕ} (hg : ¬7 ∣ g)
    (he : (t:ℤ)^5=8*(g:ℤ)^30-28*(g:ℤ)^20+28*(g:ℤ)^10-7)
    (hmod : (g:ℤ)^10%25=0 ∨ (g:ℤ)^10%25=1) :
    (25:R) ∣ 2*((g:R)^10-1) ∧ ∃ w : R, 2*((g:R)^10-1)+l=l*w^5 := by
  obtain ⟨d,u,hu⟩ := extract hg he
  rcases hmod with h|h
  · have hd : (25:R) ∣ (2*((g:R)^10-1)+l)-(l-2) := by
      obtain ⟨a,ha⟩ : (25:ℤ) ∣ (g:ℤ)^10 := by omega
      have h' := congrArg (fun m : ℤ => (m:R)) ha
      push_cast at h'
      exact ⟨2*a,by linear_combination 2*h'⟩
    have hv : LinearTerm 1 (twist (U^4*V^3)) (4*C+3*D) := by
      rw [map_mul,map_pow,map_pow]
      simpa only [zpow_ofNat,Int.cast_ofNat] using (log_U.scale 4).product (log_V.scale 3)
    obtain ⟨w,hw⟩ := decompose (transfer check_shift hd) hu (move_coprime at_shift hd) hv
    rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at hw
    exact (no_shift (g:=g) (w:=w) hw).elim
  have hd : (25:R) ∣ 2*((g:R)^10-1) := by
    obtain ⟨a,ha⟩ : (25:ℤ) ∣ (g:ℤ)^10-1 := by omega
    have h' := congrArg (fun m : ℤ => (m:R)) ha
    push_cast at h'
    exact ⟨2*a,by linear_combination 2*h'⟩
  have hd' : (25:R) ∣ 2*((g:R)^10-1)+l-l := by rwa [add_sub_cancel_right]
  have hc : IsCoprime (25:R) l := ⟨0,↑(U⁻¹),by rw [zero_mul,zero_add];exact U.inv_val⟩
  exact ⟨hd,decompose (transfer check_l hd') hu (move_coprime hc hd') log_U⟩

end Hept

namespace Hept
open Polynomial NumberField

def ρ : R := (↑(V*U⁻¹) : R)
lemma rho_mul : ρ*l=σ l := by
  change (↑(V*U⁻¹) : R)*(U:R)=(V:R)
  rw [Units.val_mul,mul_assoc,Units.inv_mul,mul_one]

lemma rho_not_fifth (x : R) : x^5≠ρ := by
  intro he
  have h : (25:R) ∣ ρ^5-σ ρ := by rw [← he];exact fifth_good _
  have hl : LinearTerm 1 (twist (V*U⁻¹)) 0 := by
    rw [linear_iff,mul_zero,add_zero,mul_one]
    exact h
  have hd := log_V.product log_U.inverse
  rw [map_mul,map_inv] at hl
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hd
  have hh : 5 ∣ D-C := by
    refine ⟨a-b,?_⟩
    apply mul_left_cancel₀ (by norm_num : (5:R)≠0)
    linear_combination ha-hb
  have h₀ : (5:R) ∣ ((-1:ℤ):R)*C+((1:ℤ):R)*D := by
    convert hh using 1
    push_cast
    ring
  have := log_indep (-1) 1 h₀
  omega

def ι : R →+* K := (algebraMap (𝓞 K) K).comp embed
lemma i_inj : Function.Injective ι := RingOfIntegers.coe_injective.comp embed_injective
lemma i_l : ι l=α := by rw [ι,RingHom.comp_apply,embed_l];rfl

def Ratio (x : K) := ∃ a b : R, b≠0 ∧ x*ι b=ι a

lemma Ratio.of (a : R) : Ratio (ι a) := ⟨a,1,one_ne_zero,by rw [map_one,mul_one]⟩

lemma Ratio.add {x y : K} (hx : Ratio x) (hy : Ratio y) : Ratio (x+y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨u,v,hv,hu⟩ := hy
  refine ⟨a*v+u*b,b*v,mul_ne_zero hb hv,?_⟩
  rw [map_add,map_mul,map_mul,map_mul]
  linear_combination ι v*ha+ι b*hu

lemma Ratio.mul {x y : K} (hx : Ratio x) (hy : Ratio y) : Ratio (x*y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨u,v,hv,hu⟩ := hy
  refine ⟨a*u,b*v,mul_ne_zero hb hv,?_⟩
  rw [map_mul,map_mul,← ha,← hu]
  ring

lemma every_ratio (x : K) : Ratio x := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add];exact hg.add hh
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
    apply Ratio.mul
    · refine ⟨c.num,c.den,by exact_mod_cast c.den_ne_zero,?_⟩
      rw [map_natCast,map_intCast]
      have he := congrArg (AdjoinRoot.of p) (Rat.num_div_den c)
      rw [map_div₀,map_intCast,map_natCast] at he
      rw [← he,div_mul_cancel₀ _ (by exact_mod_cast c.den_ne_zero)]
    change Ratio (α^n)
    rw [← i_l,← map_pow]
    exact Ratio.of _

lemma fifth_fraction (z : K) : z^5≠ι ρ := by
  intro h
  obtain ⟨a,b,hb,ha⟩ := every_ratio z
  have hz : z≠0 := by
    intro he
    have hh : ρ=0 := i_inj (by rw [← h,he,zero_pow (by decide : 5≠0),map_zero])
    exact (V*U⁻¹).ne_zero hh
  have hna : a≠0 := by
    intro he
    rw [he,map_zero] at ha
    exact (mul_ne_zero hz ((map_ne_zero_iff _ i_inj).mpr hb)) ha
  obtain ⟨d,hd,⟨u,hu⟩,⟨v,hv⟩,r,s,hs⟩ := bezout a b hna
  have hco : IsCoprime u v := by
    rw [hu,hv] at hs
    exact ⟨r,s,mul_left_cancel₀ hd (by linear_combination -hs)⟩
  have he : u^5=ρ*v^5 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hd)
    rw [← mul_pow,mul_left_comm,← mul_pow,← hu,← hv]
    apply i_inj
    rw [map_pow,map_mul,map_pow,← ha,mul_pow,h]
  have hunit : IsUnit v := by
    have hvu : v ∣ u^5 := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_pow_self v (by decide : (5:ℕ)≠0)) _
    exact (hco.symm.pow_right.isUnit_of_dvd hvu)
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hunit
  exact rho_not_fifth (u*w) (by rw [mul_pow,he,mul_assoc,← mul_pow,hw,one_pow,mul_one])

end Hept

namespace Hept
open Polynomial NumberField NumberField.InfinitePlace

def tPoly : R[X] := X^5-Polynomial.C ρ
def kPoly : K[X] := X^5-Polynomial.C (ι ρ)
lemma t_monic : tPoly.Monic := monic_X_pow_sub_C _ (by decide : (5:ℕ)≠0)
lemma k_monic : kPoly.Monic := monic_X_pow_sub_C _ (by decide : (5:ℕ)≠0)
instance k_irr : Fact (Irreducible kPoly) :=
  ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 5) fifth_fraction⟩

abbrev S := AdjoinRoot tPoly
abbrev L := AdjoinRoot kPoly
def j : R →+* S := AdjoinRoot.of tPoly
def w : S := AdjoinRoot.root tPoly
def τ : L := AdjoinRoot.root kPoly

lemma w_five : w^5=j ρ := by
  have h := AdjoinRoot.mk_self (f:=tPoly)
  change AdjoinRoot.mk tPoly (X^5-Polynomial.C ρ)=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,sub_eq_zero] at h
  exact h

lemma tau_five : τ^5=AdjoinRoot.of kPoly (ι ρ) := by
  have h := AdjoinRoot.mk_self (f:=kPoly)
  change AdjoinRoot.mk kPoly (X^5-Polynomial.C (ι ρ))=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,sub_eq_zero] at h
  exact h

instance Lfield : NumberField L := by
  letI : Module.Finite K L := k_monic.finite_adjoinRoot
  exact NumberField.of_module_finite K L

lemma degree_L : Module.finrank ℚ L=15 := by
  have hf : Module.finrank K L=5 := by
    rw [(AdjoinRoot.powerBasis k_irr.out.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  rw [← Module.finrank_mul_finrank ℚ K L,degree,hf]

lemma extension_unique (φ ψ : L →+* ℝ)
    (h : φ.comp (AdjoinRoot.of kPoly)=ψ.comp (AdjoinRoot.of kPoly)) : φ=ψ := by
  apply AdjoinRoot.ringHom_ext h
  apply (show Odd (5:ℕ) by decide).strictMono_pow.injective
  change (φ τ)^5=(ψ τ)^5
  rw [← map_pow,← map_pow,tau_five]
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
def τ₀ : 𝓞 L := ⟨τ,by
  change IsIntegral ℤ τ
  apply IsIntegral.of_pow (n:=5) (by decide)
  rw [tau_five,← i₂_apply]
  exact (ι₂ ρ).property⟩
lemma tau₀_five : τ₀^5=ι₂ ρ := by
  apply RingOfIntegers.ext
  rw [i₂_apply]
  simp only [RingOfIntegers.coe_eq_algebraMap,map_pow]
  exact tau_five

def place : S →+* 𝓞 L :=
  AdjoinRoot.lift ι₂ τ₀ (by rw [tPoly,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,tau₀_five,sub_self])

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

end Hept

namespace Hept

lemma rho_ne_one : ρ≠1 := by
  intro h
  exact rho_not_fifth 1 (by rw [one_pow,h])

lemma sigma_diff (x : R) : (1-ρ) ∣ x-σ x := by
  obtain ⟨a,b,c,rfl⟩ := coordinates x
  refine ⟨l*(b+c*(l+σ l)),?_⟩
  simp only [map_add,map_mul,map_pow,map_intCast]
  linear_combination ((b:R)+c*(l+σ l))*rho_mul

lemma one_ne : 1-w^5≠0 := by
  rw [w_five,← map_one j]
  exact sub_ne_zero.mpr (fun h => rho_ne_one (j_inj h.symm))

set_option maxHeartbeats 900000 in
lemma quotient_unit {A B : S} (he : A^5-w^5*B^5=1-w^5) (hd : 1-w^5 ∣ A-B) :
    ∃ u : Sˣ, (1-w)*(u:S)=A-w*B := by
  obtain ⟨k,hk⟩ := hd
  let H := 1+w+w^2+w^3+w^4
  let Z := B+H*k
  let P := A^4+w*B*A^3+w^2*B^2*A^2+w^3*B^3*A+w^4*B^4
  let Q := (A^3+A^2*B+A*B^2+B^3)+w*B*(A^2+A*B+B^2)+w^2*B^2*(A+B)+w^3*B^3
  let V₀ := B^4+(1-w)*k*Q
  have h₁ : (1-w)*Z=A-w*B := by
    unfold Z H
    linear_combination -hk
  have h₂ : P=H*B^4+(1-w^5)*k*Q := by
    unfold P H Q
    linear_combination ((A^3+A^2*B+A*B^2+B^3)+w*B*(A^2+A*B+B^2)+w^2*B^2*(A+B)+w^3*B^3)*hk
  have h₃ : (1-w^5)*V₀=(1-w)*P := by
    rw [h₂]
    unfold V₀ H
    ring
  have h₄ : (A-w*B)*P=1-w^5 := by
    unfold P
    linear_combination he
  have h₅ : Z*V₀=1 := by
    apply mul_left_cancel₀ one_ne
    linear_combination Z*h₃+P*h₁+h₄
  exact ⟨⟨Z,V₀,h₅,by rw [mul_comm,h₅]⟩,h₁⟩

lemma make_unit {x : R} {z : ℤ} (h : (z:R)+l=l*x^5) :
    ∃ u : Sˣ, (1-w)*(u:S)=j x-w*j (σ x) := by
  have hs := congrArg σ h
  rw [map_add,map_intCast,map_mul,map_pow] at hs
  have hl : l≠0 := U.ne_zero
  have he : x^5-ρ*(σ x)^5=1-ρ := by
    apply mul_left_cancel₀ hl
    linear_combination -h+hs+(1-(σ x)^5)*rho_mul
  apply quotient_unit
  · rw [w_five,← map_pow,← map_pow,← map_mul,← map_sub,he,map_sub,map_one]
  rw [w_five,← map_sub,← map_one j,← map_sub]
  exact map_dvd j (sigma_diff _)

end Hept

namespace Hept
open NumberField Finset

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

end Hept

namespace Hept

def il : R := ↑(U⁻¹)
lemma inv_l : il*l=1 := U.inv_val
def dir : S := j il-w*j (σ il)

lemma co_w : IsCoprime (5:S) (1-w) := by
  have hd : (1-ρ) ∣ (7:R) := by
    apply dvd_trans _ difference
    exact ⟨-l,by linear_combination -rho_mul⟩
  have hw : (1-w) ∣ (7:S) := by
    have he : 1-w^5 ∣ (7:S) := by rw [w_five,← map_one j,← map_sub,← map_ofNat j 7];exact map_dvd j hd
    exact dvd_trans (show 1-w ∣ 1-w^5 from ⟨1+w+w^2+w^3+w^4,by ring⟩) he
  have h : IsCoprime (5:S) 7 := ⟨3,-2,by ring⟩
  exact h.of_isCoprime_of_dvd_right hw

lemma first_step {x : R} {z : ℤ} (h : (z:R)+l=l*x^5) (hz : (25:R) ∣ z) :
    5 ∣ x-1 := by
  have h₅ : 5 ∣ x^5-1 := by
    obtain ⟨t,ht⟩ := hz
    exact ⟨5*t*il,by linear_combination -il*h+il*ht+(1-x^5)*inv_l⟩
  have hs : 5 ∣ σ x-1 := by simpa using dvd_sub h₅ (frob x)
  have he := map_dvd σ (map_dvd σ hs)
  simpa only [map_ofNat,map_sub,cycle,map_one] using he

lemma step_param {x : R} {z : ℤ} (h : (z:R)+l=l*x^5) {n : ℕ} {a : R}
    (ha : x=1+5*5^n*a) : ∃ c : ℤ, (5:R) ∣ a-(c:R)*il := by
  let b := 2*5^n*a^2+10*(5^n)^2*a^3+25*(5^n)^3*a^4+25*(5^n)^4*a^5
  have he : (z:R)=5^(n+2)*(l*(a+5*b)) := by
    rw [ha] at h
    unfold b
    rw [pow_add]
    linear_combination h
  have hd : (5:ℤ)^(n+2) ∣ z := (coeff_div z 0 0 ((5:ℤ)^(n+2)) (by
    simp only [Int.cast_zero,zero_mul,add_zero,Int.cast_pow,Int.cast_ofNat]
    exact ⟨_,he⟩)).1
  obtain ⟨c,hc⟩ := hd
  rw [hc,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  have hu := mul_left_cancel₀ (by exact pow_ne_zero _ (by norm_num) : (5:R)^(n+2)≠0) he
  exact ⟨c,-b,by linear_combination -il*hu-(a+5*b)*inv_l⟩

lemma step_log {x : R} {u : Sˣ} (hu : (1-w)*(u:S)=j x-w*j (σ x))
    {n : ℕ} {a : R} (ha : x=1+5*5^n*a) :
    ∃ y : S, LinearTerm ((5:S)^n) u y ∧ (1-w)*y=j a-w*j (σ a) := by
  have he : (1-w)*((u:S)-1)=5*5^n*(j a-w*j (σ a)) := by
    rw [ha] at hu
    simp only [map_add,map_mul,map_pow,map_ofNat,map_one] at hu
    linear_combination hu
  have hd : (5:S)^(n+1) ∣ (u:S)-1 := by
    apply co_w.pow_left.dvd_of_dvd_mul_left
    exact ⟨j a-w*j (σ a),by rwa [pow_succ']⟩
  obtain ⟨y,hy⟩ := hd
  rw [pow_succ'] at hy
  refine ⟨y,⟨0,by linear_combination hy⟩,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num)) : (5:S)*5^n≠0)
  linear_combination he-(1-w)*hy

lemma step_dir {y : S} {a : R} {c : ℤ} (hy : (1-w)*y=j a-w*j (σ a))
    (hc : (5:R) ∣ a-(c:R)*il) : (5:S) ∣ (1-w)*y-c*dir := by
  obtain ⟨b,hb⟩ := hc
  have h₁ := congrArg j hb
  have h₂ := congrArg j (congrArg σ hb)
  simp only [map_sub,map_mul,map_intCast,map_ofNat] at h₁ h₂
  unfold dir
  exact ⟨j b-w*j (σ b),by linear_combination hy+h₁-w*h₂⟩

end Hept

namespace Hept

def IndependentAtFive (F : Fin 8 → S) : Prop :=
  ∀ d : ℤ, ∀ a : Fin 8 → ℤ, (5:S) ∣ d*dir+∑ i,(a i:S)*((1-w)*F i) →
    5 ∣ d ∧ ∀ i, 5 ∣ a i

variable (A : Fin 8 → Sˣ) (F : Fin 8 → S)
variable (hA : ∀ i, LinearTerm 1 (A i) (F i)) (hF : IndependentAtFive F)
include hA hF

lemma force_scalar {n : ℕ} {u : Sˣ} {y : S} {c : ℤ}
    (hy : LinearTerm ((5:S)^n) u y) (hc : (5:S) ∣ (1-w)*y-c*dir) : 5 ∣ c := by
  obtain ⟨d,a,hn,hd⟩ := s_linear A F hA hy
  have he := dvd_sub (dvd_mul_of_dvd_right hd (1-w)) (dvd_mul_of_dvd_right hc (d:S))
  have hi : (5:S) ∣ ((d*c:ℤ):S)*dir+∑ i,(a i:S)*((1-w)*F i) := by
    have ht : (∑ i,(a i:S)*((1-w)*F i))=(1-w)*(∑ i,(a i:S)*F i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [ht,Int.cast_mul]
    convert he using 1
    ring
  obtain ⟨hdc,ha⟩ := hF _ _ hi
  have hnd : ¬5 ∣ d := hn.resolve_right (fun ⟨i,h⟩ => h (ha i))
  exact ((show Prime (5:ℤ) by norm_num).dvd_mul.mp hdc).resolve_left hnd

lemma all_steps {x : R} {z : ℤ} (h : (z:R)+l=l*x^5) (hz : (25:R) ∣ z) (n : ℕ) :
    5*5^n ∣ x-1 := by
  induction n with
  | zero => simpa using first_step h hz
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    have hh : x=1+5*5^n*a := by linear_combination ha
    obtain ⟨u,hu⟩ := make_unit h
    obtain ⟨c,hc⟩ := step_param h hh
    obtain ⟨y,hy,hy'⟩ := step_log hu hh
    obtain ⟨d,hd⟩ := force_scalar A F hA hF hy (step_dir hy' hc)
    obtain ⟨b,hb⟩ := hc
    rw [hd,Int.cast_mul,Int.cast_ofNat] at hb
    rw [ha,pow_succ]
    exact ⟨b+(d:R)*il,by linear_combination (5:R)*5^n*hb⟩

lemma rigid {x : R} {z : ℤ} (h : (z:R)+l=l*x^5) (hz : (25:R) ∣ z) : z=0 := by
  have hd (n : ℕ) : (5:ℤ)^(n+1) ∣ z := by
    have hh : x-1 ∣ (z:R) := ⟨l*(x^4+x^3+x^2+x+1),by linear_combination h⟩
    have hv := dvd_trans (all_steps A F hA hF h hz n) hh
    exact (coeff_div z 0 0 ((5:ℤ)^(n+1)) (by
      simp only [Int.cast_pow,Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero,Int.cast_mul,pow_succ']
      exact hv)).1
  by_contra hn
  have high : ∀ n : ℕ, n<5^(n+1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have hb := Int.natAbs_dvd_natAbs.mpr (hd z.natAbs)
  rw [Int.natAbs_pow] at hb
  exact (high _).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hb)

theorem seven {g t : ℕ} (hg : ¬7 ∣ g)
    (he : (t:ℤ)^5=8*(g:ℤ)^30-28*(g:ℤ)^20+28*(g:ℤ)^10-7)
    (hmod : (g:ℤ)^10%25=0 ∨ (g:ℤ)^10%25=1) : g=1 := by
  obtain ⟨hz,x,hx⟩ := power_class hg he hmod
  let z := 2*((g:ℤ)^10-1)
  have hc : (z:R)=2*((g:R)^10-1) := by unfold z;push_cast;rfl
  rw [← hc] at hz hx
  have h := rigid A F hA hF hx hz
  unfold z at h
  have hh : g^10=1 := by exact_mod_cast (show (g:ℤ)^10=1 by omega)
  apply Nat.pow_left_injective (by decide : (10:ℕ)≠0)
  simpa using hh

end Hept

namespace Hept
open Polynomial
abbrev Row3 := Fin 3 → ℤ
abbrev Block := Fin 5 → Row3

def cubicValue (x : Row3) : R := (x 0:R)+x 1*l+x 2*l^2

def mul3 (x y : Row3) : Row3 :=
  let e := x 1*y 2+x 2*y 1
  let f := x 2*y 2
  ![x 0*y 0+e-f,x 0*y 1+x 1*y 0+2*e-f,x 0*y 2+x 1*y 1+x 2*y 0-e+3*f]

lemma eval_add3 (x y : Row3) : cubicValue (x+y)=cubicValue x+cubicValue y := by
  simp only [cubicValue,Pi.add_apply,Int.cast_add]
  ring
lemma eval_mul3 (x y : Row3) : cubicValue (mul3 x y)=cubicValue x*cubicValue y := by
  simp only [cubicValue,mul3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  linear_combination -((x 1:R)*y 2+(x 2:R)*y 1+(x 2:R)*y 2*(l-1))*l_eq

def rho3 : Row3 := ![4,-1,-2]

lemma eval_rho : cubicValue rho3=ρ := by
  apply mul_right_cancel₀ (show l≠0 from U.ne_zero)
  rw [rho_mul,sig_l]
  norm_num [cubicValue,rho3,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]
  linear_combination -2*l_eq

def B (x : Block) : S := j (cubicValue (x 0))+j (cubicValue (x 1))*w+j (cubicValue (x 2))*w^2+
  j (cubicValue (x 3))*w^3+j (cubicValue (x 4))*w^4

def single (x : Row3) : Block := ![x,0,0,0,0]
def first : Block := single ![1,0,0]

lemma eval_single (x : Row3) : B (single x)=j (cubicValue x) := by
  have he : cubicValue 0=0 := by simp [cubicValue]
  simp [B,single,he]

lemma eval_first : B first=1 := by rw [first,eval_single];norm_num [cubicValue,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]

def addB : Block →+ S where
  toFun := B
  map_zero' := by simp [B,cubicValue]
  map_add' x y := by simp only [B,Pi.add_apply,eval_add3,map_add];ring

def times (x y : Block) : Block :=
  ![mul3 (x 0) (y 0)+mul3 rho3
       (mul3 (x 1) (y 4)+mul3 (x 2) (y 3)+mul3 (x 3) (y 2)+mul3 (x 4) (y 1)),
    mul3 (x 0) (y 1)+mul3 (x 1) (y 0)+mul3 rho3
       (mul3 (x 2) (y 4)+mul3 (x 3) (y 3)+mul3 (x 4) (y 2)),
    mul3 (x 0) (y 2)+mul3 (x 1) (y 1)+mul3 (x 2) (y 0)+mul3 rho3
       (mul3 (x 3) (y 4)+mul3 (x 4) (y 3)),
    mul3 (x 0) (y 3)+mul3 (x 1) (y 2)+mul3 (x 2) (y 1)+mul3 (x 3) (y 0)+
       mul3 rho3 (mul3 (x 4) (y 4)),
    mul3 (x 0) (y 4)+mul3 (x 1) (y 3)+mul3 (x 2) (y 2)+mul3 (x 3) (y 1)+mul3 (x 4) (y 0)]

set_option maxHeartbeats 820000 in
lemma eval_times (x y : Block) : B (times x y)=B x*B y := by
  simp only [B,times,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,eval_mul3,eval_add3,eval_rho,map_add,map_mul,← w_five]
  ring

def stepBlock : Block := ![![1,0,0],![-1,0,0],0,0,0]
def dirBlock : Block := ![![-2,1,1],![1,1,0],0,0,0]

lemma eval_stepBlock : B stepBlock=1-w := by
  simp [B,cubicValue,stepBlock] <;> ring

lemma eval_dirBlock : B dirBlock=dir := by
  have h₁ : il= -2+l+l^2 := by
    apply mul_right_cancel₀ (show l≠0 from U.ne_zero)
    linear_combination inv_l-l_eq
  have h₂ : σ il= -1-l := by
    have h : (σ l)^2-2=1-l-l^2 := by rw [sig_l,(cubic l_eq).2.1]
    rw [h₁,map_add,map_add,map_neg,map_ofNat,map_pow]
    linear_combination h+sig_l
  unfold dir
  rw [h₂,h₁]
  norm_num [B,dirBlock,cubicValue,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons] <;> ring

end Hept

namespace Hept
open Polynomial

lemma top_coeff (A B C D E : R)
    (h : (5:S) ∣ j A+j B*w+j C*w^2+j D*w^3+j E*w^4) :
    (5:R) ∣ A ∧ (5:R) ∣ B ∧ (5:R) ∣ C ∧ (5:R) ∣ D ∧ (5:R) ∣ E := by
  let g : R[X] := Polynomial.C A+Polynomial.C B*X+Polynomial.C C*X^2+
    Polynomial.C D*X^3+Polynomial.C E*X^4
  have hg : AdjoinRoot.mk tPoly g=j A+j B*w+j C*w^2+j D*w^3+j E*w^4 := by
    simp only [g,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,w,j]
  have hd : g.degree<tPoly.degree := by
    have ht : tPoly.natDegree=5 := natDegree_X_pow_sub_C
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

lemma certify {a b p q r s d : Block} {c e : Row3}
    (hu : times a b=first) (hv : mul3 c e= ![1,0,0])
    (hp : times a a=p) (hq : times p p=q) (hr : times q a=r)
    (hs : times r (single e)=s)
    (hd : ∀ i k, (25:ℤ) ∣ s i k-first i k-5*d i k) :
    ∃ u : Sˣ, LinearTerm 1 u (B d) := by
  have he : B a * B b=1 := by rw [← eval_times,hu,eval_first]
  have hf : B (single e)*B (single c)=1 := by
    rw [mul_comm,eval_single,eval_single,← map_mul,← eval_mul3,hv,← eval_single]
    exact eval_first
  let U₀ : Sˣ := ⟨_,_,he,by rw [mul_comm,he]⟩
  let V₀ : Sˣ := ⟨_,_,hf,by rw [mul_comm,hf]⟩
  refine ⟨U₀^5*V₀,vector_lift hd ?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val]
  change (B a)^5*B (single e)=B s
  rw [← hs,← hr,← hq,← hp]
  simp only [eval_times]
  ring

lemma unit_logs {x : R} {u : Rˣ} (h : LinearTerm 1 u x) :
    ∃ v : Sˣ, LinearTerm 1 v (j x) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨Units.map j.toMonoidHom u,j a,?_⟩
  change j (u:R)=_
  rw [ha,map_add,map_mul,map_mul,map_add,map_mul,map_one,map_ofNat]

lemma startC : ∃ u : Sˣ, LinearTerm 1 u (B (single ![0,0,-1])) := by
  rw [eval_single,show cubicValue ![0,0,-1]=C by norm_num [C,cubicValue,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]]
  exact unit_logs log_U

lemma startD : ∃ u : Sˣ, LinearTerm 1 u (B (single ![-3,1,1])) := by
  have hd : cubicValue ![-3,1,1]=D := by
    have h : (σ l)^2-2=1-l-l^2 := by rw [sig_l,(cubic l_eq).2.1]
    norm_num [D,cubicValue,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]
    linear_combination h
  rw [eval_single,hd]
  exact unit_logs log_V

end Hept

namespace Hept
open Matrix

abbrev Minor := Matrix (Fin 9) (Fin 9) (ZMod 5)
abbrev Slots := Fin 9 → Fin 5 × Fin 3

def vectors (F : Fin 8 → Block) : Fin 9 → Block :=
  Fin.cons dirBlock (fun i => times stepBlock (F i))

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
    simp only [b,Fin.cons_zero,Fin.cons_succ,vectors,eval_dirBlock,eval_times,eval_stepBlock]
    exact ha
  have hk := congrArg M.mulVec (coeff_null F I b hd)
  rw [mulVec_mulVec,h,one_mulVec,mulVec_zero] at hk
  have hu (i : Fin 9) : 5 ∣ b i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (b i) 5).mp (congrFun hk i)
  exact ⟨hu 0,fun i => hu i.succ⟩

lemma seven_via_minor (F : Fin 8 → Block)
    (hF : ∀ i, ∃ u : Sˣ, LinearTerm 1 u (B (F i)))
    (I : Slots) (M : Minor) (h : M*minor F I=1)
    {g t : ℕ} (hg : ¬7 ∣ g)
    (he : (t:ℤ)^5=8*(g:ℤ)^30-28*(g:ℤ)^20+28*(g:ℤ)^10-7)
    (hmod : (g:ℤ)^10%25=0 ∨ (g:ℤ)^10%25=1) : g=1 := by
  choose A hA using hF
  exact seven A _ hA (independence F I M h) hg he hmod

end Hept

namespace Hept

def w1a : Block := ![![1,0,0],![1,0,0],![0,0,0],![0,0,0],![0,0,0]]
def w1b : Block := ![![0,0,1],![0,0,-1],![0,0,1],![0,0,-1],![0,0,1]]
def w1p : Block := ![![1,0,0],![2,0,0],![1,0,0],![0,0,0],![0,0,0]]
def w1q : Block := ![![1,0,0],![4,0,0],![6,0,0],![4,0,0],![1,0,0]]
def w1r : Block := ![![5,-1,-2],![5,0,0],![10,0,0],![10,0,0],![5,0,0]]
def w1s : Block := ![![1,0,0],![0,0,5],![0,0,10],![0,0,10],![0,0,5]]
def w1d : Block := ![![0,0,0],![0,0,1],![0,0,2],![0,0,2],![0,0,1]]
def w1c : Row3 := ![5,-1,-2]
def w1e : Row3 := ![0,0,1]

set_option maxHeartbeats 1800000 in
lemma cert1 : ∃ u : Sˣ, LinearTerm 1 u (B w1d) := by
  refine certify (a:=w1a) (b:=w1b) (p:=w1p) (q:=w1q) (r:=w1r) (s:=w1s)
    (c:=w1c) (e:=w1e) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

def w2a : Block := ![![0,1,0],![0,0,0],![0,0,1],![0,0,-1],![0,0,0]]
def w2b : Block := ![![-1,0,0],![0,1,0],![0,1,0],![0,-1,-1],![0,0,0]]
def w2p : Block := ![![-2,-2,5],![1,1,-2],![2,4,-2],![-2,-4,2],![-1,-1,3]]
def w2q : Block := ![![-79,-109,153],![22,28,-48],![77,118,-123],![-74,-114,117],![-40,-50,90]]
def w2r : Block := ![![474,699,-823],![-105,-165,160],![-485,-680,920],![455,635,-870],![255,395,-400]]
def w2s : Block := ![![76,125,-100],![-25,-50,10],![-50,-50,145],![45,40,-140],![55,110,-30]]
def w2d : Block := ![![0,0,0],![0,0,2],![0,0,4],![4,3,2],![1,2,4]]
def w2c : Row3 := ![-1,-1,2]
def w2e : Row3 := ![-6,2,3]

set_option maxHeartbeats 1800000 in
lemma cert2 : ∃ u : Sˣ, LinearTerm 1 u (B w2d) := by
  refine certify (a:=w2a) (b:=w2b) (p:=w2p) (q:=w2q) (r:=w2r) (s:=w2s)
    (c:=w2c) (e:=w2e) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

def w3a : Block := ![![0,1,0],![0,-1,0],![1,0,-1],![0,0,1],![0,0,-1]]
def w3b : Block := ![![1,0,0],![0,0,0],![0,1,0],![1,0,-1],![0,1,0]]
def w3p : Block := ![![-2,-4,5],![1,3,-6],![-4,-4,7],![5,7,-6],![-4,-9,5]]
def w3q : Block := ![![-339,-469,575],![335,495,-615],![-355,-514,671],![400,559,-725],![-435,-639,761]]
def w3r : Block := ![![3351,4751,-6025],![-3570,-5140,6460],![3840,5610,-6910],![-4180,-6060,7440],![4470,6440,-8045]]
def w3s : Block := ![![-4074,-6025,7425],![4460,6460,-8030],![-4840,-6910,8680],![5140,7440,-9320],![-5545,-8045,10015]]
def w3d : Block := ![![0,0,0],![2,2,4],![2,3,1],![3,3,1],![1,1,3]]
def w3c : Row3 := ![1,1,0]
def w3e : Row3 := ![2,0,-1]

set_option maxHeartbeats 1800000 in
lemma cert3 : ∃ u : Sˣ, LinearTerm 1 u (B w3d) := by
  refine certify (a:=w3a) (b:=w3b) (p:=w3p) (q:=w3q) (r:=w3r) (s:=w3s)
    (c:=w3c) (e:=w3e) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

def w4a : Block := ![![0,0,0],![0,0,0],![-1,0,0],![1,1,0],![-1,-1,0]]
def w4b : Block := ![![-1,1,1],![1,1,0],![1,0,0],![0,0,0],![-1,-1,0]]
def w4p : Block := ![![-4,2,2],![5,-3,-3],![-2,2,2],![1,-1,-1],![1,0,0]]
def w4q : Block := ![![42,-6,-16],![-66,10,25],![68,-5,-24],![-40,-5,10],![16,10,0]]
def w4r : Block := ![![423,-125,-199],![-260,90,130],![55,-40,-40],![70,10,-15],![-135,-5,40]]
def w4s : Block := ![![-224,100,125],![130,-90,-90],![-15,65,40],![-55,-50,-10],![95,60,5]]
def w4d : Block := ![![0,0,0],![1,2,2],![2,3,3],![4,0,3],![4,2,1]]
def w4c : Row3 := ![-2,0,1]
def w4e : Row3 := ![-1,-1,0]

set_option maxHeartbeats 1800000 in
lemma cert4 : ∃ u : Sˣ, LinearTerm 1 u (B w4d) := by
  refine certify (a:=w4a) (b:=w4b) (p:=w4p) (q:=w4q) (r:=w4r) (s:=w4s)
    (c:=w4c) (e:=w4e) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

def w5a : Block := ![![-1,1,0],![-1,0,1],![0,1,0],![-1,0,1],![0,0,-1]]
def w5b : Block := ![![1,0,-1],![0,1,0],![-1,0,0],![0,0,0],![0,-1,0]]
def w5p : Block := ![![3,-6,3],![9,4,-8],![0,-5,5],![7,5,-8],![-2,-6,7]]
def w5q : Block := ![![-136,-555,531],![535,499,-745],![-279,-610,670],![525,605,-820],![-395,-689,810]]
def w5r : Block := ![![2474,5650,-6125],![-4910,-5530,7590],![3585,6370,-7415],![-5145,-6540,8555],![4570,7285,-8775]]
def w5s : Block := ![![-2474,-5650,6125],![4910,5530,-7590],![-3585,-6370,7415],![5145,6540,-8555],![-4570,-7285,8775]]
def w5d : Block := ![![0,0,0],![2,1,2],![3,1,3],![4,3,4],![1,3,0]]
def w5c : Row3 := ![-1,0,0]
def w5e : Row3 := ![-1,0,0]

set_option maxHeartbeats 1800000 in
lemma cert5 : ∃ u : Sˣ, LinearTerm 1 u (B w5d) := by
  refine certify (a:=w5a) (b:=w5b) (p:=w5p) (q:=w5q) (r:=w5r) (s:=w5s)
    (c:=w5c) (e:=w5e) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

def w6a : Block := ![![1,0,0],![0,0,0],![-1,0,0],![1,0,0],![-1,-1,0]]
def w6b : Block := ![![-1,1,0],![-1,0,1],![0,1,-1],![-1,0,1],![0,1,-1]]
def w6p : Block := ![![-7,2,4],![8,-3,-4],![-6,2,2],![3,-1,-1],![-1,-2,0]]
def w6q : Block := ![![-127,28,58],![-74,12,33],![162,-34,-75],![-154,37,68],![92,-34,-40]]
def w6r : Block := ![![1296,-329,-576],![-1450,345,650],![1030,-240,-465],![-425,105,185],![-75,-5,40]]
def w6s : Block := ![![3641,-905,-1625],![-4045,995,1795],![2865,-705,-1270],![-1195,290,530],![-180,35,70]]
def w6d : Block := ![![3,4,0],![1,4,4],![3,4,1],![1,3,1],![4,2,4]]
def w6c : Row3 := ![1,1,-1]
def w6e : Row3 := ![3,0,-1]

set_option maxHeartbeats 1800000 in
lemma cert6 : ∃ u : Sˣ, LinearTerm 1 u (B w6d) := by
  refine certify (a:=w6a) (b:=w6b) (p:=w6p) (q:=w6q) (r:=w6r) (s:=w6s)
    (c:=w6c) (e:=w6e) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

def inputVectors : Fin 8 → Block := ![single ![0,0,-1],single ![-3,1,1],w1d,w2d,w3d,w4d,w5d,w6d]

lemma certified : ∀ i, ∃ u : Sˣ, LinearTerm 1 u (B (inputVectors i)) := by
  intro i
  fin_cases i
  · exact startC
  · exact startD
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6

def pivots : Slots := ![(0,0),(0,2),(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)]
def sample : Minor := Matrix.of ![![3,0,2,4,1,0,2,2,2],
    ![1,4,1,1,4,4,2,4,0],
    ![1,0,1,0,1,1,4,1,3],
    ![1,0,3,0,0,2,1,2,3],
    ![1,0,4,0,0,2,2,1,0],
    ![0,1,4,1,2,4,2,2,4],
    ![0,0,0,0,0,0,1,1,2],
    ![0,0,0,0,0,1,1,0,0],
    ![0,0,0,0,4,1,2,1,3]]
def leftInv : Minor := Matrix.of ![![4,2,1,3,3,2,3,4,2],
    ![2,3,1,4,1,4,3,3,3],
    ![3,4,2,2,3,4,2,2,4],
    ![0,3,2,2,3,3,3,4,0],
    ![2,1,0,1,2,1,4,4,2],
    ![3,4,1,1,0,4,4,3,3],
    ![2,1,4,4,0,1,1,3,2],
    ![4,2,1,4,1,2,4,1,2],
    ![2,1,0,1,2,1,3,3,3]]

set_option maxHeartbeats 2800000 in
lemma actual_minor : minor inputVectors pivots=sample := by
  ext i k
  fin_cases i <;> fin_cases k <;> decide +kernel

set_option maxHeartbeats 2800000 in
lemma left_inverse : leftInv*sample=1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> decide +kernel

theorem exclude {g t : ℕ} (hg : ¬7 ∣ g)
    (he : (t:ℤ)^5=8*(g:ℤ)^30-28*(g:ℤ)^20+28*(g:ℤ)^10-7)
    (hmod : (g:ℤ)^10%25=0 ∨ (g:ℤ)^10%25=1) : g=1 :=
  seven_via_minor inputVectors certified pivots leftInv
    (by rw [actual_minor,left_inverse]) hg he hmod

end Hept

/-! ## The real quadratic subfield for the index 17 -/
namespace IndexSeventeen

open QuadraticAlgebra
abbrev G := QuadraticAlgebra ℤ 4 1
def phi : G := ⟨3,2⟩
def v : G := ⟨0,1⟩

lemma norm_shape (z : G) : z.norm=z.re^2+z.re*z.im-4*z.im^2 := by
  rw [norm_def];ring

lemma norm_factor (z : G) : (z.norm:G)=z*star z := by
  ext <;> simp [norm_shape,sq] <;> ring

lemma norm_nonzero {z : G} (h : z≠0) : z.norm≠0 := by
  intro he
  rw [norm_shape] at he
  have ev : (2*z.re+z.im)^2=17*z.im^2 := by linear_combination 4*he
  by_cases hz : z.im=0
  · have hr : z.re=0 := by rw [hz] at he;nlinarith
    exact h (by ext <;> simp [hz,hr])
  have hq : IsSquare ((17:ℕ):ℚ) := by
    have hne : (z.im:ℚ)≠0 := by exact_mod_cast hz
    have eq : (2*(z.re:ℚ)+z.im)^2=17*(z.im:ℚ)^2 := by exact_mod_cast ev
    refine ⟨(2*(z.re:ℚ)+z.im)/z.im,?_⟩
    rw [← sq,div_pow,eq_div_iff (by positivity),eq]
    norm_num
  exact ((by decide : Nat.Prime 17).prime.not_isSquare) (Rat.isSquare_natCast_iff.mp hq)

instance domain : IsDomain G := by
  letI : NoZeroDivisors G := ⟨fun {a b} hab => by
    by_contra! hs
    have h := mul_ne_zero (norm_nonzero hs.1) (norm_nonzero hs.2)
    exact h (by rw [← map_mul,hab,QuadraticAlgebra.norm_zero])⟩
  exact NoZeroDivisors.to_isDomain G

lemma nearby (a b : ℤ) (hb : b≠0) :
    ∃ k : ℤ, 2*|a-k*b|≤|b| := by
  have hh := Int.emod_add_ediv_mul a b
  have hr := Int.emod_nonneg a hb
  have ht := Int.emod_lt_abs a hb
  by_cases h : 2*(a%b)≤|b|
  · refine ⟨a/b,?_⟩
    rw [show a-a/b*b=a%b by omega,abs_of_nonneg hr]
    exact h
  rcases lt_or_gt_of_ne hb with h₁|h₁
  · rw [abs_of_neg h₁] at h ht ⊢
    refine ⟨a/b-1,?_⟩
    rw [sub_mul,one_mul,abs_of_neg (by omega : a-(a/b*b-b)<0)]
    omega
  rw [abs_of_pos h₁] at h ht ⊢
  refine ⟨a/b+1,?_⟩
  rw [add_mul,one_mul,abs_of_neg (by omega : a-(a/b*b+b)<0)]
  omega

lemma shifted_nearby (a b c : ℤ) (hb : b≠0) :
    ∃ k : ℤ, |2*(a-k*b)+c|≤2*|b| ∧
      (c=0 → |2*(a-k*b)+c|≤|b|) ∧ (c≠0 → |b|≤|2*(a-k*b)+c|) := by
  obtain ⟨k,hk⟩ := nearby (2*a+c) (2*b) (mul_ne_zero (by decide) hb)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2),
    show 2*a+c-k*(2*b)=2*(a-k*b)+c by ring] at hk
  have hu : |2*(a-k*b)+c| ≤ |b| := by omega
  obtain ⟨hlo,hhi⟩ := abs_le.mp hu
  have hn := abs_nonneg b
  by_cases h : c=0
  · exact ⟨k,by omega,fun _ => hu,fun hh => (hh h).elim⟩
  have minus (u : ℤ) (hu' : 2*(a-u*b)+c=2*(a-k*b)+c-2*|b|)
      (h' : 0≤2*(a-k*b)+c) : |2*(a-u*b)+c|≤2*|b| ∧
      (c=0 → |2*(a-u*b)+c|≤|b|) ∧ (c≠0 → |b|≤|2*(a-u*b)+c|) := by
    rw [abs_of_nonpos (by omega : 2*(a-u*b)+c≤0)]
    omega
  have plus (u : ℤ) (hu' : 2*(a-u*b)+c=2*(a-k*b)+c+2*|b|)
      (h' : ¬0≤2*(a-k*b)+c) : |2*(a-u*b)+c|≤2*|b| ∧
      (c=0 → |2*(a-u*b)+c|≤|b|) ∧ (c≠0 → |b|≤|2*(a-u*b)+c|) := by
    rw [abs_of_nonneg (by omega : 0≤2*(a-u*b)+c)]
    omega
  by_cases h' : 0≤2*(a-k*b)+c
  · rcases lt_or_gt_of_ne hb with hh|hh
    · exact ⟨k-1,minus _ (by rw [abs_of_neg hh];ring) h'⟩
    exact ⟨k+1,minus _ (by rw [abs_of_pos hh];ring) h'⟩
  rcases lt_or_gt_of_ne hb with hh|hh
  · exact ⟨k+1,plus _ (by rw [abs_of_neg hh];ring) h'⟩
  exact ⟨k-1,plus _ (by rw [abs_of_pos hh];ring) h'⟩

lemma norm_box (a c b : ℤ) (hb : b≠0) (hc : 2*|c|≤|b|)
    (hw : |2*a+c|≤2*|b|) (hz : c=0 → |2*a+c|≤|b|) (hn : c≠0 → |b|≤|2*a+c|) :
    |a^2+a*c-4*c^2| < |b|^2 := by
  have hp := sq_pos_of_ne_zero hb
  have h₁ := mul_self_le_mul_self (by positivity) hc
  have h₂ := mul_self_le_mul_self (by positivity) hw
  rw [← sq,← sq,mul_pow,sq_abs,sq_abs] at h₁
  rw [← sq,← sq,mul_pow,sq_abs,sq_abs] at h₂
  rw [sq_abs,abs_lt]
  by_cases h : c=0
  · have hh := mul_self_le_mul_self (by positivity) (hz h)
    rw [← sq,← sq,sq_abs,sq_abs] at hh
    subst c
    constructor <;> nlinarith only [hp,hh,sq_nonneg a]
  have h₃ := mul_self_le_mul_self (by positivity) (hn h)
  rw [← sq,← sq,sq_abs,sq_abs] at h₃
  constructor <;> linarith only [hp,h₁,h₂,h₃,sq_pos_of_ne_zero h]

lemma division (x y : G) (hy : y≠0) :
    ∃ q : G, (x-q*y).norm.natAbs<y.norm.natAbs := by
  have hb := norm_nonzero hy
  obtain ⟨t,ht⟩ := nearby (x*star y).im y.norm hb
  obtain ⟨r,hr₁,hr₂,hr₃⟩ := shifted_nearby (x*star y).re y.norm ((x*star y).im-t*y.norm) hb
  let q : G := ⟨r,t⟩
  have hn : |(x*star y-q*(y.norm:G)).norm| < |y.norm|^2 := by
    rw [norm_shape]
    have h := norm_box ((x*star y).re-r*y.norm) _ _ hb ht hr₁ hr₂ hr₃
    simpa [q] using h
  rw [norm_factor,← mul_assoc,← sub_mul,map_mul,QuadraticAlgebra.norm_star,abs_mul,sq] at hn
  have hu := lt_of_mul_lt_mul_right hn (abs_nonneg _)
  exact ⟨q,by rw [← Nat.cast_lt (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs];exact hu⟩

lemma bezout (x y : G) (hx : x≠0) :
    ∃ d : G, d≠0 ∧ d ∣ x ∧ d ∣ y ∧ ∃ a b : G, d=a*x+b*y := by
  classical
  let P := fun n : ℕ => ∃ a b : G, a*x+b*y≠0 ∧ (a*x+b*y).norm.natAbs=n
  have hn : ∃ n, P n := ⟨x.norm.natAbs,1,0,by simpa using hx,by simp⟩
  obtain ⟨a,b,h₀,hmin⟩ := Nat.find_spec hn
  let d := a*x+b*y
  have good (c t : G) : d ∣ c*x+t*y := by
    obtain ⟨q,hq⟩ := division (c*x+t*y) d h₀
    have hz : c*x+t*y-q*d=0 := by
      by_contra he
      have hh : Nat.find hn≤(c*x+t*y-q*d).norm.natAbs := by
        apply Nat.find_min' hn
        refine ⟨c-q*a,t-q*b,?_⟩
        rw [show (c-q*a)*x+(t-q*b)*y=c*x+t*y-q*d by unfold d;ring]
        exact ⟨he,rfl⟩
      exact hq.not_ge ((le_of_eq hmin).trans hh)
    exact ⟨q,by rw [mul_comm d q];exact sub_eq_zero.mp hz⟩
  exact ⟨d,h₀,by simpa using good 1 0,by simpa using good 0 1,a,b,rfl⟩

lemma fifth_factor {x y z : G} (hx : x≠0) (hy : y≠0)
    (hc : IsCoprime x y) (he : x*y=z^5) :
    ∃ d u : G, IsUnit u ∧ x=d^5*u := by
  obtain ⟨d,hd,⟨h,hh⟩,⟨k,hk⟩,a,b,ha⟩ := bezout x z hx
  have hco : IsCoprime h k := by
    refine ⟨a,b,mul_left_cancel₀ hd ?_⟩
    rw [hh,hk] at ha
    linear_combination -ha
  have hp : IsCoprime d y := hc.of_isCoprime_of_dvd_left ⟨_,hh⟩
  have h₁ : d^5 ∣ x := hp.pow_left.dvd_of_dvd_mul_right (by rw [he,hk,mul_pow];exact dvd_mul_right _ _)
  have h₂ : k^5 ∣ y := by
    apply (hco.symm.pow_left).dvd_of_dvd_mul_left (y:=h)
    rw [hh,hk,mul_pow] at he
    refine ⟨d^4,mul_left_cancel₀ hd ?_⟩
    linear_combination he
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  have hz : z≠0 := by intro hz;rw [hz,zero_pow (by decide : (5:ℕ)≠0)] at he;exact mul_ne_zero hx hy he
  refine ⟨d,u,?_,hu⟩
  have huv : u*v=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hz)
    rw [hu,hv] at he
    rw [hk,mul_pow] at he ⊢
    linear_combination he
  exact isUnit_iff_exists_inv.mpr ⟨v,huv⟩

end IndexSeventeen

namespace IndexSeventeen
open QuadraticAlgebra

def θ : Gˣ :=
  ⟨phi,⟨-5,2⟩,by ext <;> norm_num [phi],by ext <;> norm_num [phi]⟩

def height (x : G) := x.im.natAbs

lemma contract (a b : ℤ) (hb : b≠0)
    (hu : a^2+a*b-4*b^2=1 ∨ a^2+a*b-4*b^2= -1) :
    (2*a+5*b).natAbs<b.natAbs ∨ (2*a-3*b).natAbs<b.natAbs := by
  have hm : -1≤a^2+a*b-4*b^2 ∧ a^2+a*b-4*b^2≤1 := by omega
  have hh : 1≤b^2 := by have := sq_pos_of_ne_zero hb;omega
  have h₁ : (3*|b|)^2 < |2*a+b|^2 := by
    rw [mul_pow,sq_abs,sq_abs]
    linarith only [hh,hm.1]
  have h₂ : |2*a+b|^2<(5*|b|)^2 := by
    rw [mul_pow,sq_abs,sq_abs]
    linarith only [hh,hm.2]
  have h₃ := lt_of_pow_lt_pow_left₀ 2 (by positivity) h₁
  have h₄ := lt_of_pow_lt_pow_left₀ 2 (by positivity) h₂
  rw [← Nat.cast_lt (α:=ℤ),← Nat.cast_lt (α:=ℤ)]
  simp only [Int.natCast_natAbs,abs_lt]
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h] at h₃ h₄ ⊢
    rcases le_total 0 (2*a+b) with k|k
    · rw [abs_of_nonneg k] at h₃ h₄
      omega
    rw [abs_of_nonpos k] at h₃ h₄
    omega
  rw [abs_of_nonpos h] at h₃ h₄ ⊢
  rcases le_total 0 (2*a+b) with k|k
  · rw [abs_of_nonneg k] at h₃ h₄
    omega
  rw [abs_of_nonpos k] at h₃ h₄
  omega

lemma decrease (x : G) (h : IsUnit x) (hn : x.im≠0) :
    height (x*↑θ)<height x ∨ height (x*↑(θ⁻¹))<height x := by
  have hu : x.re^2+x.re*x.im-4*x.im^2=1 ∨ x.re^2+x.re*x.im-4*x.im^2= -1 := by
    rw [← norm_shape]
    exact Int.isUnit_iff.mp (h.map QuadraticAlgebra.norm)
  change height (x*phi)<height x ∨ height (x*⟨-5,2⟩)<height x
  simp only [height,phi,im_mul]
  have h' := contract x.re x.im hn hu
  omega

lemma unit_expansion (z : G) (h : IsUnit z) : ∃ (w : G) (i : ℤ), z=w^5*↑(θ^i) := by
  suffices aux : ∀ n : ℕ, ∀ x : G, height x=n → IsUnit x → ∃ (w : G) (i : ℤ), x=w^5*↑(θ^i) from
    aux _ z rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hu
    by_cases he : x.im=0
    · have hh := Int.isUnit_iff.mp (hu.map QuadraticAlgebra.norm)
      rw [norm_shape,he] at hh
      have hsq : x.re^2=1 := by rcases hh with hh|hh <;> nlinarith
      have hr : x.re=1 ∨ x.re= -1 := by
        exact sq_eq_one_iff.mp hsq
      rcases hr with hr|hr
      · have h₁ : x=1 := by ext <;> simp [hr,he]
        exact ⟨1,0,by simp [h₁]⟩
      have h₁ : x= -1 := by ext <;> simp [hr,he]
      exact ⟨-1,0,by norm_num [h₁]⟩
    rcases decrease x hu he with h₁|h₁
    · obtain ⟨w,i,hwi⟩ := ih _ (h₁.trans_eq hx) _ rfl (hu.mul θ.isUnit)
      refine ⟨w,i+ -1,?_⟩
      rw [zpow_add,zpow_neg_one,Units.val_mul,← mul_assoc,← hwi,mul_assoc,Units.mul_inv,mul_one]
    obtain ⟨w,i,hwi⟩ := ih _ (h₁.trans_eq hx) _ rfl (hu.mul (θ⁻¹).isUnit)
    refine ⟨w,i+1,?_⟩
    rw [zpow_add,zpow_one,Units.val_mul,← mul_assoc,← hwi,mul_assoc,Units.inv_mul,mul_one]

lemma unit_reduce {x y z : G} (hx : x≠0) (hy : y≠0)
    (hc : IsCoprime x y) (he : x*y=z^5) :
    ∃ (w : G) (i : ℕ), i≤4 ∧ x=w^5*phi^i := by
  obtain ⟨d,u,hu,h⟩ := fifth_factor hx hy hc he
  obtain ⟨w,n,hn⟩ := unit_expansion _ hu
  obtain ⟨a,k,hh,ha⟩ : ∃ (a : ℕ) (k : ℤ), n=k*5+a ∧ a≤4 :=
    ⟨(n%5).toNat,n/5,by omega,by omega⟩
  refine ⟨d*w*↑(θ^k),a,ha,?_⟩
  have hz : θ^(k*5)=(θ^k)^5 := by rw [zpow_mul];norm_num
  rw [h,hn,hh,zpow_add,hz,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,show (θ:G)=phi by rfl]
  ring

end IndexSeventeen

namespace IndexSeventeen
open QuadraticAlgebra

lemma lift5 {x y : G} (h : 5 ∣ x-y) : 25 ∣ x^5-y^5 := by
  obtain ⟨a,ha⟩ := h
  rw [show x=y+5*a by linear_combination ha]
  exact ⟨a*y^4+10*a^2*y^3+50*a^3*y^2+125*a^4*y+125*a^5,by ring⟩

lemma frob (w : G) : 5 ∣ w^5-star w := by
  have h (a : ℤ) : (5:G) ∣ (a:G)^5-a := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h₀ : ((5:ℕ):ℤ) ∣ a^5-a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,ZMod.pow_card,sub_self]
    obtain ⟨d,hd⟩ := h₀
    refine ⟨(d:G),?_⟩
    simpa using congrArg (fun x : ℤ => (x:G)) hd
  have hv : (5:G) ∣ v^5-star v := by
    refine ⟨⟨7,6⟩,?_⟩
    rw [show v^5=v*v*v*v*v by ring]
    ext <;> norm_num [v]
  obtain ⟨m,hm⟩ := h w.re
  obtain ⟨n,hn⟩ := h w.im
  obtain ⟨d,hd⟩ := hv
  let x := (w.re:G)
  let y := (w.im:G)
  have he : w=x+y*v := by ext <;> simp [v,x,y]
  rw [he,star_add,star_mul,show star x=x by simp [x],show star y=y by simp [y]]
  refine ⟨m+n*v^5+y*d+x^4*(y*v)+2*x^3*(y*v)^2+2*x^2*(y*v)^3+x*(y*v)^4,?_⟩
  unfold x y
  linear_combination hm+v^5*hn+(w.im:G)*hd

lemma residue_test (k : ℕ) (hk : k≤4) (h : (25:G) ∣ phi^k-(star (phi^k))^5) :
    k=0 := by
  obtain ⟨u,hu⟩ := h
  have hd : 25 ∣ (phi^k-(star (phi^k))^5).im := by
    rw [hu,im_mul]
    simpa using (dvd_mul_right (25:ℤ) u.im)
  interval_cases k <;> first | rfl | (exfalso;revert hd;decide +kernel)

lemma eliminate {x w : G} {i : ℕ} (hi : i≤4) (he : x=w^5*phi^i)
    (hx : 25 ∣ x+1) : i=0 := by
  have h₀ := dvd_trans (show (5:G) ∣ 25 from ⟨5,by norm_num⟩) hx
  have h₁ : (5:G) ∣ w*star (phi^i)+1 := by
    have hh : (5:G) ∣ star w*phi^i+1 := by
      rw [he] at h₀
      convert dvd_sub h₀ (dvd_mul_of_dvd_left (frob w) (phi^i)) using 1
      ring
    simpa only [starRingEnd_apply,star_add,star_mul,star_star,star_ofNat,star_one,mul_comm] using
      map_dvd (starRingEnd G) hh
  have h₂ : (25:G) ∣ w^5*(star (phi^i))^5+1 := by
    have ht := lift5 (x:=w*star (phi^i)) (y:= -1) (by simpa using h₁)
    rwa [mul_pow,show (-1:G)^5= -1 by norm_num,sub_neg_eq_add] at ht
  rw [he] at hx
  apply residue_test i hi
  convert dvd_sub (dvd_mul_of_dvd_left h₂ (phi^i)) (dvd_mul_of_dvd_left hx ((star (phi^i))^5)) using 1
  ring

end IndexSeventeen

namespace IndexSeventeen
open QuadraticAlgebra

def a (z : ℤ) : G := ⟨z^4-z^3-z^2-z-1,z*(z-2)*(z+1)⟩

lemma norm_a (z : ℤ) :
    (a z).norm=z^8-z^7-7*z^6+6*z^5+15*z^4-10*z^3-10*z^2+4*z+1 := by
  rw [norm_shape]
  unfold a
  dsimp
  ring

lemma co_a {t : ℕ} (ht : ¬17 ∣ t) {z : ℤ} (he : (a z).norm=(t:ℤ)^5) :
    IsCoprime (a z) (star (a z)) := by
  let b := z^2-z-1
  have hv : IsCoprime (a z) ((a z).im:G) := by
    refine ⟨(b:G),-((z:G)*b+v*b+z-1),?_⟩
    ext <;> simp [a,b,v,sq] <;> ring
  have hc : IsCoprime (t:G) 17 := by
    have h := ((show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr ht).symm.isCoprime
    simpa using h.map (Int.castRingHom G)
  have h₁ : IsCoprime (a z) 17 := by
    have h : IsCoprime ((t:G)^5) 17 := hc.pow_left
    apply h.of_isCoprime_of_dvd_left
    exact ⟨star (a z),by rw [← norm_factor,he,Int.cast_pow,Int.cast_natCast]⟩
  have hm : (2*v-1)^2=(17:G) := by rw [sq];ext <;> norm_num [v]
  have h₂ := h₁.of_isCoprime_of_dvd_right
    (show 2*v-1 ∣ (17:G) from ⟨2*v-1,by rw [← sq,hm]⟩)
  have hd : ((a z).im:G)*(2*v-1)=a z-star (a z) := by ext <;> simp [v] <;> ring
  obtain ⟨r,s,h⟩ := hv.mul_right h₂
  rw [hd] at h
  exact ⟨r+s,-s,by linear_combination h⟩

lemma untwist {t : ℕ} (ht : ¬17 ∣ t) {z : ℤ} (he : (a z).norm=(t:ℤ)^5)
    (hz : 25 ∣ z) : ∃ y : G, a z=y^5 ∧ y.norm=t := by
  have ht₀ : (t:ℤ)≠0 := by
    have hn : t≠0 := fun h => ht (h ▸ dvd_zero _)
    exact_mod_cast hn
  have hn : a z≠0 := by
    intro hh
    rw [hh,QuadraticAlgebra.norm_zero] at he
    exact pow_ne_zero _ ht₀ he.symm
  have hf : a z * star (a z)=(t:G)^5 := by
    rw [← norm_factor,he,Int.cast_pow,Int.cast_natCast]
  obtain ⟨y,i,hi,hy⟩ := unit_reduce hn (by simpa using hn) (co_a ht he) hf
  have hd : (25:G) ∣ a z+1 := by
    obtain ⟨k,hk⟩ := hz
    refine ⟨⟨k*(z^3-z^2-z-1),k*(z-2)*(z+1)⟩,?_⟩
    rw [hk]
    ext <;> simp [a] <;> ring
  rw [eliminate hi hy hd,pow_zero,mul_one] at hy
  refine ⟨y,hy,?_⟩
  rw [hy,map_pow] at he
  exact (show Odd (5:ℕ) by decide).pow_injective he

end IndexSeventeen

namespace IndexSeventeen
open QuadraticAlgebra

lemma imaginary (y : G) : (y^5).im=y.im*(5*y.norm^2+85*y.norm*y.im^2+289*y.im^4) := by
  rw [show y^5=y*y*y*y*y by ring]
  simp only [im_mul,re_mul,norm_shape]
  ring

lemma gap (g t : ℕ) (hg : 3≤g) (ht : g^16<t) :
    let z : ℤ := 2*((g:ℤ)^10-1)
    0<z*(z-2)*(z+1) ∧ z*(z-2)*(z+1)<5*(t:ℤ)^2 := by
  let z : ℤ := 2*((g:ℤ)^10-1)
  have hg' : (3:ℤ)≤g := by exact_mod_cast hg
  have hn : 3≤(g:ℤ)^10 := by
    exact_mod_cast (show 3≤3^10 by decide).trans (Nat.pow_le_pow_left hg 10)
  have hz : 2<z := by unfold z;omega
  have he : (g:ℤ)^16<t := by exact_mod_cast ht
  have h₁ : 0<z := by omega
  have h₂ : 0<z-2 := by omega
  have h₃ : 0<z+1 := by omega
  refine ⟨by change 0<z*(z-2)*(z+1);positivity,?_⟩
  change z*(z-2)*(z+1)<_
  calc
    _ < z^3 := by nlinarith only [h₁,sq_nonneg z]
    _ ≤ (2*(g:ℤ)^10)^3 := pow_le_pow_left₀ h₁.le (by unfold z;omega) _
    _ = 8*(g:ℤ)^30 := by ring
    _ ≤ 5*((g:ℤ)^16)^2 := by
      have hh : 8≤5*(g:ℤ)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0≤(g:ℤ)^30)]
    _ < 5*(t:ℤ)^2 := by gcongr

lemma lower_im {t b : ℤ} (ht : 0<t)
    (h : 0<b*(5*t^2+85*t*b^2+289*b^4)) :
    5*t^2≤b*(5*t^2+85*t*b^2+289*b^4) := by
  have hb : 0<b := pos_of_mul_pos_left h (by positivity)
  have hh : 0≤85*t*b^2+289*b^4 := by positivity
  linarith only [mul_nonneg hb.le hh,
    mul_nonneg (by omega : 0≤b-1) (by positivity : 0≤5*t^2)]

theorem exclude {g t : ℕ} (hg : 3≤g) (ht : g^16<t) (hf : ¬17 ∣ t)
    (hz : (25:ℤ) ∣ (g:ℤ)^10-1)
    (he : let z : ℤ := 2*((g:ℤ)^10-1)
          (t:ℤ)^5=z^8-z^7-7*z^6+6*z^5+15*z^4-10*z^3-10*z^2+4*z+1) : False := by
  let z := 2*((g:ℤ)^10-1)
  have ha : (a z).norm=(t:ℤ)^5 := (norm_a z).trans he.symm
  obtain ⟨y,hy,hn⟩ := untwist hf ha (dvd_mul_of_dvd_right hz _)
  have hm : z*(z-2)*(z+1)=y.im*(5*(t:ℤ)^2+85*(t:ℤ)*y.im^2+289*y.im^4) := by
    change (a z).im=_
    rw [hy,imaginary,hn]
  have hh := gap _ _ hg ht
  change 0<z*(z-2)*(z+1) ∧ z*(z-2)*(z+1)<_ at hh
  rw [hm] at hh
  exact hh.2.not_ge (lower_im (by omega) hh.1)

end IndexSeventeen

end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1.H2 := by
  intro g t hg
  have hn : g≠1 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    exact hn (TwoLogs.PureQuintic.cubic_index he)
  · intro hf he
    exact hn (TwoLogs.GoldQuintic.fifth_index hf he)
  · intro hf hmod he
    exact hn (TwoLogs.Hept.exclude hf he hmod)
  intro ht hf hz
  exact TwoLogs.IndexSeventeen.exclude (t:=t) hg ht hf hz
