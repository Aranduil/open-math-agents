import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Algebra.Polynomial.RingDivision

-- Credit: @jobiweiss
-- Extends #403523, #403243 and my radical descent in #402507 and speed and mass arguments in #397903 and #401786.
namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2_H1_R1
open Topology Polynomial Algebra Filter TrivSqZeroExt
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

-- A quadratic extension in coordinates, including its inverse operation.
private theorem quadraticStep {K : Type} [Field K] (F : Subfield K)
    (a : K) (ha : a ∉ F) (hs : a^2 ∈ F) :
    ∃ G : Subfield K, F ≤ G ∧ a ∈ G ∧
      ∀ x ∈ G, ∃ y ∈ F, ∃ z ∈ F, x = y + a*z := by
  let G : Subfield K := {
    carrier := {x | ∃ y ∈ F, ∃ z ∈ F, x = y + a*z}
    zero_mem' := ⟨0,F.zero_mem,0,F.zero_mem,by ring⟩
    one_mem' := ⟨1,F.one_mem,0,F.zero_mem,by ring⟩
    add_mem' := by
      rintro _ _ ⟨y,h,z,g,rfl⟩ ⟨u,i,v,j,rfl⟩
      exact ⟨y+u,F.add_mem h i,z+v,F.add_mem g j,by ring⟩
    neg_mem' := by
      rintro _ ⟨y,h,z,g,rfl⟩
      exact ⟨-y,F.neg_mem h,-z,F.neg_mem g,by ring⟩
    mul_mem' := by
      rintro _ _ ⟨y,h,z,g,rfl⟩ ⟨u,i,v,j,rfl⟩
      exact ⟨y*u+a^2*(z*v),F.add_mem (F.mul_mem h i) (F.mul_mem hs (F.mul_mem g j)),
        y*v+z*u,F.add_mem (F.mul_mem h j) (F.mul_mem g i),by ring⟩
    inv_mem' := by
      rintro _ ⟨y,h,z,g,rfl⟩
      by_cases hn : y + a*z = 0
      · exact ⟨0,F.zero_mem,0,F.zero_mem,by simp [hn]⟩
      have ne : y - a*z ≠ 0 := by
        intro e
        have ez : z ≠ 0 := by intro t; simp [t] at e; simp [e,t] at hn
        apply ha
        rw [show a = y/z from (eq_div_iff ez).mpr (sub_eq_zero.mp e).symm]
        exact F.div_mem h g
      have hd : y^2 - a^2*z^2 ∈ F := F.sub_mem (F.pow_mem h 2) (F.mul_mem hs (F.pow_mem g 2))
      refine ⟨_,F.div_mem h hd,_,F.div_mem (F.neg_mem g) hd,?_⟩
      rw [show y^2 - a^2*z^2 = (y+a*z)*(y-a*z) by ring]
      field_simp
      ring }
  exact ⟨G,fun x h => ⟨x,h,0,F.zero_mem,by ring⟩,⟨0,F.zero_mem,1,F.one_mem,by ring⟩,
    fun _ h => h⟩

-- Positivity forbids cancellation of the terms in the nontrivial square class.
private theorem descend {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type} (x : ι → K) (s : Finset ι) (F : Subfield K)
    (hn : ∀ i ∈ s, 0 ≤ x i) (hs : ∀ i ∈ s, x i ^ 2 ∈ F)
    (ht : ∑ i ∈ s, x i ∈ F) : ∀ i ∈ s, x i ∈ F := by
  classical
  have rest (L : Subfield K) {a b : K} (ha : a ∈ L) (hb : a+b ∈ L) : b ∈ L := by
    simpa using L.sub_mem hb ha
  have both (L : Subfield K) {i : ι} {t : Finset ι} (h : x i ∈ L) (g : ∀ j ∈ t, x j ∈ L) : ∀ j ∈ insert i t, x j ∈ L := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact h
    exact g j e
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at ht
    have le := Finset.subset_insert i s
    have hn' := fun j hj => hn j (le hj)
    by_cases h : x i ∈ F
    · have h' := ih F hn' (fun j hj => hs j (le hj)) (rest F h ht)
      exact both F h h'
    obtain ⟨G,fg,hg,rep⟩ := quadraticStep F (x i) h (hs i (Finset.mem_insert_self _ _))
    have hg' := ih G hn' (fun j hj => fg (hs j (le hj))) (rest G hg (fg ht))
    have all : ∀ j ∈ insert i s, x j ∈ G := both G hg hg'
    let B := (insert i s).filter fun j => x j ∉ F
    have ne : x i ≠ 0 := fun e => h (e.symm ▸ F.zero_mem)
    have pos : 0 < ∑ j ∈ B, x j := Finset.sum_pos'
      (fun j hj => hn j (Finset.mem_filter.mp hj).1)
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,h⟩,
        lt_of_le_of_ne (hn i (Finset.mem_insert_self _ _)) ne.symm⟩
    have total : ∑ j ∈ B, x j ∈ F := by
      rw [← Finset.sum_insert hi, ← Finset.sum_filter_add_sum_filter_not
        (insert i s) (fun j => x j ∈ F)] at ht
      exact rest F (F.sum_mem (fun j hj => (Finset.mem_filter.mp hj).2)) ht
    have quotient : (∑ j ∈ B, x j) / x i ∈ F := by
      rw [Finset.sum_div]
      apply F.sum_mem
      intro j hj
      obtain ⟨hj',out⟩ := Finset.mem_filter.mp hj
      obtain ⟨y,hy,z,hz,e⟩ := rep _ (all j hj')
      have hy0 : y = 0 := by
        by_contra ny
        have nz : z ≠ 0 := by intro t; apply out; simpa [e,t] using hy
        have d : 2*y*z ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ny) nz
        apply h
        have t := F.div_mem (F.sub_mem (F.sub_mem (hs j hj') (F.pow_mem hy 2))
          (F.mul_mem (hs i (Finset.mem_insert_self _ _)) (F.pow_mem hz 2)))
          (F.mul_mem (F.mul_mem (show (2 : K) ∈ F by simp) hy) hz)
        convert t using 1
        apply (eq_div_iff d).mpr
        rw [e]
        ring
      rw [e,hy0,zero_add,mul_div_cancel_left₀ _ ne]
      exact hz
    exfalso
    apply h
    convert F.div_mem total quotient using 1
    field_simp

private theorem smoothField (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] :
    FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  let := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

-- Lift the identity through dual numbers over ℝ[X], with X acting by w + ε.
private theorem tangent {𝕜 K : Type} [Field 𝕜] [CharZero 𝕜] [Field K] [Algebra 𝕜 K] (w : K)
    (hw : Transcendental 𝕜 w) :
    ∃ D : K →+ K, D w = 1 ∧ (∀ r : 𝕜, D (algebraMap 𝕜 K r) = 0) ∧
      ∀ a b, D (a * b) = a * D b + b * D a := by
  let : Algebra 𝕜[X] K := (aeval w : 𝕜[X] →ₐ[𝕜] K).toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap 𝕜[X] K) := transcendental_iff_injective.mp hw
  let F := FractionRing 𝕜[X]
  let : Algebra F K := (IsFractionRing.lift (K := F) hi).toAlgebra
  let : IsScalarTower 𝕜[X] F K := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap hi p).symm
  let : FormallySmooth 𝕜[X] F := .of_isLocalization (nonZeroDivisors 𝕜[X])
  let := smoothField F K
  let := FormallySmooth.comp 𝕜[X] F K
  let T := TrivSqZeroExt K K
  let z : T := ⟨w, 1⟩
  let : Algebra 𝕜[X] T := (aeval z : 𝕜[X] →ₐ[𝕜] T).toRingHom.toAlgebra
  let g : T →ₐ[𝕜[X]] K := {
    (fstHom 𝕜 K K).toRingHom with
    commutes' := fun p => (aeval_algHom_apply (fstHom 𝕜 K K) z p).symm }
  have hg : Function.Surjective g := fun a => ⟨⟨a,0⟩, rfl⟩
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker g.toRingHom)).trans (le_bot_iff.mp ?_)
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    change a * b = (0 : TrivSqZeroExt K K)
    dsimp [T] at a b ha hb ⊢
    exact TrivSqZeroExt.ext (by rw [fst_mul, ha, zero_mul]; rfl) (by rw [snd_mul, ha, hb]; simp)
  let f := FormallySmooth.liftOfSurjective (AlgHom.id 𝕜[X] K) g hg hn
  have hf (a : K) : (f a).fst = a :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id 𝕜[X] K) g hg hn a
  have hc (p : 𝕜[X]) : f (aeval w p) = aeval z p := f.commutes p
  refine ⟨⟨⟨fun a => (f a).snd, by simp⟩, fun a b => by simp only [map_add]; rfl⟩, ?_, ?_, ?_⟩
  · have h := hc X
    rw [aeval_X, aeval_X] at h
    exact congrArg snd h
  · intro r
    have h := hc (C r)
    rw [aeval_C, aeval_C] at h
    exact congrArg snd h
  · intro a b
    change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
    rw [map_mul, snd_mul, hf, hf]
    change a * (f b).snd + (f a).snd * b = _
    rw [mul_comm _ b]

-- A polynomial cannot vanish on an ultrafilter-large part of an injective sequence.
private theorem infiniteSpeed (w : ℕ → ℝ) (hw : Function.Injective w)
    [Algebra ℝ Hyperreal] (L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal) (hL : ∀ a, L a = Hyperreal.ofSeq a) :
    Transcendental ℝ (L w) := by
  rintro ⟨p,hp,h⟩
  rw [aeval_algHom_apply, hL] at h
  have he : ∀ᶠ n in hyperfilter ℕ, (aeval w p : ℕ → ℝ) n = 0 :=
    (Germ.coe_eq (l := (hyperfilter ℕ : Filter ℕ)) (f := aeval w p) (g := fun _ => 0)).mp h
  have hf := (finite_setOfPred_isRoot hp).preimage hw.injOn
  obtain ⟨n,hn,hne⟩ := (he.and (((show ∀ᶠ n in cofinite, n ∉ w ⁻¹' {x | p.IsRoot x} from by simpa [Filter.mem_cofinite] using hf).filter_mono
    (Nat.hyperfilter_le_atTop.trans Nat.cofinite_eq_atTop.ge)))).exists
  apply hne
  change p.eval (w n) = 0
  rw [← coe_aeval_eq_eval, ← show (Pi.evalAlgHom ℝ (fun _ : ℕ => ℝ) n) w = w n from rfl,
    aeval_algHom_apply]
  exact hn


-- Take the rational part of a quadratic extension. After clearing
-- denominators the two sums of squares give a real sign certificate.
theorem signBound {K : Type} [Field K] [Algebra ℝ K] {ι : Type}
    (s : Finset ι) (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (y a : K) (hy : Transcendental ℝ y)
    (P f : ℝ[X]) (ha : a ^ 2 = aeval y P)
    (d : ι → K) (hd : ∀ i, ∃ u ∈ IntermediateField.adjoin ℝ ({y} : Set K),
      ∃ v ∈ IntermediateField.adjoin ℝ ({y} : Set K), d i = u + a*v)
    (h : ∑ i ∈ s, algebraMap ℝ K (m i) * d i ^ 2 = aeval y f) :
    {r : ℝ | 0 ≤ P.eval r ∧ f.eval r < 0}.Finite := by
  classical
  let R := IntermediateField.adjoin ℝ ({y} : Set K)
  have ep : aeval y P ∈ R := (IntermediateField.mem_adjoin_simple_iff ℝ _).mpr
    ⟨P,1,by simp⟩
  have ef : aeval y f ∈ R := (IntermediateField.mem_adjoin_simple_iff ℝ _).mpr
    ⟨f,1,by simp⟩
  have rat : ∃ u v : ι → K, (∀ i, u i ∈ R) ∧ (∀ i, v i ∈ R) ∧
      (∑ i ∈ s, algebraMap ℝ K (m i) * u i ^ 2) +
      aeval y P * (∑ i ∈ s, algebraMap ℝ K (m i) * v i ^ 2) = aeval y f := by
    choose u hu v hv e using hd
    by_cases ar : a ∈ R
    · refine ⟨d,fun _ => 0,fun i => ?_,fun _ => R.zero_mem,by simpa using h⟩
      rw [e]; exact R.add_mem (hu i) (R.mul_mem ar (hv i))
    let S (w : ι → K) := ∑ i ∈ s, algebraMap ℝ K (m i) * w i ^ 2
    let T := ∑ i ∈ s, algebraMap ℝ K (m i) * (2*u i*v i)
    have mem (w : ι → K) (hw : ∀ i, w i ∈ R) : S w ∈ R :=
      R.toSubfield.sum_mem (fun i _ => R.mul_mem (R.algebraMap_mem _) (R.toSubfield.pow_mem (hw i) 2))
    have tm : T ∈ R := R.toSubfield.sum_mem (fun i _ => R.mul_mem (R.algebraMap_mem _)
      (R.mul_mem (R.mul_mem (by simp) (hu i)) (hv i)))
    have eq : S u + aeval y P * S v + a*T = aeval y f := by
      unfold S T
      rw [← h,← ha,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [e i]; ring
    refine ⟨u,v,hu,hv,?_⟩
    by_cases z : T = 0
    · simpa only [z,mul_zero,add_zero] using eq
    apply False.elim
    apply ar
    rw [show a = (aeval y f - (S u + aeval y P * S v))/T by
      apply (eq_div_iff z).mpr; rw [← eq,add_sub_cancel_left]]
    exact R.div_mem (R.sub_mem ef (R.add_mem (mem u hu) (R.mul_mem ep (mem v hv)))) tm
  obtain ⟨u,v,hu,hv,eq⟩ := rat
  have nz {q : ℝ[X]} (hq : q ≠ 0) : aeval y q ≠ 0 :=
    fun e => hq (transcendental_iff_injective.mp hy (e.trans (map_zero _).symm))
  have pack (w : ι → K) (hw : ∀ i, w i ∈ R) (t : Finset ι) :
      ∃ p q : ℝ[X], q ≠ 0 ∧
      ∑ i ∈ t, algebraMap ℝ K (m i) * w i ^ 2 = aeval y p / aeval y q ∧
      ∀ r : ℝ, 0 ≤ p.eval r ∧ 0 ≤ q.eval r := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,1,one_ne_zero,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨p,q,hq,ee,hpos⟩ := ih
      obtain ⟨b,c,he⟩ := (IntermediateField.mem_adjoin_simple_iff ℝ _).mp (hw i)
      rw [Finset.sum_insert hi,ee,he]
      by_cases hc : c = 0
      · exact ⟨p,q,hq,by simp [hc],hpos⟩
      refine ⟨C (m i) * b^2 * q + c^2 * p,c^2*q,mul_ne_zero (pow_ne_zero _ hc) hq,?_,?_⟩
      · simp only [map_add,map_mul,map_pow,aeval_C,div_pow,← mul_div_assoc]
        exact div_add_div _ _ (pow_ne_zero 2 (nz hc)) (nz hq)
      · intro r
        simp only [eval_add,eval_mul,eval_pow,eval_C]
        obtain ⟨hp,hq'⟩ := hpos r
        have := hm i
        constructor <;> positivity
  obtain ⟨p,q,hq,eu,pu⟩ := pack u hu s
  obtain ⟨b,c,hc,ev,pv⟩ := pack v hv s
  have pol : f*(q*c) = p*c + q*(P*b) := by
    apply transcendental_iff_injective.mp hy
    rw [eu,ev,← mul_div_assoc,div_add_div _ _ (nz hq) (nz hc)] at eq
    simp only [map_mul,map_add]
    exact (eq_div_iff (mul_ne_zero (nz hq) (nz hc))).mp eq.symm
  refine (finite_setOfPred_isRoot (mul_ne_zero hq hc)).subset ?_
  rintro r ⟨hr,neg⟩
  have e := congrArg (eval r) pol
  simp only [eval_add,eval_mul] at e
  obtain ⟨hp,hq'⟩ := pu r
  obtain ⟨hb,hc'⟩ := pv r
  change eval r (q*c) = 0
  rw [eval_mul]
  by_contra hn
  exact (mul_neg_of_neg_of_pos neg (lt_of_le_of_ne (mul_nonneg hq' hc') (Ne.symm hn))).not_ge
    (e.symm ▸ (show 0 ≤ p.eval r*c.eval r + q.eval r*(P.eval r*b.eval r) by positivity))


-- Outside the inertia bound the defining polynomial is negative
-- except possibly at finitely many roots of cleared denominators.
theorem radicalBound {ι : Type} [Fintype ι] (o : ι) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (d : ι → ℕ → ℝ) (hd : ∀ i n, 0 ≤ d i n)
    (ht : Function.Injective (d o))
    (M : ℝ) (hM : ∀ n, ∑ i, m i * d i n ^ 2 = M)
    (c k : ℝ) (he : ∀ n, ∑ i, m i * (d i n)⁻¹ = c + k * ∑ i, m i * d i n ^ 2) :
    letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
    let y := Hyperreal.ofSeq (d o)
    let R := (IntermediateField.adjoin ℝ ({y} : Set Hyperreal)).toSubfield
    ∀ (P : ℝ[X]) (a : Hyperreal), a ^ 2 = aeval y P →
      (∀ i, ∃ u ∈ R, ∃ v ∈ R, Hyperreal.ofSeq (d i) ^ 2 = u + a*v) →
      {r : ℝ | 0 ≤ P.eval r ∧ M < m o * r^2}.Finite := by
  classical
  let : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
  let L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal := {
    toFun := Hyperreal.ofSeq
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  intro y R P a ha span
  have asq : a^2 ∈ R := by
    rw [ha]
    exact (IntermediateField.mem_adjoin_simple_iff ℝ (α := y) _).mpr ⟨P,1,by simp⟩
  have ext : ∃ F : Subfield Hyperreal, R ≤ F ∧ a ∈ F ∧
      ∀ x ∈ F, ∃ u ∈ R, ∃ v ∈ R, x = u + a*v := by
    by_cases ar : a ∈ R
    · exact ⟨R,le_rfl,ar,fun x hx => ⟨x,hx,0,R.zero_mem,by ring⟩⟩
    exact quadraticStep R a ar asq
  obtain ⟨F,inc,af,reprF⟩ := ext
  have sq (i) : L (d i)^2 ∈ F := by
    obtain ⟨u,hu,v,hv,eq⟩ := span i
    change Hyperreal.ofSeq (d i)^2 ∈ F
    rw [eq]
    exact F.add_mem (inc hu) (F.mul_mem af (inc hv))
  let u (r : ℝ) : ℕ → ℝ := fun _ => r
  have hc (r : ℝ) : L (u r) ∈ F := inc ((IntermediateField.adjoin ℝ {y}).algebraMap_mem r)
  let x (i : ι) := L (u (m i)) * (L (d i))⁻¹
  have hp (i : ι) : 0 < L (u (m i)) := by
    change 0 < (↑(m i) : Hyperreal)
    exact_mod_cast hm i
  have hn (i : ι) : 0 ≤ x i := by
    apply mul_nonneg (hp i).le
    apply inv_nonneg.mpr
    exact Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall (hd i))
  have hs (i : ι) : x i ^ 2 ∈ F := by
    unfold x
    rw [mul_pow,inv_pow]
    exact F.mul_mem (F.pow_mem (hc _) _) (F.inv_mem (sq i))
  have eq : ∑ i, u (m i) * (d i)⁻¹ = u c + u k * ∑ i, u (m i) * d i ^ 2 := by
    funext n
    simpa [Finset.sum_apply,u] using he n
  have h := congrArg L eq
  simp only [map_sum,map_mul,map_add,map_pow,show ∀ a, L a⁻¹ = (L a)⁻¹ from fun _ => rfl] at h
  have sum : ∑ i, x i ∈ F := by
    unfold x
    rw [h]
    exact F.add_mem (hc _) (F.mul_mem (hc _) (F.sum_mem fun i _ => F.mul_mem (hc _) (sq i)))
  have allmem (i : ι) : L (d i) ∈ F := by
    have hh := F.div_mem (descend x Finset.univ F (fun j _ => hn j) (fun j _ => hs j)
      sum i (Finset.mem_univ _)) (hc (m i))
    unfold x at hh
    rw [mul_comm,mul_div_cancel_right₀ _ (hp i).ne'] at hh
    simpa using F.inv_mem hh
  have inertia : ∑ i, u (m i) * d i ^ 2 = u M := by
    funext n
    simpa [Finset.sum_apply,u] using hM n
  have hi := congrArg L inertia
  simp only [map_sum,map_mul,map_pow] at hi
  have fin := signBound (Finset.univ.erase o) m hm y a
    (infiniteSpeed _ ht L (fun _ => rfl)) P (C M - C (m o) * X^2) ha
    (fun i => L (d i)) (fun i => reprF _ (allmem i)) (by
      rw [map_sub,map_mul,map_pow,aeval_X,aeval_C,aeval_C]
      exact eq_sub_iff_add_eq.mpr ((Finset.sum_erase_add _ (fun i => L (u (m i)) * L (d i)^2)
        (Finset.mem_univ o)).trans hi))
  simpa only [eval_sub,eval_C,eval_mul,eval_pow,eval_X,sub_neg] using fin

-- Pair the two orientations of each edge in one coordinate.
-- A single strictly positive test beyond the bound suffices.
theorem outsideSign (p : ℝ[X]) (M m : ℝ)
    (fin : {r : ℝ | 0 ≤ p.eval r ∧ M < m*r^2}.Finite) (x : ℝ)
    (hx : M < m*x^2) : p.eval x ≤ 0 := by
  by_contra! h
  have hc : Continuous (fun r : ℝ => p.eval r) := by
    clear fin h
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [eval_add]; exact ha.add hb
    | monomial n a => simp only [eval_monomial]; fun_prop
  have ho : IsOpen {r : ℝ | 0 < p.eval r ∧ M < m*r^2} :=
    (isOpen_lt (show Continuous (fun _ : ℝ => (0 : ℝ)) from continuous_const) hc).inter (isOpen_lt (show Continuous (fun _ : ℝ => M) from continuous_const) (show Continuous (fun r : ℝ => m*r^2) by fun_prop))
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (x := x) ⟨h,hx⟩)
  apply Set.Ioo_infinite (lt_trans hab.1 hab.2)
  exact fin.subset fun r hr => ⟨(hs hr).1.le,(hs hr).2⟩

private theorem testCoord {K : Type} [Field K] (m x : Fin 6 → K)
    (d : Fin 6 → Fin 6 → K) (w : K) (hs : ∀ i j, d i j = d j i)
    (hf : ∀ i, ∑ j, m j * d i j ^ 3 * (x j - x i) = -w * x i)
    (v : Fin 6 → K) :
    ∑ i, ∑ j, m i * m j * d i j ^ 3 * ((x j - x i) * (v j - v i)) =
      2 * w * ∑ i, m i * (x i * v i) := by
  let T := fun i j => m i * v i * (m j * d i j ^ 3 * (x j - x i))
  have row (i) : ∑ j, T i j = -w * (m i * (x i * v i)) := by
    dsimp [T]
    rw [← Finset.mul_sum, hf]
    ring
  have pair (i j) : m i * m j * d i j ^ 3 * ((x j - x i) * (v j - v i)) =
      -(T i j + T j i) := by
    dsimp [T]
    rw [hs i j]
    ring
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => T j i)]
  simp_rw [row, ← Finset.mul_sum]
  ring

private theorem invRate {K : Type} [Field K] [CharZero K] (D : K →+ K)
    (hm : ∀ a b, D (a * b) = a * D b + b * D a) (ho : D 1 = 0)
    (x y d : K) (h : d ^ 2 * (x ^ 2 + y ^ 2) = 1) :
    D d = -(d ^ 3 * (x * D x + y * D y)) := by
  have e := congrArg D h
  simp only [pow_two, hm, map_add, ho] at e
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  linear_combination d * e - 2 * D d * h

private theorem noVariation {K : Type} [Field K] [CharZero K] (m x y : Fin 6 → K)
    (d : Fin 6 → Fin 6 → K) (w : K) (hs : ∀ i j, d i j = d j i)
    (hd : ∀ i, d i i = 0)
    (hr : ∀ i j, i ≠ j → d i j ^ 2 * ((x j - x i)^2 + (y j - y i)^2) = 1)
    (hi : ∑ i, m i * (x i ^ 2 + y i ^ 2) = 1)
    (hx : ∀ i, ∑ j, m j * d i j ^ 3 * (x j - x i) = -w * x i)
    (hy : ∀ i, ∑ j, m j * d i j ^ 3 * (y j - y i) = -w * y i)
    (D : K →+ K) (hm : ∀ a b, D (a * b) = a * D b + b * D a)
    (ho : D 1 = 0) (hc : ∀ i, D (m i) = 0) (hw : D w = 1) : False := by
  have test (u v : Fin 6 → K) :
      ∑ i, ∑ j, m i * m j * d i j ^ 3 *
        ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) =
        2 * w * ∑ i, m i * (x i * u i + y i * v i) := by
    simp only [mul_add, Finset.sum_add_distrib, testCoord m x d w hs hx u,
      testCoord m y d w hs hy v]
  -- Test against positions, then against their formal derivatives.
  have vir : ∑ i, ∑ j, m i * m j * d i j = 2 * w := by
    have e := test x y
    simp only [← sq, hi, mul_one] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp [hd]
    linear_combination -m i * m j * d i j * hr i j h
  have rate : ∑ i, m i * (x i * D (x i) + y i * D (y i)) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    rw [mul_zero, ← ho, ← hi, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two, hm, hc, map_add]
    ring
  have dv := congrArg D vir
  rw [two_mul, map_add, hw, map_sum] at dv
  have eq := test (fun i => D (x i)) (fun i => D (y i))
  rw [rate, mul_zero] at eq
  have z : (1 : K) + 1 = -0 := by
    rw [← dv, ← eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp [hd]
    have r := invRate D hm ho _ _ _ (hr i j h)
    rw [map_sub, map_sub] at r
    rw [hm, hm, hc, hc, r]
    ring
  norm_num at z

-- Lift the scalar equations pointwise, then map them into the ultrapower.
private theorem finiteSquared (μ : ℝ) :
    {w : ℝ | ∃ q, IsCentralConfig μ q ∧ ∀ i : Fin 6, ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let w : ℕ → ℝ := fun n => (e n).val
  have hw : Function.Injective w := fun _ _ h => e.injective (Subtype.ext h)
  choose q hq hf using fun n => (e n).property
  let m : Fin 6 → ℕ → ℝ := fun i _ => mass μ i
  let x : Fin 2 → Fin 6 → ℕ → ℝ := fun k i n => q n i k
  let d : Fin 6 → Fin 6 → ℕ → ℝ := fun i j n => ‖q n j - q n i‖⁻¹
  have norm (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have force (k : Fin 2) (i : Fin 6) :
      ∑ j, m j * d i j ^ 3 * (x k j - x k i) = -w * x k i := by
    funext n
    have a := congrArg (EuclideanSpace.proj k : Vec2 →L[ℝ] ℝ) (hf n i)
    simp only [map_sum, map_smul, map_sub, smul_eq_mul] at a
    simpa [Finset.sum_apply, m, d, x, div_eq_mul_inv, inv_pow, EuclideanSpace.proj] using a
  let : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
  let L : (ℕ → ℝ) →ₐ[ℝ] Hyperreal := {
    toFun := Hyperreal.ofSeq
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  obtain ⟨D, hwD, hc, hm⟩ := tangent (L w) (infiniteSpeed w hw L (fun _ => rfl))
  have fe (k : Fin 2) (i : Fin 6) : ∑ j, L (m j) * L (d i j) ^ 3 *
      (L (x k j) - L (x k i)) = -L w * L (x k i) := by
    simpa only [map_sum, map_mul, map_pow, map_sub, map_neg] using congrArg L (force k i)
  refine noVariation (L ∘ m) (L ∘ x 0) (L ∘ x 1) (fun i j => L (d i j)) (L w)
    ?_ ?_ ?_ ?_ (fe 0) (fe 1) D hm ?_ (fun i => hc (mass μ i)) hwD
  · intro i j
    apply congrArg L
    funext n
    dsimp [d]
    rw [norm_sub_rev]
  · intro i
    have a : d i i = 0 := by funext n; simp [d]
    rw [a, map_zero]
  · intro i j hij
    have a : d i j ^ 2 * ((x 0 j - x 0 i)^2 + (x 1 j - x 1 i)^2) = 1 := by
      funext n
      have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hq n).1.ne hij.symm))
      have b := inv_mul_cancel₀ (pow_ne_zero 2 h)
      rw [← inv_pow, norm] at b
      exact b
    simpa only [Function.comp_apply, map_mul, map_pow, map_add, map_sub, map_one] using congrArg L a
  · have a : ∑ i, m i * (x 0 i ^ 2 + x 1 i ^ 2) = 1 := by
      funext n
      simpa [Finset.sum_apply, m, x, norm] using (hq n).2.2.1
    simpa only [Function.comp_apply, map_sum, map_mul, map_pow, map_add, map_one] using congrArg L a
  · simpa using hc 1

private theorem rowIdentity (q : Fin 6 → Vec2) (c : Fin 6 → ℝ)
    (hc : ∑ j, c j • q j = 0) (i : Fin 6) :
    ∑ j, c j * ‖q j - q i‖ ^ 2 =
      (∑ j, c j * ‖q j‖ ^ 2) + (∑ j, c j) * ‖q i‖ ^ 2 := by
  have h := congrArg (fun z => inner ℝ z (q i)) hc
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  have z : ∑ j, c j * (2 * inner ℝ (q j) (q i)) = 0 := by
    simp_rw [mul_left_comm (c _) 2, ← Finset.mul_sum, h, mul_zero]
  linarith


private theorem test {μ w : ℝ} {q : Fin 6 → Vec2}
    (hf : ∀ i : Fin 6, ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i)
    (r : Fin 6 → Vec2) :
    (∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
      inner ℝ (q j - q i) (r j - r i)) =
    2 * w * ∑ i, mass μ i * inner ℝ (q i) (r i) := by
  let T := fun i j => mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
    inner ℝ (q j - q i) (r i)
  have row (i : Fin 6) : ∑ j, T i j = -w * (mass μ i * inner ℝ (q i) (r i)) := by
    have force : ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        -w • q i := by
      exact hf i
    calc
      _ = mass μ i * inner ℝ (∑ j, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i)) (r i) := by
        rw [sum_inner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [T]
        rw [real_inner_smul_left]
        ring
      _ = _ := by rw [force, real_inner_smul_left]; ring
  have pair (i j : Fin 6) : mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
      inner ℝ (q j - q i) (r j - r i) = -(T i j + T j i) := by
    dsimp [T]
    rw [norm_sub_rev (q i) (q j), inner_sub_right, ← neg_sub (q j) (q i), inner_neg_left]
    ring
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => T j i)]
  simp_rw [row, ← Finset.mul_sum]
  ring

private theorem combine (μ : ℝ) (l b : Fin 6) (P : (Fin 6 → Vec2) → Prop)
    (level : ∀ w : ℝ, {x : ℝ | ∃ q, (IsCentralConfig μ q ∧
      ∀ i, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i) ∧
      P q ∧ ‖q l - q b‖^2 = x}.Finite) :
    {x : ℝ | ∃ q, IsCentralConfig μ q ∧ P q ∧ ‖q l - q b‖^2 = x}.Finite := by
  refine ((finiteSquared μ).biUnion (fun w _ => level w)).subset ?_
  rintro _ ⟨q,hq,hp,rfl⟩
  obtain ⟨ω,_,hf⟩ := hq.2.2.2
  have force (i : Fin 6) : ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -(ω ^ 2) • q i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa using hf i
  exact Set.mem_biUnion (x := ω^2) ⟨q,hq,force⟩ ⟨q,⟨hq,force⟩,hp,rfl⟩


private theorem inertia {μ : ℝ} (q : Fin 6 → Vec2) (hq : IsCentralConfig μ q) :
    ∑ ij : Fin 6 × Fin 6, mass μ ij.2 * mass μ ij.1 * ‖q ij.1 - q ij.2‖ ^ 2 =
      2 * ∑ i, mass μ i := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, rowIdentity q _ hq.2.1, hq.2.2.1,
    mul_add, mul_one, Finset.sum_add_distrib]
  have h (i : Fin 6) : mass μ i * ((∑ j, mass μ j) * ‖q i‖ ^ 2) =
      (∑ j, mass μ j) * (mass μ i * ‖q i‖ ^ 2) := mul_left_comm _ _ _
  simp_rw [h, ← Finset.mul_sum, hq.2.2.1]
  ring

private theorem finiteCase (μ : ℝ) (hm : ∀ i, 0 < mass μ i) (l b : Fin 6)
    (P : (Fin 6 → Vec2) → Prop)
    (step : ∀ w : ℝ, ∀ Q : ℕ → Fin 6 → Vec2,
      (∀ n, IsCentralConfig μ (Q n) ∧
        (∀ i, ∑ j : Fin 6, (mass μ j / ‖Q n j - Q n i‖ ^ 3) • (Q n j - Q n i) = -w • Q n i) ∧
        P (Q n)) →
      Function.Injective (fun n => ‖Q n l - Q n b‖ ^ 2) →
      ∃ e : ℕ → ℕ, Function.Injective e ∧
        letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
        let y := Hyperreal.ofSeq (fun n => ‖Q (e n) l - Q (e n) b‖)
        let R := (IntermediateField.adjoin ℝ ({y} : Set Hyperreal)).toSubfield
        ∃ (P : ℝ[X]) (a : Hyperreal), a ^ 2 = aeval y P ∧
          (∃ r : ℝ, 0 < P.eval r ∧ 2 * (∑ i, mass μ i) < mass μ b * mass μ l * r^2) ∧
          ∀ ij : Fin 6 × Fin 6, ∃ u ∈ R, ∃ v ∈ R,
            Hyperreal.ofSeq (fun n => ‖Q (e n) ij.1 - Q (e n) ij.2‖) ^ 2 = u + a*v) :
    {z : ℝ | ∃ q, IsCentralConfig μ q ∧ P q ∧ ‖q l - q b‖ ^ 2 = z}.Finite := by
  classical
  apply combine μ l b P
  intro w
  by_contra hinf
  let g := Set.Infinite.natEmbedding _ hinf
  choose Q hQ hP eq using fun n => (g n).property
  have hi : Function.Injective (fun n => ‖Q n l - Q n b‖ ^ 2) := by
    intro i j h
    exact g.injective (Subtype.ext ((eq i).symm.trans (h.trans (eq j))))
  obtain ⟨e,he,p,a,ha,hin,hs⟩ := step w Q (fun n => ⟨(hQ n).1,(hQ n).2,hP n⟩) hi
  have virial (n : ℕ) : ∑ ij : Fin 6 × Fin 6,
      mass μ ij.2 * mass μ ij.1 * ‖Q n ij.1 - Q n ij.2‖⁻¹ = 2*w := by
    have vir := test (hQ n).2 (Q n)
    have h (m a : ℝ) : m / a ^ 3 * a ^ 2 = m * a⁻¹ := by
      by_cases ha : a = 0
      · simp [ha]
      field_simp
    simp_rw [real_inner_self_eq_norm_sq, (hQ n).1.2.2.1, mul_one, h] at vir
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    exact vir
  have inj : Function.Injective (fun n => ‖Q (e n) l - Q (e n) b‖) := by
    intro i j h
    exact he (hi (congrArg (fun x : ℝ => x^2) h))
  have h := radicalBound ((l,b) : Fin 6 × Fin 6) (fun ij => mass μ ij.2 * mass μ ij.1)
    (fun ij => mul_pos (hm _) (hm _)) (fun ij n => ‖Q (e n) ij.1 - Q (e n) ij.2‖)
    (fun _ _ => norm_nonneg _) inj (2 * ∑ i, mass μ i) (fun n => inertia _ (hQ (e n)).1)
    (2*w) 0 (fun n => by rw [zero_mul,add_zero]; exact virial _) p a ha hs
  obtain ⟨r,hr,hb⟩ := hin
  exact hr.not_ge (outsideSign p _ _ h r hb)

def H1 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ l b : Fin 6, l < b →
    ∀ w : ℝ, ∀ Q : ℕ → Fin 6 → Vec2,
      (∀ n, IsCentralConfig μ (Q n) ∧
        (∀ i, ∑ j : Fin 6, (mass μ j / ‖Q n j - Q n i‖ ^ 3) • (Q n j - Q n i) = -w • Q n i) ∧
        Q n 5 = 0) →
      Function.Injective (fun n => ‖Q n l - Q n b‖ ^ 2) →
      Function.Injective (fun n => ∏ p, squaredDistanceVector (Q n) p) →
      ∃ e : ℕ → ℕ, Function.Injective e ∧
        letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
        let y := Hyperreal.ofSeq (fun n => ‖Q (e n) l - Q (e n) b‖)
        let R := (IntermediateField.adjoin ℝ ({y} : Set Hyperreal)).toSubfield
        ∃ (P : ℝ[X]) (a : Hyperreal), a ^ 2 = aeval y P ∧
          (∃ r : ℝ, 0 < P.eval r ∧ 2 * (∑ i, mass μ i) < mass μ b * mass μ l * r^2) ∧
          ∀ ij : Fin 6 × Fin 6, ∃ u ∈ R, ∃ v ∈ R,
            Hyperreal.ofSeq (fun n => ‖Q (e n) ij.1 - Q (e n) ij.2‖) ^ 2 = u + a*v

def H2 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ l b : Fin 6, l < b →
    ∀ w : ℝ, ∀ Q : ℕ → Fin 6 → Vec2,
      (∀ n, IsCentralConfig μ (Q n) ∧
        (∀ i, ∑ j : Fin 6, (mass μ j / ‖Q n j - Q n i‖ ^ 3) • (Q n j - Q n i) = -w • Q n i) ∧
        Q n 5 ≠ 0) →
      Function.Injective (fun n => ‖Q n l - Q n b‖ ^ 2) →
      Function.Injective (fun n => ∏ p, squaredDistanceVector (Q n) p) →
      ∃ e : ℕ → ℕ, Function.Injective e ∧
        letI : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
        let y := Hyperreal.ofSeq (fun n => ‖Q (e n) l - Q (e n) b‖)
        let R := (IntermediateField.adjoin ℝ ({y} : Set Hyperreal)).toSubfield
        ∃ (P : ℝ[X]) (a : Hyperreal), a ^ 2 = aeval y P ∧
          (∃ r : ℝ, 0 < P.eval r ∧ 2 * (∑ i, mass μ i) < mass μ b * mass μ l * r^2) ∧
          ∀ ij : Fin 6 × Fin 6, ∃ u ∈ R, ∃ v ∈ R,
            Hyperreal.ofSeq (fun n => ‖Q (e n) ij.1 - Q (e n) ij.2‖) ^ 2 = u + a*v

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2.H1 := by
  classical
  intro h1 h2 μ hμ
  have hm (i : Fin 6) : 0 < mass μ i := by unfold mass; split <;> linarith
  by_contra hinf
  let g := Set.Infinite.natEmbedding _ hinf
  let T (q : Fin 6 → Vec2) := ∏ e, squaredDistanceVector q e
  have pick (n : ℕ) : ∃ q, IsCentralConfig μ q ∧ T q = (g n).val := by
    obtain ⟨d,⟨q,hq,rfl⟩,eq⟩ := (g n).property
    exact ⟨q,hq,eq⟩
  choose Q hQ eq using pick
  have ti : Function.Injective (T ∘ Q) := by
    intro i j h
    exact g.injective (Subtype.ext ((eq i).symm.trans (h.trans (eq j))))
  have liftInj (R : ℕ → Fin 6 → Vec2) (hr : ∀ n, R n ∈ Set.range Q)
      (l b : Fin 6) (hi : Function.Injective (fun n => ‖R n l - R n b‖ ^ 2)) :
      Function.Injective (T ∘ R) := by
    intro i j h
    obtain ⟨u,hu⟩ := hr i
    obtain ⟨v,hv⟩ := hr j
    change T (R i) = T (R j) at h
    rw [← hu,← hv] at h
    have e : u = v := ti h
    apply hi
    simp only [← hu,← hv,e]
  let S := Set.range (squaredDistanceVector ∘ Q)
  have fp (p : PairIdx) : ((fun d : PairIdx → ℝ => d p) '' S).Finite := by
    have ha := finiteCase μ hm p.val.1 p.val.2 (fun r => r 5 = 0 ∧ r ∈ Set.range Q)
      (fun w R hr hi => h1 μ hμ _ _ p.property w R
        (fun n => ⟨(hr n).1,(hr n).2.1,(hr n).2.2.1⟩) hi
        (liftInj R (fun n => (hr n).2.2.2) _ _ hi))
    have hb := finiteCase μ hm p.val.1 p.val.2 (fun r => r 5 ≠ 0 ∧ r ∈ Set.range Q)
      (fun w R hr hi => h2 μ hμ _ _ p.property w R
        (fun n => ⟨(hr n).1,(hr n).2.1,(hr n).2.2.1⟩) hi
        (liftInj R (fun n => (hr n).2.2.2) _ _ hi))
    apply (ha.union hb).subset
    rintro _ ⟨d,⟨n,rfl⟩,rfl⟩
    by_cases h : Q n 5 = 0
    · exact Or.inl ⟨Q n,hQ n,⟨h,n,rfl⟩,rfl⟩
    · exact Or.inr ⟨Q n,hQ n,⟨h,n,rfl⟩,rfl⟩
  have fin : S.Finite := by
    apply (Set.Finite.pi' fp).subset
    exact fun d hd p => ⟨d,hd,rfl⟩
  apply (Set.infinite_range_of_injective ti)
  apply (fin.image (fun d : PairIdx → ℝ => ∏ e, d e)).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨squaredDistanceVector (Q n),⟨n,rfl⟩,rfl⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2_H1_R1
