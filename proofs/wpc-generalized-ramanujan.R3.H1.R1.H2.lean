import OMAReductions.R_wpc_generalized_ramanujan_R3_H1_R1
import Mathlib

/-!
# The top spherical operator is a central translation

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
Choose an idele equal to a uniformizer at v and one elsewhere.
For any h in this double coset, the entries of h⁻¹ times that
scalar are integral. Its determinant is a unit, so the adjugate
formula gives the reverse inclusion. Thus a single coset suffices.
-/
open OMA.S_wpc_generalized_ramanujan
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace LocalHecke

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : HeightOneSpectrum (𝓞 K)}

def eval (v : HeightOneSpectrum (𝓞 K)) : Adeles K →+* v.adicCompletion K where
  toFun a := a.2 v
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem one (v : HeightOneSpectrum (𝓞 K)) :
    localMatrix v (1 : GLA K n) = 1 := (eval v).mapMatrix.map_one

theorem product (h : GLA K n) :
    localMatrix v h⁻¹ * localMatrix v h = 1 := by
  change (eval v).mapMatrix h.inv * (eval v).mapMatrix h.val = 1
  rw [← map_mul,h.inv_val,map_one]

theorem adj_integral (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (integ : ∀ i j, Valued.v (A i j) ≤ 1) (i j : Fin n) :
    Valued.v (A.adjugate i j) ≤ 1 := by
  let R := v.adicCompletionIntegers K
  let B : Matrix (Fin n) (Fin n) R := fun p q => ⟨A p q,integ p q⟩
  have e : B.adjugate.map R.subtype = A.adjugate := R.subtype.map_adjugate B
  rw [← e]
  exact (B.adjugate i j).property

theorem integer_inverse {h : GLA K n}
    (integ : ∀ i j, Valued.v (localMatrix v h i j) ≤ 1)
    (unit : Valued.v (localMatrix v h).det = 1) :
    ∀ i j, Valued.v (localMatrix v h⁻¹ i j) ≤ 1 := by
  have e : (localMatrix v h).det • localMatrix v h⁻¹ = (localMatrix v h).adjugate := by
    calc
      _ = localMatrix v h⁻¹ * ((localMatrix v h).det • (1 : Matrix (Fin n) (Fin n) _)) := by
        rw [Matrix.mul_smul,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_adjugate,← Matrix.mul_assoc,product,Matrix.one_mul]
  intro i j
  have aux := adj_integral (v := v) _ integ i j
  rw [← e,Matrix.smul_apply,smul_eq_mul,map_mul,unit,one_mul] at aux
  exact aux

def spike (v : HeightOneSpectrum (𝓞 K)) (t : v.adicCompletion K) : Adeles K :=
  1 + finiteSingle v (t - 1)

theorem spike_here (t : v.adicCompletion K) : eval v (spike v t) = t := by
  rw [spike,map_add,map_one]
  change 1 + RestrictedProduct.single
    (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletionIntegers K) v (t-1) v = t
  rw [RestrictedProduct.single_eq_same]
  ring

theorem spike_there {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v)
    (t : v.adicCompletion K) : eval w (spike v t) = 1 := by
  rw [spike,map_add,map_one]
  change 1 + RestrictedProduct.single
    (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletionIntegers K) v (t-1) w = 1
  rw [RestrictedProduct.single_eq_of_ne _ _ hw,add_zero]

def arch (K : Type) [Field K] [NumberField K] : Adeles K →+* InfiniteAdeleRing K where
  toFun a := a.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem spike_arch (t : v.adicCompletion K) : arch K (spike v t) = 1 := by
  rw [spike,map_add,map_one]
  exact add_zero _

theorem spike_mul {t u : v.adicCompletion K} (h : t * u = 1) :
    spike v t * spike v u = 1 := by
  refine Prod.ext ?_ (FiniteAdeleRing.ext K fun w => ?_)
  · change arch K (_ * _) = _
    rw [map_mul,spike_arch,spike_arch,one_mul]
    rfl
  · change eval w (_ * _) = _
    by_cases e : w = v
    · subst w
      rw [map_mul,spike_here,spike_here,h]
      rfl
    · rw [map_mul,spike_there e,spike_there e,one_mul]
      rfl

def idele {t : v.adicCompletion K} (ht : t ≠ 0) : (Adeles K)ˣ :=
  ⟨spike v t,spike v t⁻¹,spike_mul (mul_inv_cancel₀ ht),spike_mul (inv_mul_cancel₀ ht)⟩

def center (n : ℕ) (z : (Adeles K)ˣ) : GLA K n :=
  Units.map (Matrix.scalar (Fin n) : Adeles K →+* _).toMonoidHom z

theorem center_component {F : Type} [CommRing F] (f : Adeles K →+* F) (z : (Adeles K)ˣ) :
    f.mapMatrix (center n z).val = f z.val • (1 : Matrix (Fin n) (Fin n) F) := by
  ext i j
  change f (Matrix.scalar (Fin n) z.val i j) = _
  by_cases e : i = j <;> simp [Matrix.scalar_apply,e]

theorem inv_center (z : (Adeles K)ˣ) : (center n z)⁻¹ = center n z⁻¹ := rfl

theorem idele_here {t : v.adicCompletion K} (ht : t ≠ 0) :
    localMatrix v (center n (idele ht)) = t • (1 : Matrix (Fin n) (Fin n) _) := by
  change (eval v).mapMatrix _ = _
  rw [center_component]
  exact congrArg (fun u => u • (1 : Matrix (Fin n) (Fin n) _)) (spike_here t)

theorem idele_inv_here {t : v.adicCompletion K} (ht : t ≠ 0) :
    localMatrix v (center n (idele ht))⁻¹ = t⁻¹ • (1 : Matrix (Fin n) (Fin n) _) := by
  rw [inv_center]
  change (eval v).mapMatrix _ = _
  rw [center_component]
  exact congrArg (fun u => u • (1 : Matrix (Fin n) (Fin n) _)) (spike_here t⁻¹)

theorem supported {t : v.adicCompletion K} (ht : t ≠ 0) :
    IsSupportedAt v (center n (idele ht)) := by
  constructor
  · intro i j
    have h := center_component (n := n) (arch K) (idele ht)
    rw [show arch K (idele ht).val = 1 from spike_arch t,one_smul] at h
    exact congrFun (congrFun h i) j
  · intro w hw
    change (eval w).mapMatrix _ = _
    rw [center_component,show eval w (idele ht).val = 1 from spike_there hw t,one_smul]

theorem component_mul (v : HeightOneSpectrum (𝓞 K)) (a b : GLA K n) :
    localMatrix v (a*b) = localMatrix v a * localMatrix v b :=
  map_mul (eval v).mapMatrix _ _

theorem support_div {d h : GLA K n} (hd : IsSupportedAt v d) (hh : IsSupportedAt v h) :
    IsSupportedAt v (d⁻¹*h) := by
  constructor
  · have ld : (arch K).mapMatrix d.val = (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) :=
      funext fun i => funext (hd.1 i)
    have lh : (arch K).mapMatrix h.val = (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) :=
      funext fun i => funext (hh.1 i)
    have li := map_mul (arch K).mapMatrix d.inv d.val
    rw [d.inv_val,map_one,ld,mul_one] at li
    have p := map_mul (arch K).mapMatrix d.inv h.val
    rw [lh,mul_one,← li] at p
    exact fun i j => congrFun (congrFun p i) j
  · intro w e
    rw [component_mul,hh.2 w e,← hd.2 w e,product,hd.2 w e]

theorem in_last {t : v.adicCompletion K} (ht : t ≠ 0)
    (htv : Valued.v t = WithZero.exp (-1 : ℤ)) :
    IsInHeckeDoubleCosetAt v n (center n (idele ht)) := by
  refine ⟨supported ht,?_,?_,?_⟩
  · intro i j
    rw [idele_here,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split
    · rw [mul_one,htv,← WithZero.exp_zero,WithZero.exp_le_exp]
      norm_num
    · simp
  · intro i j
    rw [idele_inv_here,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split
    · rw [mul_one,map_inv₀,htv,WithZero.exp_neg,inv_inv]
    · simp
  · rw [idele_here,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,
      map_pow,htv,← WithZero.exp_nsmul]
    simp

theorem last_reps {t : v.adicCompletion K} (ht : t ≠ 0)
    (htv : Valued.v t = WithZero.exp (-1 : ℤ)) :
    IsHeckeCosetReps v n ({center n (idele ht)} : Finset (GLA K n)) := by
  let d := center n (idele ht)
  have hd : IsInHeckeDoubleCosetAt v n d := in_last ht htv
  constructor
  · intro r hr
    rw [Finset.mem_singleton] at hr
    exact hr.symm ▸ hd
  intro h hh
  have b : ∀ i j, Valued.v (localMatrix v (h⁻¹*d) i j) ≤ 1 := by
    intro i j
    rw [component_mul,show localMatrix v d = _ from idele_here ht,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,map_mul,htv]
    apply le_trans (mul_le_mul_right (hh.2.2.1 i j) _)
    rw [← WithZero.exp_add,neg_add_cancel,WithZero.exp_zero]
  have e : Valued.v (localMatrix v (h⁻¹*d)).det = 1 := by
    rw [component_mul,Matrix.det_mul,map_mul,hd.2.2.2,← hh.2.2.2,← map_mul,
      ← Matrix.det_mul,product,Matrix.det_one,map_one]
  have c := integer_inverse b e
  rw [mul_inv_rev,inv_inv] at c
  refine ⟨d,⟨Finset.mem_singleton_self _,support_div hd.1 hh.1,c,?_⟩,
    fun r hr => Finset.mem_singleton.mp hr.1⟩
  rw [mul_inv_rev,inv_inv]
  exact b

theorem unit_last {φ : GLA K n → ℂ} {ω : (Adeles K)ˣ → ℂ} {c : ℕ → ℂ}
    (f : IsUnitaryCuspForm φ ω) (e : IsSphericalHeckeEigenformAt φ v c) : ‖c n‖ = 1 := by
  obtain ⟨t,hv⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  have ht : t ≠ 0 := by
    intro z
    rw [z,map_zero] at hv
    exact WithZero.exp_pos.ne' hv.symm
  obtain ⟨g,hg⟩ := f.1
  have p := e.2 n (le_refl _) _ (last_reps ht hv) g
  rw [Finset.sum_singleton] at p
  have eq : g * center n (idele ht) = center n (idele ht) * g := by
    apply Units.ext
    change g.val * Matrix.scalar (Fin n) _ = Matrix.scalar (Fin n) _ * g.val
    rw [Matrix.scalar_apply,← Matrix.smul_eq_mul_diagonal,← Matrix.smul_eq_diagonal_mul]
  rw [eq] at p
  have h : c n = ω (idele ht) :=
    mul_right_cancel₀ hg (p.symm.trans (f.2.2.2.2.2.1 (idele ht) g))
  rw [h,f.2.2.2.2.1]

end LocalHecke
end

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R3_H1_R1.H2 := by
  intro K _ _ n ω φ f v c e
  exact LocalHecke.unit_last f e
