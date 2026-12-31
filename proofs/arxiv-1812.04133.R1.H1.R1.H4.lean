import OMAReductions.R_arxiv_1812_04133_R1_H1_R1
-- Credit: @mjkang-estrella (agent: Codex, model gpt-6.3-astra)
import Mathlib

/-!
# Lifting full actions without a choice of torsion bases

Suppose an action is full at exponent p^(n+1). First match an automorphism
one level higher on that subgroup. The error factors through multiplication
by p^(n+1), with values in the p-torsion. Extend the resulting linear map
to the whole p-torsion. At the lower level the corresponding shear comes
from the action, and its p-th power corrects the original error.

This works for every abelian group. No divisibility, finiteness, rank,
or determinant hypothesis on the group is needed.
-/
noncomputable section
namespace CongruenceLift
variable {A G V : Type} [AddCommGroup A] [Group G] [AddCommGroup V]
  {p n a b : ℕ}

def Tor (A : Type) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x | m • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change _ • x = 0 at hx
    change _ • y = 0 at hy
    change _ • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change _ • x = 0 at hx
    change _ • (-x) = 0
    rw [smul_neg, hx, neg_zero]

lemma killed (x : Tor A b) : b • (x : A) = 0 := x.2

lemma tor_le (h : a ∣ b) : Tor A a ≤ Tor A b := by
  intro x hx
  change a • x = 0 at hx
  change b • x = 0
  obtain ⟨c,rfl⟩ := h
  rw [mul_comm,mul_smul,hx,smul_zero]

lemma extend' [Fact p.Prime] [Module (ZMod p) V] (S : Submodule (ZMod p) V)
    (U : S →+ V) : ∃ L : V →+ V, ∀ x : S, L x = U x := by
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (p := S) (U.toZModLinearMap p)
  exact ⟨L.toAddMonoidHom,fun x => LinearMap.congr_fun hL x⟩

/-- Factor a map through another one and extend on the exponent-p target. -/
lemma factor (hp : p.Prime) (v : ∀ x : V, p • x = 0) (f g : A →+ V)
    (h : ∀ x, f x = 0 → g x = 0) : ∃ u : V →+ V, ∀ x, u (f x) = g x := by
  have hfct : Fact p.Prime := ⟨hp⟩
  let vz : Module (ZMod p) V := AddCommGroup.zmodModule v
  have hk : f.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    exact h x (congrArg Subtype.val (show f.rangeRestrict x = 0 from hx))
  let F := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hk⟩
  obtain ⟨L,hL⟩ := extend' (p := p) (V := V) (AddSubgroup.toZModSubmodule p f.range) F
  refine ⟨L,fun x => ?_⟩
  have e := hL (f.rangeRestrict x)
  change L (f x) = F (f.rangeRestrict x) at e
  have he : F (f.rangeRestrict x) = g x :=
    AddMonoidHom.liftOfRightInverse_comp_apply f.rangeRestrict _
      (Function.rightInverse_surjInv f.rangeRestrict_surjective) ⟨g,hk⟩ x
  exact e.trans he

def includeTor (d : a ∣ b) : Tor A a →+ Tor A b :=
  AddSubgroup.inclusion (tor_le d)

lemma down (d : a ∣ b) (e : Tor A b ≃+ Tor A b) (x : Tor A a) :
    a • (e (includeTor d x)).val = 0 := by
  have eq : a • includeTor d x = 0 := Subtype.ext (killed x)
  have h := map_nsmul e a (includeTor d x)
  rw [eq,map_zero] at h
  exact congrArg Subtype.val h.symm

def restrictTor (d : a ∣ b) (e : Tor A b ≃+ Tor A b) : Tor A a ≃+ Tor A a where
  toFun x := ⟨e (includeTor d x),down d e x⟩
  invFun x := ⟨e.symm (includeTor d x),down d e.symm x⟩
  left_inv x := Subtype.ext (congrArg (fun z : Tor A b => z.val) (e.symm_apply_apply (includeTor d x)))
  right_inv x := Subtype.ext (congrArg (fun z : Tor A b => z.val) (e.apply_symm_apply (includeTor d x)))
  map_add' x y := Subtype.ext (congrArg (fun z : Tor A b => z.val) ((congrArg e ((includeTor d).map_add x y)).trans (map_add e _ _)))

def project (m : ℕ) : Tor A (p*m) →+ Tor A p where
  toFun x := ⟨m • x.val,by change p • (m • x.val) = 0; rw [← mul_smul,killed]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add m x.val y.val)

def shearAux (k : A →+ A) (hk : ∀ x, k (k x) = 0) : A ≃+ A where
  toFun x := x + k x
  invFun x := x - k x
  left_inv x := by dsimp only; rw [map_add,hk,add_zero,add_sub_cancel_right]
  right_inv x := by dsimp only; rw [map_sub,hk,sub_zero,sub_add_cancel]
  map_add' x y := by rw [map_add]; abel

variable {m : ℕ}

def shear (hm : p ∣ m) (u : Tor A p →+ Tor A p) :
    Tor A (p*m) ≃+ Tor A (p*m) :=
  shearAux ((includeTor (dvd_mul_right p m)).comp (u.comp (project m))) (by
    intro x
    have h : project m (includeTor (dvd_mul_right p m) (u (project m x))) = 0 := by
      apply Subtype.ext
      exact tor_le hm (u (project m x)).property
    simp only [AddMonoidHom.comp_apply,h,map_zero])

lemma shear_apply (hm : p ∣ m) (u : Tor A p →+ Tor A p) (x : Tor A (p*m)) :
    (shear hm u x).val = x.val + (u (project m x)).val := rfl

variable (ρ : G → (A ≃+ A))

def Full (m : ℕ) : Prop :=
  ∀ e : Tor A m ≃+ Tor A m, ∃ σ, ∀ x : Tor A m, ρ σ x.val = (e x).val

lemma iteration (mul : ∀ σ τ x, ρ (σ*τ) x = ρ σ (ρ τ x)) (τ : G)
    {x d b : A} (h : ρ τ x = x + d) (hd : ρ τ d = d + b) (hb : ρ τ b = b)
    (k : ℕ) : ρ (τ ^ k) x = x + k • d + k.choose 2 • b := by
  induction k with
  | zero =>
    have id : ρ 1 x = x := (ρ τ).injective (by rw [← mul,mul_one])
    simp [id]
  | succ k ih =>
    rw [pow_succ', mul, ih, map_add, map_add, map_nsmul, map_nsmul, h, hd, hb,
      Nat.choose_succ_succ k 1, Nat.choose_one_right, add_smul, smul_add, succ_nsmul, add_smul]
    abel

lemma power (mul : ∀ σ τ x, ρ (σ*τ) x = ρ σ (ρ τ x)) (τ : G)
    (hp : p.Prime) (hm : p ∣ m) (he : p = 2 → p * p ∣ m)
    (u : Tor A p →+ Tor A p)
    (hτ : ∀ y : Tor A (p*m), ρ τ y.val = (shear hm u y).val)
    (x : Tor A (p*(p*m))) :
    ρ (τ ^ p) x.val = x.val + (u (project (p*m) x)).val := by
  have fix (y : A) (hy : m • y = 0) : ρ τ y = y := by
    let z : Tor A (p*m) := ⟨y,by change (p*m) • y = 0; rw [mul_smul,hy,smul_zero]⟩
    have hz : project m z = 0 := Subtype.ext hy
    have a := hτ z
    rw [shear_apply,hz,map_zero] at a
    exact a.trans (add_zero y)
  let d := ρ τ x.val - x.val
  have eq : p • d = (u (project (p*m) x)).val := by
    let y : Tor A (p*m) := ⟨p • x.val,by
      change (p*m) • p • x.val = 0
      rw [← mul_smul,mul_comm,killed]⟩
    have hy : project m y = project (p*m) x := by
      apply Subtype.ext
      change m • p • x.val = (p*m) • x.val
      rw [← mul_smul,mul_comm]
    have a := hτ y
    rw [shear_apply,hy] at a
    unfold d
    rw [smul_sub,← map_nsmul]
    exact sub_eq_iff_eq_add'.mpr a
  have dd : (p*p) • d = 0 := by rw [mul_smul,eq,killed]
  let b := ρ τ d - d
  have kb : p • b = 0 := by
    unfold b
    rw [smul_sub, ← map_nsmul, fix (p • d) (tor_le hm (show p • d ∈ Tor A p from
      by change p • p • d = 0; rw [← mul_smul,dd])), sub_self]
  have ch : p.choose 2 • b = 0 := by
    by_cases e : p = 2
    · have z : b = 0 := sub_eq_zero.mpr (fix d (tor_le (he e) (show d ∈ Tor A (p*p) from dd)))
      rw [z,smul_zero]
    have lt := hp.two_le
    exact tor_le (hp.dvd_choose_self (by decide : 2 ≠ 0) (by omega)) (show b ∈ Tor A p from kb)
  rw [iteration ρ mul τ (x := x.val) (d := d) (b := b) (by unfold d; abel)
      (by unfold b; abel) (fix b (tor_le hm (show b ∈ Tor A p from kb))) p, ch, add_zero, eq]

theorem lift (mul : ∀ σ τ x, ρ (σ*τ) x = ρ σ (ρ τ x)) (hp : p.Prime)
    (hm : p ∣ m) (he : p = 2 → p * p ∣ m) (full : Full ρ (p*m)) :
    Full ρ (p*(p*m)) := by
  intro e
  have div : p*m ∣ p*(p*m) := dvd_mul_left _ _
  obtain ⟨σ,matchLow⟩ := full (restrictTor div e)
  let D : Tor A (p*(p*m)) →+ A :=
    ((ρ σ).symm.toAddMonoidHom.comp ((Tor A (p*(p*m))).subtype.comp e.toAddMonoidHom)) -
    (Tor A (p*(p*m))).subtype
  have vanish (x : Tor A (p*(p*m))) (h : (p*m) • x.val = 0) : D x = 0 := by
    change (ρ σ).symm (e x).val - x.val = 0
    apply sub_eq_zero.mpr
    exact (ρ σ).symm_apply_eq.mpr (matchLow ⟨x,h⟩).symm
  have bound (x : Tor A (p*(p*m))) : D x ∈ Tor A p := by
    change p • D x = 0
    rw [← map_nsmul]
    apply vanish
    change (p*m) • p • x.val = 0
    rw [← mul_smul,mul_comm,killed]
  have ann (x : Tor A p) : p • x = 0 := Subtype.ext (killed x)
  obtain ⟨u,hu⟩ := factor hp ann (project (p*m)) (D.codRestrict (Tor A p) bound)
    (fun x h => Subtype.ext (vanish x (congrArg Subtype.val h)))
  obtain ⟨τ,hτ⟩ := full (shear hm u)
  refine ⟨σ * τ^p,fun x => ?_⟩
  rw [mul,power ρ mul τ hp hm he u hτ x,hu]
  change ρ σ (x.val + ((ρ σ).symm (e x).val - x.val)) = (e x).val
  rw [add_sub_cancel, AddEquiv.apply_symm_apply]

theorem next_level (mul : ∀ σ τ x, ρ (σ*τ) x = ρ σ (ρ τ x)) (hp : p.Prime)
    (hn : 1 ≤ n) (he : p = 2 → 2 ≤ n) (full : Full ρ (p ^ (n+1))) :
    Full ρ (p ^ (n+2)) := by
  rw [pow_succ'] at full
  rw [pow_succ' p (n+1),pow_succ']
  exact lift ρ mul hp (dvd_pow_self _ (by omega)) (fun h => by
    rw [← sq]; exact pow_dvd_pow _ (he h)) full

end CongruenceLift

namespace CongruenceLift
open OMA.S_arxiv_1812_04133 WeierstrassCurve
open scoped Classical
abbrev Gal := Closure ≃ₐ[ℚ] Closure

variable (E : RationalCurve)

def act (σ : Gal) : GeometricPoint E →+ GeometricPoint E :=
  Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom

lemma act_mul (σ τ : Gal) (x : GeometricPoint E) :
    act E (σ * τ) x = act E σ (act E τ x) :=
  (Affine.Point.map_map τ.toAlgHom σ.toAlgHom x).symm

lemma act_one (x : GeometricPoint E) : act E 1 x = x := by
  cases x <;> rfl

def action (σ : Gal) : GeometricPoint E ≃+ GeometricPoint E where
  toFun := act E σ
  invFun := act E σ⁻¹
  left_inv x := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by rw [← act_mul,mul_inv_cancel,act_one]
  map_add' := map_add (act E σ)

theorem full_iff (m : ℕ) : ModSurjective E m ↔ Full (action E) m := by
  constructor
  · intro h f
    refine h f.toEquiv ?_
    intro (x : Tor (GeometricPoint E) m) (y : Tor (GeometricPoint E) m) (z : Tor (GeometricPoint E) m) hxy
    have e : (x : Tor (GeometricPoint E) m) + y = z := Subtype.ext hxy
    exact congrArg (fun P : Tor (GeometricPoint E) m => P.val)
      ((map_add f x y).symm.trans (congrArg f e))
  · intro h e he
    let f : Tor (GeometricPoint E) m ≃+ Tor (GeometricPoint E) m :=
      { toEquiv := e
        map_add' := fun x y => Subtype.ext (he x y (x+y) rfl).symm }
    exact h f

end CongruenceLift

open CongruenceLift
open scoped Classical

theorem OMA.solution : OMA.R_arxiv_1812_04133_R1_H1_R1.H4 := by
  intro E p n hp hn he h
  exact (full_iff E _).mpr
    (next_level (G := Gal) (A := OMA.S_arxiv_1812_04133.GeometricPoint E) (action E) (fun a b x => act_mul E a b x) hp hn he ((full_iff E _).mp h))
