import OMAStatements.S_mo_378037
import Mathlib

/-!
# One cyclic lift and a matrix frame for maximal abelian subgroups

In the linear part, projective commutation allows scalar commutators.
For every element in the slice, conjugation by the supplied matrices
gives a simultaneous eigencharacter. This character must occur on a
supplied matrix: subtract the offending eigenvalue from a conjugation
operator to eliminate any wrong choice from the span. Dividing by a
matrix with matching character leaves ordinary commutation with the
whole span. This proves that the slice itself is abelian projectively.

For completeness start from an arbitrary maximal abelian subgroup.
Lift one generator of its cyclic image and take a matrix basis from
the preimage of its linear part, including the identity. The slice
contains the whole linear kernel, so the abelian row already contains
the given subgroup and must coincide with it.
-/

namespace Collineations
open OMA.S_mo_378037 Matrix
noncomputable section
variable {K H : Type} [Field K] [Group H] {φ : H →* MulAut (P K)}

def conjM (a : L K) (x : Mat K) := mat a * x * mat a⁻¹

lemma eigen {a x : L K} (h : Commute (image φ a) (image φ x)) :
    ∃ c : K, conjM a (mat x) = c • mat x := by
  have e : ProjGenLinGroup.mk (x*a) = ProjGenLinGroup.mk (a*x) := by
    apply SemidirectProduct.inl_injective (φ:=φ)
    rw [map_mul,map_mul,map_mul,map_mul]
    exact h.symm.eq
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp e
  have c := congrArg mat hu
  simp only [mat,GeneralLinearGroup.coe_mul,GeneralLinearGroup.coe_scalar,
    scalar_apply,←Matrix.smul_one_eq_diagonal,Matrix.mul_smul,mul_one] at c
  refine ⟨u.val,?_⟩
  unfold conjM mat
  rw [← c,smul_mul_assoc,mul_assoc,Units.mul_inv,mul_one]

lemma discard {B : Finset (L K)} {a b : L K} {c : K}
    (h : ∀ z ∈ B, Commute (image φ a) (image φ z))
    (hb : conjM a (mat b) = c • mat b) (v : Mat K)
    (hv : v ∈ Submodule.span K (mat '' insert b (B : Set (L K)))) :
    conjM a v - c • v ∈ Submodule.span K (mat '' (B:Set (L K))) := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,rfl⟩ := hy
    rcases hz with rfl|hz
    · rw [hb,sub_self];exact Submodule.zero_mem _
    · obtain ⟨d,hd⟩ := eigen (h z hz)
      rw [hd,←sub_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hz))
  | zero => simp [conjM]
  | add x y _ _ u v =>
    rw [show conjM a (x+y) = conjM a x + conjM a y by simp [conjM,mul_add,add_mul],
      smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ u v
  | smul r x _ u =>
    rw [show conjM a (r • x) = r • conjM a x by
      rw [conjM,Matrix.mul_smul,smul_mul_assoc];rfl,smul_comm c r,←smul_sub]
    exact Submodule.smul_mem _ _ u

/-- Every joint eigenline in this span has the same character as some
supplied line. Subtract one multiple of the identity operator to remove
each line with the wrong character. -/
lemma locate {B : Finset (L K)} {x : L K}
    (pair : ∀ a ∈ B, ∀ b ∈ B, Commute (image φ a) (image φ b))
    (chi : L K → K) (hx : ∀ a ∈ B, conjM a (mat x) = chi a • mat x)
    (S : Finset (L K)) (sub : S ⊆ B)
    (inS : mat x ∈ Submodule.span K (mat '' (S : Set (L K)))) :
    ∃ b ∈ S, ∀ a ∈ B, conjM a (mat b) = chi a • mat b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : mat x = 0 := by simpa using inS
    exact (x.ne_zero e).elim
  | @insert b S _ ih =>
    by_cases ok : ∀ a ∈ B, conjM a (mat b) = chi a • mat b
    · exact ⟨b,Finset.mem_insert_self _ _,ok⟩
    push Not at ok
    obtain ⟨a,ha,bad⟩ := ok
    obtain ⟨d,hd⟩ := eigen (pair a ha b (sub (Finset.mem_insert_self _ _)))
    have ne : chi a - d ≠ 0 := sub_ne_zero.mpr (fun e => bad (e.symm ▸ hd))
    have ss : S ⊆ B := (Finset.subset_insert _ _).trans sub
    rw [Finset.coe_insert] at inS
    have u := discard (fun z hz => pair a ha z (ss hz)) hd _ inS
    rw [hx a ha,←sub_smul] at u
    obtain ⟨z,hz,h⟩ := ih ss ((Submodule.smul_mem_iff _ ne).mp u)
    exact ⟨z,Finset.mem_insert_of_mem hz,h⟩

end
end Collineations

namespace Collineations
open OMA.S_mo_378037 Matrix
noncomputable section
variable {K H : Type} [Field K] [Group H] {φ : H →* MulAut (P K)}

lemma unroll {a x : L K} {c : K} (h : conjM a (mat x) = c • mat x) :
    mat a * mat x = c • (mat x * mat a) := by
  have u := congrArg (fun z => z * mat a) h
  simp only [conjM,mat,mul_assoc,Units.inv_mul,mul_one,smul_mul_assoc] at u
  exact u

lemma ratio {a x b : L K} {c : K} (hx : conjM a (mat x) = c • mat x)
    (hb : conjM a (mat b) = c • mat b) : Commute a (x*b⁻¹) := by
  let z := x*b⁻¹
  have zb : mat z * mat b = mat x := by
    change mat (x*b⁻¹*b) = _
    rw [inv_mul_cancel_right]
  have e : a*z*b = z*a*b := by
    apply Units.ext
    change mat a * mat z * mat b = mat z * mat a * mat b
    rw [mul_assoc,zb,unroll hx,mul_assoc,unroll hb,Matrix.mul_smul,←mul_assoc,zb]
  exact mul_right_cancel e

lemma ordinary {B : Finset (L K)} {z y : L K} (h : ∀ a ∈ B, Commute a z)
    (hy : mat y ∈ Submodule.span K (mat '' (B:Set (L K)))) : Commute z y := by
  have d {v : Mat K} (p : v ∈ Submodule.span K (mat '' (B:Set (L K)))) :
      mat z * v = v * mat z := by
    induction p using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,ha,rfl⟩ := hv
      exact congrArg mat (h a ha).symm.eq
    | zero => simp
    | add c d _ _ hc hd => rw [mul_add,add_mul,hc,hd]
    | smul r x _ ih => rw [Matrix.mul_smul,smul_mul_assoc,ih]
  exact Units.ext (d hy)

lemma together {B : Finset (L K)} {x y : L K}
    (pair : ∀ a ∈ B, ∀ b ∈ B, Commute (image φ a) (image φ b))
    (hx : mat x ∈ Submodule.span K (mat '' (B:Set (L K))))
    (hy : mat y ∈ Submodule.span K (mat '' (B:Set (L K))))
    (cx : ∀ a ∈ B, Commute (image φ a) (image φ x))
    (cy : ∀ a ∈ B, Commute (image φ a) (image φ y)) :
    Commute (image φ x) (image φ y) := by
  choose! chi hc using fun a ha => eigen (cx a ha)
  obtain ⟨b,hb,h⟩ := locate pair chi hc B (fun _ v => v) hx
  have u := ordinary (fun a ha => ratio (hc a ha) (h a ha)) hy
  have v := (u.map (image φ)).mul_left (cy b hb)
  rwa [←map_mul,inv_mul_cancel_right] at v

lemma slice_comm {t : G φ} {B : Finset (L K)} (v : valid φ t B)
    {x y : G φ} (hx : x ∈ slice φ t B) (hy : y ∈ slice φ t B) : Commute x y := by
  obtain ⟨a,rfl,ma,_,ca⟩ := hx
  obtain ⟨b,rfl,mb,_,cb⟩ := hy
  exact together v.2.2.2 ma mb ca cb

end
end Collineations

namespace Collineations
open OMA.S_mo_378037
noncomputable section
variable {K H : Type} [Field K] [Group H] {φ : H →* MulAut (P K)}

lemma propagate {S : Set (G φ)} {x : G φ} (cx : ∀ y ∈ S, Commute x y) :
    ∀ y ∈ Subgroup.closure S, Commute x y := by
  have h : Subgroup.closure S ≤ Subgroup.centralizer {x} := by
    refine (Subgroup.closure_le _).mpr ?_
    intro y hy
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    exact cx y hy
  exact fun y hy => Subgroup.mem_centralizer_iff.mp (h hy) x rfl

lemma gen {S : Set (G φ)} (p : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    abelian φ (Subgroup.closure S) := by
  intro x hx
  exact propagate (fun y hy => (propagate (p y hy) x hx).symm)

lemma row_ab {t : G φ} {B : Finset (L K)} (v : valid φ t B) : abelian φ (row φ t B) := by
  apply gen
  intro x hx y hy
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact Commute.refl _
  · obtain ⟨_,_,_,c,_⟩ := hy
    exact c
  · obtain ⟨_,_,_,c,_⟩ := hx
    exact c.symm
  · exact slice_comm v hx hy

lemma kept {t : G φ} {B : Finset (L K)} (h : maximalAbelian φ (row φ t B)) :
    keep φ t B := by
  intro x hx
  have c := propagate (S:=entries φ t B) (x:=x) (fun y hy =>
    Commute.symm (Subgroup.mem_centralizer_iff.mp hx y hy))
  let A := row φ t B
  let D := Subgroup.closure (insert x (A:Set (G φ)))
  have i : A ≤ D := fun _ ha => Subgroup.subset_closure (Or.inr ha)
  have u : abelian φ D := by
    apply gen
    intro y hy z hz
    rcases hy with rfl|hy <;> rcases hz with rfl|hz
    · exact Commute.refl _
    · exact c z hz
    · exact (c y hy).symm
    · exact h.1 y hy z hz
  have v : x ∈ D := Subgroup.subset_closure (Or.inl rfl)
  rwa [h.2 D i u] at v

lemma sound {t : G φ} {B : Finset (L K)} (v : valid φ t B) (h : keep φ t B) :
    maximalAbelian φ (row φ t B) := by
  refine ⟨row_ab v,fun D sub ab => le_antisymm ?_ sub⟩
  intro x hx
  exact h (Subgroup.mem_centralizer_iff.mpr
    fun y hy => ab y (sub (Subgroup.subset_closure hy)) x hx)

end
end Collineations

namespace Collineations
open OMA.S_mo_378037
noncomputable section
variable {K H : Type} [Field K] [Group H] {φ : H →* MulAut (P K)}

lemma matrix_basis [Finite K] (A : Subgroup (G φ)) :
    ∃ B : Finset (L K), 1 ∈ B ∧ B.card ≤ 9 ∧ (∀ a ∈ B, image φ a ∈ A) ∧
      ∀ x : L K, image φ x ∈ A → mat x ∈ Submodule.span K (mat '' (B : Set (L K))) := by
  classical
  let S : Set (L K) := {x | image φ x ∈ A}
  have i : LinearIndepOn K mat ({1} : Set (L K)) :=
    (linearIndepOn_singleton_iff K).mpr (Units.ne_zero _)
  have inc : ({1} : Set (L K)) ⊆ S := by
    apply Set.singleton_subset_iff.mpr
    change image φ 1 ∈ A
    rw [map_one]
    exact A.one_mem
  obtain ⟨B,s,u,m,j⟩ := exists_linearIndepOn_extension i inc
  have z := (Set.toFinite B)
  let _ := z.fintype
  have b := LinearIndependent.fintype_card_le_finrank j
  refine ⟨B.toFinset,Set.mem_toFinset.mpr (u rfl),?_,fun a ha => s (Set.mem_toFinset.mp ha),?_⟩
  · simpa [Mat,Module.finrank_matrix] using b
  intro x hx
  rw [Set.coe_toFinset]
  exact m (Set.mem_image_of_mem _ (show x ∈ S from hx))

lemma transversal [IsCyclic H] (A : Subgroup (G φ)) :
    ∃ t ∈ A, ∀ x ∈ A, ∃ j : ℤ, ∃ y : L K, image φ y ∈ A ∧ x = t^j * image φ y := by
  let p : G φ →* H := SemidirectProduct.rightHom
  let U := A.map p
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=U)
  obtain ⟨t,ht,qt⟩ := Subgroup.mem_map.mp g.property
  refine ⟨t,ht,?_⟩
  intro x hx
  let z : U := ⟨p x,Subgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨j,e⟩ := Subgroup.mem_zpowers_iff.mp (hg z)
  have tpow : p (t^j) = p x := by
    rw [map_zpow,qt]
    exact congrArg Subtype.val e
  have a : (t^j)⁻¹*x ∈ p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,tpow,inv_mul_cancel]
  change _ ∈ (SemidirectProduct.rightHom : G φ →* H).ker at a
  rw [←SemidirectProduct.range_inl_eq_ker_rightHom] at a
  obtain ⟨y,hy⟩ := a
  obtain ⟨b,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective y
  change image φ b = _ at hy
  refine ⟨j,b,?_,?_⟩
  · rw [hy]
    exact A.mul_mem (A.inv_mem (A.zpow_mem ht j)) hx
  · rw [hy,mul_inv_cancel_left]

end
end Collineations

open OMA.S_mo_378037 Collineations

theorem OMA.solution : type_of% @OMA.S_mo_378037.main := by
  intro K H _ _ _ _ _ φ
  refine ⟨fun _ _ => row_ab,?_⟩
  intro A
  constructor
  · intro h
    obtain ⟨B,one,small,ins,spans⟩ := matrix_basis A
    obtain ⟨t,ht,rep⟩ := transversal A
    have v : valid φ t B :=
      ⟨one,small,fun a ha => h.1 t ht _ (ins a ha),
        fun a ha b hb => h.1 _ (ins a ha) _ (ins b hb)⟩
    have sub : A ≤ row φ t B := by
      intro x hx
      obtain ⟨j,y,hy,rfl⟩ := rep x hx
      have sy : image φ y ∈ slice φ t B :=
        ⟨y,rfl,spans y hy,h.1 t ht _ hy,fun a ha => h.1 _ (ins a ha) _ hy⟩
      have a : t ∈ row φ t B := Subgroup.subset_closure (Or.inl rfl)
      have b : image φ y ∈ row φ t B := Subgroup.subset_closure (Or.inr sy)
      exact (row φ t B).mul_mem ((row φ t B).zpow_mem a j) b
    have e := h.2 (row φ t B) sub (row_ab v)
    exact ⟨t,B,v,kept (e.symm ▸ h),e⟩
  · rintro ⟨t,B,v,u,rfl⟩
    exact sound v u
