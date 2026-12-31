import OMAStatements.S_mo_368628
import Mathlib

noncomputable section

open OMA.S_mo_368628 SemidirectProduct Multiplicative PresentedGroup
open scoped commutatorElement

variable {h : ℕ} {F : Type} [Group F]

abbrev I (h : ℕ) := Fin h ⊕ Fin h

lemma rel (f : I h → F) :
    FreeGroup.lift f (surfaceRelator h) =
      (List.finRange h).foldr (fun i z =>
        (f (.inl i) * f (.inr i) * (f (.inl i))⁻¹ * (f (.inr i))⁻¹) * z) 1 := by
  unfold surfaceRelator
  induction List.finRange h <;> simp [*]

def tuples (h : ℕ) (F : Type) [Group F] :
    (SurfaceGroup h →* F) ≃ SurfaceTuples h F where
  toFun f := ⟨(fun i => f (of (.inl i)), fun i => f (of (.inr i))),
    (rel fun i => f (of i)).symm.trans <|
      (DFunLike.congr_fun (FreeGroup.lift.apply_symm_apply (f.comp (PresentedGroup.mk _))) _).trans <| by
        simp [one_of_mem]⟩
  invFun t := toGroup (f := Sum.elim t.1.1 t.1.2) (by
    rintro r rfl
    rw [rel]
    exact t.2)
  left_inv f := PresentedGroup.ext fun i => (toGroup.of _).trans (by cases i <;> rfl)
  right_inv t := Subtype.ext <|
    Prod.ext (funext fun _ => toGroup.of _) (funext fun _ => toGroup.of _)

lemma eval (t : SurfaceTuples h F) (i) :
    (tuples h F).symm t (of i) = Sum.elim t.1.1 t.1.2 i := by
  conv_rhs => rw [← (tuples h F).apply_symm_apply t]
  cases i <;> rfl

def cl {G : Type} [CommGroup G] (f : I h → G) : SurfaceGroup h →* G :=
  toGroup (f := f) (by
    rintro r rfl
    rw [rel]
    induction List.finRange h <;> simp [*])

lemma cl_of {G : Type} [CommGroup G] (f : I h → G) (i) : cl f (of i) = f i :=
  toGroup.of _

def surfaceAb (h : ℕ) : Abelianization (SurfaceGroup h) ≃* Multiplicative (I h → ℤ) :=
  (Abelianization.lift (cl fun i => ofAdd (Pi.single i 1))).toMulEquiv
    { toFun := fun v => ∏ i, Abelianization.of (of i : SurfaceGroup h) ^ v.toAdd i
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add, Finset.prod_mul_distrib] }
    (Abelianization.hom_ext _ _ <| PresentedGroup.ext fun i => by
      cases i <;> simp [cl, Pi.single_apply, apply_ite])
    (MonoidHom.ext fun x => toAdd.injective <| funext fun j => by
      cases j <;> simp [cl, map_prod, Pi.single_apply, Finset.sum_apply, apply_ite])

variable {g b : ℕ} {φ : SurfaceGroup b →* MulAut (SurfaceGroup g)}

lemma compat (p : EquivariantSurfaceTuples φ F) :
    let u := (tuples g F).symm p.1.1
    let v := (tuples b F).symm p.1.2
    ∀ q, u.comp (φ q).toMonoidHom = (MulAut.conj (v q)).toMonoidHom.comp u := by
  intro u v q
  refine MonoidHom.ext (generated_by _
    ({ carrier := {q | ∀ n, u (φ q n) = v q * u n * (v q)⁻¹}
       one_mem' := fun n => by simp
       mul_mem' := fun hx hy n => by simp [hx _, hy _, mul_assoc]
       inv_mem' := fun {x} hx n => by
         have e := hx (φ x⁻¹ n)
         rw [map_inv, MulAut.apply_inv_self] at e
         simp [e, mul_assoc] } : Subgroup (SurfaceGroup b))
    (fun j => DFunLike.congr_fun (show u.comp (φ (of j)).toMonoidHom =
      (MulAut.conj (v (of j))).toMonoidHom.comp u from
        PresentedGroup.ext fun i => (p.2 j i).trans (by simp [u, v, eval]))) q)

def paired (φ : SurfaceGroup b →* MulAut (SurfaceGroup g)) (F : Type) [Group F] :
    (SurfaceGroup g ⋊[φ] SurfaceGroup b →* F) ≃ EquivariantSurfaceTuples φ F where
  toFun f := ⟨(tuples g F (f.comp inl), tuples b F (f.comp inr)), fun j i => by
    refine (DFunLike.congr_fun ((tuples g F).symm_apply_apply (f.comp inl)) _).trans ?_
    simp only [MonoidHom.comp_apply, inl_aut, map_mul, map_inv]
    cases j <;> cases i <;> rfl⟩
  invFun p := SemidirectProduct.lift _ _ (compat p)
  left_inv f := by apply SemidirectProduct.hom_ext <;> simp
  right_inv p := Subtype.ext (by simp)

variable {N Q : Type} [Group N] [Group Q] {a d : Q →* MulAut N}

lemma fiberEq (e : N ⋊[a] Q ≃* N ⋊[d] Q) (he : ∀ n, (e (inl n)).right = 1) (n : N) :
    inl (e (inl n)).left = e (inl n) :=
  SemidirectProduct.ext rfl (he n).symm

lemma baseEq (e : N ⋊[a] Q ≃* N ⋊[d] Q) (he : ∀ n, (e (inl n)).right = 1)
    (x : N ⋊[a] Q) : (e (inr x.right)).right = (e x).right := by
  obtain ⟨n,q⟩ := x
  rw [mk_eq_inl_mul_inr]
  simp [he]

lemma criterion (a d : Q →* MulAut N) :
    (∃ e : N ⋊[a] Q ≃* N ⋊[d] Q,
      (∀ n, (e (inl n)).right = 1) ∧ (∀ n, (e.symm (inl n)).right = 1)) ↔
    (∃ (α : MulAut N) (β : MulAut Q) (c : Q → N),
      (∀ q r, c (q * r) = c q * d (β q) (c r)) ∧
      (∀ q n, α (a q n) = c q * d (β q) (α n) * (c q)⁻¹)) := by
  constructor
  · rintro ⟨e, he, hi⟩
    let α : MulAut N :=
      { toFun := fun n => (e (inl n)).left
        invFun := fun n => (e.symm (inl n)).left
        left_inv := fun n => by simp [fiberEq e he]
        right_inv := fun n => by simp [fiberEq e.symm hi]
        map_mul' := fun x y => by simp [he] }
    let β : MulAut Q :=
      { toFun := fun q => (e (inr q)).right
        invFun := fun q => (e.symm (inr q)).right
        left_inv := fun q => by simp [baseEq e.symm hi]
        right_inv := fun q => by simp [baseEq e he]
        map_mul' := fun x y => by simp }
    refine ⟨α, β, fun q => (e (inr q)).left, fun q r => by simp only [map_mul]; rfl, fun q n => ?_⟩
    have s := congrArg (fun z => (e z).left)
      (show (inl (a q n) * inr q : N ⋊[a] Q) = inr q * inl n by simp [inl_aut])
    simp [he] at s
    exact eq_mul_inv_of_mul_eq s
  · rintro ⟨α, β, c, hc, ha⟩
    let e : N ⋊[a] Q ≃* N ⋊[d] Q :=
      { toFun := fun x => ⟨α x.left * c x.right, β x.right⟩
        invFun := fun y => ⟨α.symm (y.left * (c (β.symm y.right))⁻¹), β.symm y.right⟩
        left_inv := fun x => by ext <;> simp
        right_inv := fun y => by ext <;> simp
        map_mul' := fun x y => by ext <;> simp [hc, ha, mul_assoc] }
    exact ⟨e, fun _ => map_one β, fun _ => map_one β.symm⟩

abbrev C (a : Q →* MulAut N) := Abelianization N ⧸ coinvariantSubgroup a

def proj (a : Q →* MulAut N) : N →* C a :=
  (QuotientGroup.mk' (coinvariantSubgroup a)).comp Abelianization.of

lemma invariant (a : Q →* MulAut N) (q n) : proj a (a q n) = proj a n :=
  QuotientGroup.eq_iff_div_mem.2 <| Subgroup.subset_closure ⟨q, n, div_eq_mul_inv _ _⟩

def out (a : Q →* MulAut N) : N ⋊[a] Q →* C a × Abelianization Q :=
  .mk' (fun x => (proj a x.left, Abelianization.of x.right)) fun x y => by
    simp [invariant]

def splitAb (a : Q →* MulAut N) :
    Abelianization (N ⋊[a] Q) ≃* C a × Abelianization Q :=
  (Abelianization.lift (out a)).toMulEquiv
    ((QuotientGroup.lift (coinvariantSubgroup a) (Abelianization.map inl) <|
      (Subgroup.closure_le _).2 fun _ ⟨q, n, e⟩ => by simp [e, inl_aut]).coprod (Abelianization.map inr))
    (Abelianization.hom_ext _ _ <| MonoidHom.ext fun ⟨n, q⟩ =>
      show Abelianization.of (inl n) * Abelianization.of (inr q) =
        Abelianization.of (⟨n, q⟩ : N ⋊[a] Q) by rw [← map_mul, ← mk_eq_inl_mul_inr])
    (by
      rw [MonoidHom.comp_coprod, ← MonoidHom.coprod_inl_inr]
      congr 1 <;> ext <;> rfl)

abbrev Central (G : Type) [Group G] := commutator G ≤ Subgroup.center G

lemma transfer {G H : Type} [Group G] [Group H] (e : G ≃* H) (h : Central G) :
    Central H := by
  rw [Central, commutator_def, ← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
    ← Subgroup.map_commutator]
  rintro _ ⟨x, hx, rfl⟩
  exact MulEquivClass.apply_mem_center e (h hx)

abbrev S := SurfaceGroup 1

def A : S := of (.inl 0)
def B : S := of (.inr 0)

lemma commAB : Commute A B :=
  commutatorElement_eq_one_iff_commute.1 <| (mul_one _).symm.trans (tuples 1 S (.id S)).2

def ea : S →* Multiplicative ℤ := cl (Sum.elim (fun _ => ofAdd 1) 1)
def eb : S →* Multiplicative ℤ := cl (Sum.elim 1 fun _ => ofAdd 1)

@[simp] lemma eaA : ea A = ofAdd 1 := cl_of _ _
@[simp] lemma ebA : eb A = 1 := cl_of _ _
@[simp] lemma eaB : ea B = 1 := cl_of _ _
@[simp] lemma ebB : eb B = ofAdd 1 := cl_of _ _

lemma gen {M : Type} [Group M] {f g : S →* M} (h : f A = g A) (k : f B = g B) : f = g :=
  PresentedGroup.ext (by rintro (i|i) <;> fin_cases i <;> assumption)

lemma coord (s : S) : A ^ (ea s).toAdd * B ^ (eb s).toAdd = s :=
  DFunLike.congr_fun (show (MonoidHom.noncommCoprod (zpowersHom S A) (zpowersHom S B)
      fun _ _ => commAB.zpow_zpow _ _).comp (ea.prod eb) = .id S from
    gen (by simp [MonoidHom.noncommCoprod]) (by simp [MonoidHom.noncommCoprod])) s

instance : CommGroup S where
  mul_comm x y := by
    rw [← coord (x * y), ← coord (y * x)]
    simp only [map_mul, mul_comm]

def mv (x y : S) : S →* S := cl (Sum.elim (fun _ => x) fun _ => y)

@[simp] lemma mvA (x y : S) : mv x y A = x := cl_of _ _
@[simp] lemma mvB (x y : S) : mv x y B = y := cl_of _ _

def u : MulAut S := (mv A (B * A)).toMulEquiv (mv A (B / A))
  (gen (by simp) (by simp)) (gen (by simp) (by simp))

def v : MulAut S := by
  refine (mv A⁻¹ (B * A)).toMulEquiv (mv A⁻¹ (B * A)) ?_ ?_ <;> exact gen (by simp) (by simp)

def act (w : MulAut S) : S →* MulAut S := (zpowersHom _ w).comp ea

lemma actA (w : MulAut S) : act w A = w := by simp [act]

lemma keep (w : MulAut S) (hw : eb.comp w.toMonoidHom = eb) (k : ℤ) (n : S) :
    eb ((w ^ k) n) = eb n :=
  DFunLike.congr_fun (zpow_mem (show DomMulAct.mk w ∈ MulAction.stabilizer _ eb from hw) k : _) n

lemma coins (w z : MulAut S) (hw : eb.comp w.toMonoidHom = eb) (hz : z B = B * A) :
    coinvariantSubgroup (act w) ≤ coinvariantSubgroup (act z) :=
  (Subgroup.closure_le _).2 fun _ ⟨q, n, e⟩ => by
    have h : eb (act w q n * n⁻¹) = 1 := by simp [act, keep w hw]
    have s := coord (act w q n * n⁻¹)
    rw [h, toAdd_one, zpow_zero, mul_one] at s
    refine Subgroup.subset_closure ⟨A, B ^ (ea (act w q n * n⁻¹)).toAdd, e.trans ?_⟩
    simp only [← map_inv, ← map_mul]
    rw [actA, map_zpow, hz, mul_zpow, mul_inv_cancel_comm, s]

lemma hu : eb.comp u.toMonoidHom = eb := gen (by simp [u]) (by simp [u])

lemma good : Central (S ⋊[act u] S) := fun x hx => by
  obtain ⟨h₁, h₂⟩ := Prod.mk_eq_one.1 <| Abelianization.commutator_subset_ker
    (MonoidHom.mk' (fun x : S ⋊[act u] S => (eb x.left, x.right)) fun x y =>
      Prod.ext (show eb (x.left * act u x.right y.left) = eb x.left * eb y.left by
        rw [map_mul]; exact congrArg _ (keep u hu _ _)) rfl) hx
  have h0 : u x.left = x.left := by
    rw [← coord x.left, h₁]
    simp [u]
  have f (q) : act u q x.left = x.left :=
    zpow_mem (show u ∈ MulAction.stabilizer (MulAut S) x.left from h0) _
  exact Subgroup.mem_center_iff.2 fun y => SemidirectProduct.ext
    (show y.left * act u y.right x.left = x.left * act u x.right y.left by
      rw [f, h₂, map_one, MulAut.one_apply, mul_comm]) (mul_comm _ _)

lemma bad : ¬ Central (S ⋊[act v] S) := fun h => by
  have c : ⁅(inr A : S ⋊[act v] S), inl (φ := act v) B⁆ = inl A := by
    rw [commutatorElement_def, ← map_inv, ← inl_aut, ← map_inv, ← map_mul, actA]
    simp [v]
  have t := Subgroup.commutator_mem_commutator (Subgroup.mem_top (inr A : S ⋊[act v] S))
    (Subgroup.mem_top (inl B))
  rw [c] at t
  have e : 1 * act v A A = A * act v 1 1 :=
    congrArg (·.left) (Subgroup.mem_center_iff.1 (h t) (inr A))
  simpa [actA, v] using congrArg (fun z => (ea z).toAdd) e

theorem OMA.solution : type_of% @OMA.S_mo_368628.main := by
  exact ⟨fun h => ⟨fun F _ => ⟨tuples h F⟩, ⟨surfaceAb h⟩⟩,
    fun N Q _ _ a d => ⟨criterion a d, fun α β h =>
      ((criterion a d).2 ⟨α, β, 1, by simp, by simpa using h⟩).nonempty⟩,
    ⟨fun N Q _ _ a => ⟨splitAb a⟩, act u, act v,
      ⟨(splitAb _).trans <|
        ((QuotientGroup.quotientMulEquivOfEq (le_antisymm (coins u v hu (by simp [v]))
          (coins v u (gen (by simp [v]) (by simp [v])) (by simp [u])))).prodCongr
            (.refl _)).trans (splitAb _).symm⟩,
      good, bad, ⟨fun e => bad (transfer e good)⟩⟩,
    fun g b φ F _ => ⟨paired φ F⟩,
    fun G H _ _ ⟨e⟩ => ⟨fun F _ => ⟨e.monoidHomCongrLeftEquiv⟩, transfer e, transfer e.symm⟩⟩

end
