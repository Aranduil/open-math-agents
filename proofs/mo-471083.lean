import OMAStatements.S_mo_471083
import Mathlib

-- Problem: mo-471083
-- Upstream: https://mathoverflow.net/questions/471083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open OMA.S_mo_471083
namespace OMA.Aux_mo_471083
variable {k : KField} {C : Site} {G : GroupSheaf C}

theorem uniqueInv (H : Grp) (a b : H.Carrier) (h : H.mul a b = H.one) : H.inv a = b := by
  rw [← H.mul_one (H.inv a), ← h, ← H.mul_assoc, H.inv_mul, H.one_mul]

theorem ii (H : Grp) (a : H.Carrier) : H.inv (H.inv a) = a := uniqueInv H _ _ (H.inv_mul a)
theorem io (H : Grp) : H.inv H.one = H.one := uniqueInv H _ _ (H.one_mul _)
theorem im (H : Grp) (a b : H.Carrier) : H.inv (H.mul a b) = H.mul (H.inv b) (H.inv a) :=
  uniqueInv H _ _ (by rw [H.mul_assoc, ← H.mul_assoc b, H.mul_inv, H.one_mul, H.mul_inv])
theorem mi {U V} (f : C.Hom U V) (a : (G.obj V).Carrier) :
    (G.obj U).inv (G.map f a) = G.map f ((G.obj V).inv a) :=
  uniqueInv _ _ _ (by rw [← G.map_mul, (G.obj V).mul_inv, G.map_one])

def liftF (G : GroupSheaf C) {U V} (f : C.Hom U V) : (stackSite C G).Hom U V :=
  (f, (G.obj U).one)
def vert (G : GroupSheaf C) (U) (g : (G.obj U).Carrier) : (stackSite C G).Hom U U :=
  (C.id U, g)
theorem fact {U V} (f : C.Hom U V) (g : (G.obj U).Carrier) :
    (stackSite C G).comp (liftF G f) (vert G U g) = (f,g) := by
  simp only [stackSite, liftF, vert, C.comp_id, G.map_one, Grp.one_mul]

def restrictS (F : VectSheaf k (stackSite C G)) : VectSheaf k C where
  obj := F.obj
  map f := F.map (liftF G f)
  map_id := F.map_id
  map_comp g f x := by
    erw [← F.map_comp]
    simp only [liftF, stackSite, G.map_one, Grp.one_mul]
  map_add f := F.map_add (liftF G f)
  map_smul f := F.map_smul (liftF G f)
  sheaf U c s h := by
    apply F.sheaf U c s
    intro i j W ⟨f,a⟩ ⟨g,b⟩ he
    change C.Obj at W
    simp only [stackSite, Prod.mk.injEq] at he
    erw [G.map_one, G.map_one, Grp.one_mul, Grp.one_mul] at he
    obtain ⟨hh,rfl⟩ := he
    have d := congrArg (F.map (vert G W a)) (h i j W f g hh)
    erw [← F.map_comp, ← F.map_comp, fact, fact] at d
    exact d

def forward (F : VectSheaf k (stackSite C G)) : EquivSheaf k C G where
  base := restrictS F
  act U g := F.map (vert G U ((G.obj U).inv g))
  act_one U x := by erw [io, F.map_id]
  act_mul U g h x := by
    erw [← F.map_comp, im]
    simp only [stackSite, vert, C.id_comp, G.map_id]
    rfl
  act_add U g := F.map_add (vert G U ((G.obj U).inv g))
  act_smul U g := F.map_smul (vert G U ((G.obj U).inv g))
  act_nat f g x := by
    change F.map (liftF G f) _ = F.map _ (F.map (liftF G f) x)
    erw [← F.map_comp, ← F.map_comp, fact, mi]
    simp only [stackSite, vert, liftF, C.id_comp, Grp.mul_one]

def back (E : EquivSheaf k C G) : VectSheaf k (stackSite C G) where
  obj := E.base.obj
  map {U _} p x := E.act U ((G.obj U).inv p.2) (E.base.map p.1 x)
  map_id := by simp only [stackSite, io, E.act_one, E.base.map_id, implies_true]
  map_comp p q x := by erw [im, mi, E.act_mul, E.base.map_comp, E.act_nat]
  map_add _ _ _ := by erw [E.base.map_add, E.act_add]
  map_smul _ _ _ := by erw [E.base.map_smul, E.act_smul]
  sheaf U c s h := by
    simp only [stackSite, io, E.act_one]
    apply E.base.sheaf U c s
    intro i j W f g he
    have d := h i j W (liftF G f) (liftF G g) (by
      simp only [stackSite, liftF, he, G.map_one])
    simp only [liftF, io, E.act_one] at d
    exact d

theorem decomp (F : VectSheaf k (stackSite C G)) : @(back (forward F)).map = @F.map := by
  funext U V ⟨f,g⟩ x
  change F.map (vert G U _) (F.map (liftF G f) x) = _
  erw [ii, ← F.map_comp, fact]

def bh {A B : EquivSheaf k C G} (p : EquivSheafHom A B) :
    VectSheafHom (back A) (back B) where
  __ := p.toBase
  nat f x := by
    erw [p.equiv, p.toBase.nat]
    rfl

theorem veq {S : Site} (A B : VectSheaf k S) (h : A.obj = B.obj) (d : HEq (@A.map) (@B.map)) : A = B := by
  cases A; cases B; cases h; cases d; rfl

theorem eeq (A B : EquivSheaf k C G) (h : A.base = B.base) (d : HEq A.act B.act) : A = B := by
  cases A; cases B; cases h; cases d; rfl

instance (R : KAlg k) : CommRing R.Carrier :=
  @CommRing.ofMinimalAxioms _ ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩ R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

theorem fs (R : KAlg k) {n} (v : Fin n → R.Carrier) : finSum R v = ∑ i, v i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

variable {O : AlgSheaf k C} {n : Nat}
def rep (ρ : AlgRep k C O G n) : EquivSheaf k C G where
  base := freeVectSheaf k C O n
  act U g v := Matrix.mulVec (ρ.mat U g) v
  act_one U x := by
    rw [show ρ.mat U (G.obj U).one = (1 : Matrix _ _ _) from funext₂ (ρ.mat_one U)]
    exact Matrix.one_mulVec x
  act_mul U g h x := by
    rw [show ρ.mat U ((G.obj U).mul g h) = Matrix.of (ρ.mat U g) * Matrix.of (ρ.mat U h) from
      funext₂ fun i j => by rw [ρ.mat_mul, Matrix.mul_apply]; exact fs _ _]
    exact (Matrix.mulVec_mulVec x _ _).symm
  act_add U g x y := Matrix.mulVec_add _ x y
  act_smul U g a x := funext fun i => by
    have d (b c : (O.obj U).Carrier) : b * (O.obj U).smul a c = (O.obj U).smul a (b * c) := by
      rw [mul_comm, mul_comm b]
      exact (O.obj U).smul_mul_assoc a c b
    simp only [freeVectSheaf, freeVect, Matrix.mulVec, dotProduct, d]
    exact (map_sum (AddMonoidHom.mk' _ ((O.obj U).smul_add a)) _ _).symm
  act_nat f g x := funext fun i => by
    simp only [freeVectSheaf, Matrix.mulVec, dotProduct]
    exact (map_sum (AddMonoidHom.mk' (O.map f) (O.map_add f)) _ _).trans
      (Finset.sum_congr rfl fun r _ => (O.map_mul f _ _).trans (congrArg (· * _) (ρ.mat_nat f g i r)))

theorem addZero {A B : VectSpace k} (f : A.Carrier → B.Carrier)
    (h : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have d := congrArg (B.add (B.neg (f A.zero))) (h A.zero A.zero)
  rw [A.zero_add, ← B.add_assoc, B.add_comm (B.neg _), B.add_neg, B.zero_add] at d
  exact d.symm

theorem smz (A : VectSpace k) (a : k.Carrier) : A.smul a A.zero = A.zero := addZero _ (A.smul_add a)

inductive Arr : Bool → Bool → Type
  | ident (b) : Arr b b
  | up : Arr false true

def site : Site :=
  ⟨Bool, Arr, .ident, fun g f => by cases g; exacts [f, by cases f; exact .up], fun _ => rfl,
    fun f => by cases f <;> rfl, fun h g f => by cases h <;> cases g <;> cases f <;> rfl,
    fun _ => Empty, nofun, nofun, nofun⟩

def groups : GroupSheaf site where
  obj _ := ⟨Bool, false, xor, id, Bool.xor_assoc, Bool.false_xor, Bool.xor_false, Bool.xor_self, Bool.xor_self⟩
  map _ x := x
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  map_one _ := rfl
  map_mul _ _ _ := rfl
  sheaf _ := nofun

variable (k)
def pairAlg : KAlg k :=
  ⟨Bool → (selfKAlg k).Carrier, 0, 1, (· + ·), Neg.neg, (· * ·), fun a x i => k.mul a (x i),
    add_assoc, zero_add, add_neg_cancel, add_comm, mul_assoc, one_mul, mul_comm, mul_add, one_mul,
    fun _ _ _ => funext fun _ => k.mul_assoc _ _ _, fun _ _ _ => funext fun _ => k.left_distrib _ _ _,
    fun _ _ _ => funext fun _ => (selfKAlg k).add_smul _ _ _, fun _ _ _ => funext fun _ => k.mul_assoc _ _ _⟩

def alg : AlgSheaf k site where
  obj a := cond a (selfKAlg k) (pairAlg k)
  map f x := by cases f; exacts [x, fun _ => x]
  map_id _ _ := rfl
  map_comp g f _ := by cases g <;> cases f <;> rfl
  map_one f := by cases f <;> rfl
  map_add f _ _ := by cases f <;> rfl
  map_mul f _ _ := by cases f <;> rfl
  map_smul f _ _ := by cases f <;> rfl
  sheaf _ := nofun

def exampleE (V : VectSpace k) : EquivSheaf k site groups where
  base :=
    { obj := fun a => cond a V (algVect k (pairAlg k))
      map := fun f x => by cases f; exacts [x, VectSpace.zero _]
      map_id := fun _ _ => rfl
      map_comp := fun g f _ => by cases g <;> cases f <;> rfl
      map_add := fun f _ _ => by cases f; exacts [rfl, (VectSpace.zero_add _ _).symm]
      map_smul := fun f a _ => by cases f; exacts [rfl, (smz _ a).symm]
      sheaf := fun _ => nofun }
  act b g x := by cases b; exacts [fun i => x (xor g i), x]
  act_one b x := by
    cases b
    exacts [funext fun i => congrArg x (Bool.false_xor i), rfl]
  act_mul b g h x := by
    cases b
    exacts [funext fun i => congrArg x (by cases g <;> cases h <;> cases i <;> rfl), rfl]
  act_add b _ _ _ := by cases b <;> rfl
  act_smul b _ _ _ := by cases b <;> rfl
  act_nat f _ _ := by cases f <;> rfl

theorem excluded (V : VectSpace k) (n : Nat) (ρ : AlgRep k site (alg k) groups n)
    (E : EquivSheaf k site groups) (h : IsQCohSheaf k site (alg k) groups n ρ E) :
    ¬ Nonempty (EquivSheafIso E (exampleE k V)) := by
  obtain ⟨b, _⟩ := E
  obtain ⟨hb, -⟩ := h
  cases hb
  rintro ⟨e⟩
  have : IsEmpty (Fin n) := ⟨fun i => by
    have d (x) := (e.left_inv false _).symm.trans
      (congrArg (e.invHom.toBase.app false) (e.toHom.toBase.nat Arr.up x))
    exact k.one_ne_zero (congrFun (congrFun ((d fun _ => k.one).trans (d fun _ => k.zero).symm) i) false)⟩
  have d := congrArg (e.toHom.toBase.app false)
    (show e.invHom.toBase.app false (fun _ => k.one) = e.invHom.toBase.app false (fun _ => k.zero) from
      funext fun i => isEmptyElim i)
  erw [e.right_inv, e.right_inv] at d
  exact k.one_ne_zero (congrFun d false)

end OMA.Aux_mo_471083
open OMA.Aux_mo_471083

theorem OMA.solution : type_of% @OMA.S_mo_471083.main := by
  refine ⟨fun k C G => ⟨forward, back,
      fun p => ⟨{p with nat := fun f => p.nat (liftF G f)}, fun U g => p.nat (vert G U ((G.obj U).inv g))⟩,
      bh, fun F => veq _ _ rfl (heq_of_eq (decomp F)), fun E => ?_, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl,
      fun p q h => by cases p; cases q; cases congrArg (·.toBase.app) h; rfl,
      fun p => ⟨{p.toBase with nat := fun f x => by have d := (bh p).nat f x; simp only [decomp] at d; exact d}, rfl⟩⟩,
    fun k C O G => ⟨fun n ρ => ⟨rep ρ, ⟨rfl, funext₃ fun _ _ _ => funext fun _ => (fs _ fun _ => _).symm⟩,
        fun U g r v i => ?_⟩,
      fun _ _ A B _ _ _ => ⟨⟨⟨fun U _ => (B.base.obj U).zero, fun _ _ _ => (VectSpace.zero_add _ _).symm,
        fun _ a _ => (smz _ a).symm, fun f _ => (addZero _ (B.base.map_add f)).symm⟩,
        fun U g _ => (addZero _ (B.act_add U g)).symm⟩⟩⟩,
    fun k _ => ?_⟩
  · refine eeq _ _ (veq _ _ rfl (heq_of_eq ?_)) (heq_of_eq ?_)
    all_goals ext; simp [forward, back, restrictS, liftF, vert, io, ii, E.act_one]
    exact congrArg _ (E.base.map_id _ _)
  · simp only [matVec, fs]
    exact congrFun (Matrix.mulVec_smul _ r v) i
  · refine ⟨site, true, alg k, groups, exampleE k (freeVect k (selfKAlg k) 0), exampleE k (algVect k (selfKAlg k)),
      fun U => by cases U <;> exact ⟨by constructor, fun g => by cases g <;> rfl⟩, rfl,
      fun _ => funext fun i => i.elim0,
      ⟨false, fun _ => k.one, fun h => k.one_ne_zero (congrFun h false)⟩,
      excluded k _, fun U => by cases U <;> rfl, fun _ _ => rfl,
      ⟨false, rfl, true, fun b => cond b k.one k.zero, fun _ => k.one, fun h => ?_⟩, excluded k _⟩
    have d : (1 : (selfKAlg k).Carrier) * 1 = 0 * 1 := congrFun h false
    simp at d
    exact k.one_ne_zero d
end
