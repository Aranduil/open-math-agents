import OMAStatements.S_mo_269869
import Mathlib
-- Credit: @pankajarm

namespace OMA.X269869
open OMA.S_mo_269869

theorem d_zero (A : DGAlgebra) : A.d A.zero = A.zero := by
  have h : A.d A.zero = A.add (A.d A.zero) (A.d A.zero) := by
    rw [← A.d_add, A.zero_add]
  have h2 : A.add (A.add (A.d A.zero) (A.d A.zero)) (A.neg (A.d A.zero)) = A.zero := by
    rw [← h]; exact A.add_neg _
  rw [A.add_assoc, A.add_neg, A.add_comm, A.zero_add] at h2
  exact h2

def idHom (A : DGAlgebra) : DGAHom A A where
  toFun := fun a => a
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_d := fun _ => rfl
  map_eps := fun _ => rfl
  map_deg := fun _ _ h => h

theorem idHom_qi (A : DGAlgebra) : IsQuasiIso (idHom A) := by
  refine ⟨fun n y hy hdy => ⟨y, A.zero, hy, hdy, A.isDeg_zero _, ?_⟩, ?_⟩
  · show A.add y (A.neg y) = A.d A.zero
    rw [A.add_neg, d_zero]
  · rintro n x - - ⟨b, hb, hx⟩
    exact ⟨b, hb, hx⟩

theorem part1 : ∀ A B, Cond1 A B → Cond2 A B := by
  rintro A B ⟨f, hf⟩
  exact ⟨A, idHom A, f, idHom_qi A, hf⟩

end OMA.X269869

namespace OMA.X269869
open OMA.S_mo_269869

def zA : DGAlgebra where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun a => -a
  mul := (· * ·)
  d := fun _ => 0
  eps := fun a => a
  isDeg := fun n a => n = 0 ∨ a = 0
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  one_mul := fun a => one_mul a
  mul_one := fun a => mul_one a
  left_distrib := fun a b c => mul_add a b c
  right_distrib := fun a b c => add_mul a b c
  d_add := fun _ _ => by simp
  d_d := fun _ => rfl
  d_mul := fun _ _ => by simp
  eps_add := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_eps := fun _ => rfl
  eps_d := fun _ => by simp
  isDeg_zero := fun _ => Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_add := by
    rintro n a b (h | h) (h' | h') <;> simp_all
  isDeg_neg := by
    rintro n a (h | h) <;> simp_all
  isDeg_mul := by
    rintro p q a b (h | h) (h' | h') <;> simp_all
  isDeg_d := fun _ _ _ => Or.inr rfl
  isDeg_eps := by
    rintro n a (h | h) <;> simp_all
  isDeg_disjoint := by
    rintro p q a hpq (h | h) (h' | h') <;> simp_all

def zB : DGAlgebra where
  carrier := ℤ × ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun a => -a
  mul := (· * ·)
  d := fun _ => 0
  eps := fun a => a
  isDeg := fun n a => (n = 0 ∧ a.1 = a.2) ∨ a = 0
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  one_mul := fun a => one_mul a
  mul_one := fun a => mul_one a
  left_distrib := fun a b c => mul_add a b c
  right_distrib := fun a b c => add_mul a b c
  d_add := fun _ _ => by simp
  d_d := fun _ => rfl
  d_mul := fun _ _ => by simp
  eps_add := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_eps := fun _ => rfl
  eps_d := fun _ => by simp
  isDeg_zero := fun _ => Or.inr rfl
  isDeg_one := Or.inl ⟨rfl, rfl⟩
  isDeg_add := by
    rintro n a b (⟨h1, h2⟩ | h) (⟨h1', h2'⟩ | h') <;> simp_all
  isDeg_neg := by
    rintro n a (⟨h1, h2⟩ | h) <;> simp_all
  isDeg_mul := by
    rintro p q a b (⟨h1, h2⟩ | h) (⟨h1', h2'⟩ | h') <;> simp_all
  isDeg_d := fun _ _ _ => Or.inr rfl
  isDeg_eps := by
    rintro n a (⟨h1, h2⟩ | h) <;> simp_all
  isDeg_disjoint := by
    rintro p q a hpq (⟨h1, h2⟩ | h) (⟨h1', h2'⟩ | h') <;> simp_all

def diagHom : DGAHom zA zB where
  toFun := fun n => (n, n)
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_d := fun _ => rfl
  map_eps := fun _ => rfl
  map_deg := by
    rintro n a (h | h)
    · exact Or.inl ⟨h, rfl⟩
    · subst h; exact Or.inr rfl

theorem diag_qi : IsQuasiIso diagHom := by
  refine ⟨?_, ?_⟩
  · rintro n ⟨y1, y2⟩ (⟨h1, h2⟩ | h) -
    · refine ⟨y1, zB.zero, Or.inl h1, rfl, Or.inr rfl, ?_⟩
      have h2' : y1 = y2 := h2
      show ((y1, y1) : ℤ × ℤ) + -((y1, y2) : ℤ × ℤ) = 0
      subst h2'; simp
    · refine ⟨zA.zero, zB.zero, Or.inr rfl, rfl, Or.inr rfl, ?_⟩
      have h' : ((y1, y2) : ℤ × ℤ) = 0 := h
      show ((0, 0) : ℤ × ℤ) + -((y1, y2) : ℤ × ℤ) = 0
      rw [h']; simp
  · rintro n x - - ⟨b, -, hb⟩
    refine ⟨zA.zero, Or.inr rfl, ?_⟩
    have : ((x, x) : ℤ × ℤ) = 0 := hb
    show x = zA.zero
    exact congrArg Prod.fst this

theorem self_add_eq (A : DGAlgebra) (t : A.carrier) (h : A.add t t = t) : t = A.zero := by
  have h2 : A.add (A.add t t) (A.neg t) = A.zero := by rw [h]; exact A.add_neg _
  rw [A.add_assoc, A.add_neg, A.add_comm, A.zero_add] at h2
  exact h2

theorem hom_zero {A B : DGAlgebra} (φ : DGAHom A B) : φ.toFun A.zero = B.zero := by
  apply self_add_eq
  rw [← φ.map_add, A.zero_add]

theorem eq_of_sub_zero (A : DGAlgebra) (a b : A.carrier) (h : A.add a (A.neg b) = A.zero) :
    a = b := by
  have : A.add (A.add a (A.neg b)) b = b := by rw [h, A.zero_add]
  rw [A.add_assoc, A.add_comm (A.neg b), A.add_neg, A.add_comm, A.zero_add] at this
  exact this

theorem mul_zero' (A : DGAlgebra) (a : A.carrier) : A.mul a A.zero = A.zero := by
  apply self_add_eq
  rw [← A.left_distrib, A.zero_add]

theorem zero_mul' (A : DGAlgebra) (a : A.carrier) : A.mul A.zero a = A.zero := by
  apply self_add_eq
  rw [← A.right_distrib, A.zero_add]

theorem cat_self_add (C : DGCategory.{1, 0}) {a b : C.Obj} (t : C.Hom a b)
    (h : C.add t t = t) : t = C.zero := by
  have h2 : C.add (C.add t t) (C.neg t) = C.zero := by rw [h]; exact C.add_neg _
  rw [C.add_assoc, C.add_neg, C.add_comm, C.zero_add] at h2
  exact h2

theorem cat_comp_zero {C : DGCategory.{1, 0}} {a b c : C.Obj} (g : C.Hom b c) :
    C.comp g (C.zero (x := a)) = C.zero := by
  apply cat_self_add
  rw [← C.comp_add_right, C.zero_add]

theorem cat_zero_comp {C : DGCategory.{1, 0}} {a b c : C.Obj} (f : C.Hom a b) :
    C.comp (C.zero (y := c)) f = C.zero := by
  apply cat_self_add
  rw [← C.comp_add_left, C.zero_add]

theorem not_cond3 : ¬ Cond3 zA zB := by
  rintro ⟨C, x, y, ⟨f, g, hx, hy, -, -, -, -, hhx, ex, hhy, ey⟩, ⟨φ⟩, ⟨ψ⟩⟩
  -- hx = 0
  have hx0 : hx = C.zero := by
    have h1 : zA.isDeg (-1) (φ.invHom.toFun hx) := φ.invHom.map_deg _ _ hhx
    have h2 : φ.invHom.toFun hx = (0 : ℤ) := by
      rcases h1 with h | h
      · exact absurd h (by decide)
      · exact h
    have := φ.right_inv hx
    rw [h2] at this
    rw [← this]
    exact hom_zero φ.toHom
  have hy0 : hy = C.zero := by
    have h1 : zB.isDeg (-1) (ψ.invHom.toFun hy) := ψ.invHom.map_deg _ _ hhy
    have h2 : ψ.invHom.toFun hy = (0 : ℤ × ℤ) := by
      rcases h1 with ⟨h, -⟩ | h
      · exact absurd h (by decide)
      · exact h
    have := ψ.right_inv hy
    rw [h2] at this
    rw [← this]
    exact hom_zero ψ.toHom
  have dz : ∀ (X : DGAlgebra), X.d X.zero = X.zero := fun X => by
    apply self_add_eq; rw [← X.d_add, X.zero_add]
  have hgf : C.comp g f = C.id x := by
    apply eq_of_sub_zero (EndDGA C x)
    exact ex.trans (by rw [hx0]; exact dz (EndDGA C x))
  have hfg : C.comp f g = C.id y := by
    apply eq_of_sub_zero (EndDGA C y)
    exact ey.trans (by rw [hy0]; exact dz (EndDGA C y))
  -- idempotent e = (1, 0)
  set e : ℤ × ℤ := (1, 0) with he
  set e' : C.Hom y y := ψ.toHom.toFun e with he'
  have ee : C.comp e' e' = e' := by
    rw [he']
    have := ψ.toHom.map_mul e e
    exact this.symm.trans (by rfl)
  set u : C.Hom x x := C.comp g (C.comp e' f) with hu
  have uu : C.comp u u = u := by
    rw [hu, C.comp_assoc, C.comp_assoc, ← C.comp_assoc f g, hfg, C.id_comp,
      ← C.comp_assoc e' e', ee]
  set n : ℤ := φ.invHom.toFun u with hn
  have nn : n * n = n := by
    rw [hn]
    have := φ.invHom.map_mul u u
    exact this.symm.trans (congrArg _ uu)
  have hn01 : n = 0 ∨ n = 1 := by
    have : n * (n - 1) = 0 := by rw [mul_sub, nn]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hue : e' = C.comp f (C.comp u g) := by
    rw [hu, ← C.comp_assoc, ← C.comp_assoc, hfg, C.id_comp, C.comp_assoc, hfg, C.comp_id]
  have hu' : u = φ.toHom.toFun n := (φ.right_inv u).symm
  rcases hn01 with h0 | h1
  · have : e' = C.zero := by
      rw [hue, hu', h0]
      have z := hom_zero φ.toHom
      change φ.toHom.toFun zA.zero = C.zero at z
      rw [show (0 : ℤ) = zA.zero from rfl, z]
      rw [cat_zero_comp, cat_comp_zero]
    have h2 := ψ.left_inv e
    rw [← he', this] at h2
    have h3 := hom_zero ψ.invHom
    change ψ.invHom.toFun C.zero = (0 : ℤ × ℤ) at h3
    rw [h3] at h2
    have := congrArg Prod.fst h2
    simp [he] at this
  · have : e' = C.id y := by
      rw [hue, hu', h1]
      rw [show (1 : ℤ) = zA.one from rfl, φ.toHom.map_one]
      change C.comp f (C.comp (C.id x) g) = C.id y
      rw [C.id_comp, hfg]
    have h2 := ψ.left_inv e
    rw [← he', this] at h2
    have h3 := ψ.invHom.map_one
    change ψ.invHom.toFun (C.id y) = (1 : ℤ × ℤ) at h3
    rw [h3] at h2
    have := congrArg Prod.snd h2
    simp [he] at this

theorem part3 : ∃ A B, Cond1 A B ∧ ¬ Cond3 A B :=
  ⟨zA, zB, ⟨diagHom, diag_qi⟩, not_cond3⟩

end OMA.X269869

namespace OMA.X113w8G
open OMA.S_mo_269869

instance homAdd (C : DGCategory.{1, 0}) (x y : C.Obj) : Add (C.Hom x y) := ⟨C.add⟩
instance homZero (C : DGCategory.{1, 0}) (x y : C.Obj) : Zero (C.Hom x y) := ⟨C.zero⟩
instance homNeg (C : DGCategory.{1, 0}) (x y : C.Obj) : Neg (C.Hom x y) := ⟨C.neg⟩
instance homSub (C : DGCategory.{1, 0}) (x y : C.Obj) : Sub (C.Hom x y) :=
  ⟨fun a b => C.add a (C.neg b)⟩

instance homACG (C : DGCategory.{1, 0}) (x y : C.Obj) : AddCommGroup (C.Hom x y) where
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero a := by
    show C.add a C.zero = a
    rw [C.add_comm, C.zero_add]
  add_comm := C.add_comm
  neg_add_cancel a := by
    show C.add (C.neg a) a = C.zero
    rw [C.add_comm, C.add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

section Basic
variable {C : DGCategory.{1, 0}}

theorem hadd {x y : C.Obj} (a b : C.Hom x y) : C.add a b = a + b := rfl
theorem hneg {x y : C.Obj} (a : C.Hom x y) : C.neg a = -a := rfl
theorem hzero {x y : C.Obj} : (C.zero : C.Hom x y) = 0 := rfl

def dHom (x y : C.Obj) : C.Hom x y →+ C.Hom x y :=
  AddMonoidHom.mk' C.d C.d_add
def eHom (x y : C.Obj) : C.Hom x y →+ C.Hom x y :=
  AddMonoidHom.mk' C.eps C.eps_add
def clHom {x y z : C.Obj} (g : C.Hom y z) : C.Hom x y →+ C.Hom x z :=
  AddMonoidHom.mk' (C.comp g) (C.comp_add_right g)
def crHom {x y z : C.Obj} (f : C.Hom x y) : C.Hom y z →+ C.Hom x z :=
  AddMonoidHom.mk' (fun g => C.comp g f) (fun a b => C.comp_add_left a b f)

theorem d_add' {x y : C.Obj} (a b : C.Hom x y) : C.d (a + b) = C.d a + C.d b := C.d_add a b
theorem d_neg' {x y : C.Obj} (a : C.Hom x y) : C.d (-a) = -C.d a := (dHom x y).map_neg a
theorem d_zero' {x y : C.Obj} : C.d (0 : C.Hom x y) = 0 := (dHom x y).map_zero
theorem d_sub' {x y : C.Obj} (a b : C.Hom x y) : C.d (a - b) = C.d a - C.d b :=
  (dHom x y).map_sub a b
theorem e_add' {x y : C.Obj} (a b : C.Hom x y) : C.eps (a + b) = C.eps a + C.eps b :=
  C.eps_add a b
theorem e_neg' {x y : C.Obj} (a : C.Hom x y) : C.eps (-a) = -C.eps a := (eHom x y).map_neg a
theorem e_zero' {x y : C.Obj} : C.eps (0 : C.Hom x y) = 0 := (eHom x y).map_zero
theorem e_sub' {x y : C.Obj} (a b : C.Hom x y) : C.eps (a - b) = C.eps a - C.eps b :=
  (eHom x y).map_sub a b
theorem cr_add {x y z : C.Obj} (g : C.Hom y z) (a b : C.Hom x y) :
    C.comp g (a + b) = C.comp g a + C.comp g b := C.comp_add_right g a b
theorem cr_neg {x y z : C.Obj} (g : C.Hom y z) (a : C.Hom x y) :
    C.comp g (-a) = -C.comp g a := (clHom g).map_neg a
theorem cr_zero {x y z : C.Obj} (g : C.Hom y z) : C.comp g (0 : C.Hom x y) = 0 :=
  (clHom g).map_zero
theorem cr_sub {x y z : C.Obj} (g : C.Hom y z) (a b : C.Hom x y) :
    C.comp g (a - b) = C.comp g a - C.comp g b := (clHom g).map_sub a b
theorem cl_add {x y z : C.Obj} (a b : C.Hom y z) (f : C.Hom x y) :
    C.comp (a + b) f = C.comp a f + C.comp b f := C.comp_add_left a b f
theorem cl_neg {x y z : C.Obj} (a : C.Hom y z) (f : C.Hom x y) :
    C.comp (-a) f = -C.comp a f := (crHom f).map_neg a
theorem cl_zero {x y z : C.Obj} (f : C.Hom x y) : C.comp (0 : C.Hom y z) f = 0 :=
  (crHom f).map_zero
theorem cl_sub {x y z : C.Obj} (a b : C.Hom y z) (f : C.Hom x y) :
    C.comp (a - b) f = C.comp a f - C.comp b f := (crHom f).map_sub a b

theorem d_eps' {x y : C.Obj} (a : C.Hom x y) : C.d (C.eps a) = -C.eps (C.d a) := by
  have h := C.eps_d (C.eps a)
  rw [C.eps_eps] at h
  have h2 := congrArg C.eps h
  rw [C.eps_eps] at h2
  rw [h2, hneg, e_neg']

theorem eps_id' (x : C.Obj) : C.eps (C.id x) = C.id x := by
  rw [C.isDeg_eps 0 _ (C.isDeg_id x)]; rfl

theorem eps_deg0 {x y : C.Obj} (a : C.Hom x y) (h : C.isDeg 0 a) : C.eps a = a := by
  rw [C.isDeg_eps 0 _ h]; rfl

theorem degc {x y : C.Obj} {m n : Int} {a : C.Hom x y} (h : C.isDeg m a) (e : m = n) :
    C.isDeg n a := e ▸ h

theorem deg_eps {x y : C.Obj} {n : Int} {a : C.Hom x y} (h : C.isDeg n a) :
    C.isDeg n (C.eps a) := by
  rw [C.isDeg_eps n a h]
  split
  · exact h
  · exact C.isDeg_neg n a h

theorem deg_sub {x y : C.Obj} {n : Int} {a b : C.Hom x y} (ha : C.isDeg n a)
    (hb : C.isDeg n b) : C.isDeg n (a - b) :=
  C.isDeg_add n a (-b) ha (C.isDeg_neg n b hb)

theorem deg_comp {x y z : C.Obj} {p q n : Int} {g : C.Hom y z} {f : C.Hom x y}
    (hg : C.isDeg q g) (hf : C.isDeg p f) (e : q + p = n) : C.isDeg n (C.comp g f) :=
  degc (C.isDeg_comp q p g f hg hf) e

theorem d_comp' {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) :
    C.d (C.comp g f) = C.comp (C.d g) f + C.comp (C.eps g) (C.d f) := C.d_comp g f

end Basic

section Cyl
variable (C : DGCategory.{1, 0}) {x y : C.Obj} (f : C.Hom x y)

abbrev T3 := C.Hom x x × C.Hom y y × C.Hom x y

def emul (p q : T3 C (x := x) (y := y)) : T3 C (x := x) (y := y) :=
  (C.comp p.1 q.1, C.comp p.2.1 q.2.1, C.comp p.2.2 q.1 + C.comp (C.eps p.2.1) q.2.2)
def ed (p : T3 C (x := x) (y := y)) : T3 C (x := x) (y := y) :=
  (C.d p.1, C.d p.2.1, C.comp f p.1 - C.comp p.2.1 f - C.d p.2.2)
def eeps (p : T3 C (x := x) (y := y)) : T3 C (x := x) (y := y) :=
  (C.eps p.1, C.eps p.2.1, -C.eps p.2.2)
def edeg (n : Int) (p : T3 C (x := x) (y := y)) : Prop :=
  C.isDeg n p.1 ∧ C.isDeg n p.2.1 ∧ C.isDeg (n - 1) p.2.2

variable {C f}

theorem t_ext {p q : T3 C (x := x) (y := y)} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1)
    (h3 : p.2.2 = q.2.2) : p = q := Prod.ext h1 (Prod.ext h2 h3)

def Ecyl (hf0 : C.isDeg 0 f) (hdf : C.d f = 0) : DGAlgebra where
  carrier := T3 C (x := x) (y := y)
  zero := 0
  one := (C.id x, C.id y, 0)
  add := (· + ·)
  neg := fun p => -p
  mul := emul C
  d := ed C f
  eps := eeps C
  isDeg := edeg C
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := by
    rintro ⟨a, b, h⟩ ⟨a', b', h'⟩ ⟨a'', b'', h''⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [emul, C.comp_assoc, cl_add, cr_add, C.eps_comp]
    abel
  one_mul := by
    rintro ⟨a, b, h⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [emul, C.id_comp, cl_zero, eps_id', zero_add]
  mul_one := by
    rintro ⟨a, b, h⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [emul, C.comp_id, cr_zero, add_zero]
  left_distrib := by
    rintro ⟨a, b, h⟩ ⟨a', b', h'⟩ ⟨a'', b'', h''⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [emul, Prod.fst_add, Prod.snd_add, cr_add]
    abel
  right_distrib := by
    rintro ⟨a, b, h⟩ ⟨a', b', h'⟩ ⟨a'', b'', h''⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [emul, Prod.fst_add, Prod.snd_add, cl_add, e_add']
    abel
  d_add := by
    rintro ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [ed, Prod.fst_add, Prod.snd_add, d_add', cl_add, cr_add]
    abel
  d_d := by
    rintro ⟨a, b, h⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [ed, C.d_d, d_sub', d_comp', hdf, cl_zero, cr_zero,
      eps_deg0 f hf0]
    · rfl
    · rfl
    · show _ = (0 : C.Hom x y)
      simp only [hzero]; abel
  d_mul := by
    rintro ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [ed, emul, eeps, Prod.fst_add, Prod.snd_add, d_comp',
      d_add', d_sub', d_neg', d_eps', cl_add, cl_sub, cl_neg, cr_add, cr_sub, cr_neg,
      C.comp_assoc, C.eps_eps, hdf, cr_zero, cl_zero, eps_deg0 f hf0, hadd]
    abel
  eps_add := by
    rintro ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [eeps, Prod.fst_add, Prod.snd_add, e_add']
    abel
  eps_mul := by
    rintro ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [eeps, emul, e_add', C.eps_comp, C.eps_eps, cl_neg,
      cr_neg]
    abel
  eps_eps := by
    rintro ⟨a, b, h⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [eeps, C.eps_eps, e_neg', neg_neg]
  eps_d := by
    rintro ⟨a, b, h⟩
    refine t_ext ?_ ?_ ?_ <;> simp only [eeps, ed, Prod.fst_neg, Prod.snd_neg, e_sub', e_neg',
      C.eps_comp, eps_deg0 f hf0, d_neg', d_eps', C.eps_eps, hneg, hzero, neg_neg]
  isDeg_zero := fun n => ⟨C.isDeg_zero n, C.isDeg_zero n, C.isDeg_zero (n - 1)⟩
  isDeg_one := ⟨C.isDeg_id x, C.isDeg_id y, C.isDeg_zero _⟩
  isDeg_add := by
    rintro n ⟨a, b, h⟩ ⟨a', b', h'⟩ ⟨d1, d2, d3⟩ ⟨d1', d2', d3'⟩
    exact ⟨C.isDeg_add _ _ _ d1 d1', C.isDeg_add _ _ _ d2 d2', C.isDeg_add _ _ _ d3 d3'⟩
  isDeg_neg := by
    rintro n ⟨a, b, h⟩ ⟨d1, d2, d3⟩
    exact ⟨C.isDeg_neg _ _ d1, C.isDeg_neg _ _ d2, C.isDeg_neg _ _ d3⟩
  isDeg_mul := by
    rintro p q ⟨a, b, h⟩ ⟨a', b', h'⟩ ⟨d1, d2, d3⟩ ⟨d1', d2', d3'⟩
    refine ⟨C.isDeg_comp _ _ _ _ d1 d1', C.isDeg_comp _ _ _ _ d2 d2', ?_⟩
    exact C.isDeg_add _ _ _ (deg_comp d3 d1' (by ring)) (deg_comp (deg_eps d2) d3' (by ring))
  isDeg_d := by
    rintro n ⟨a, b, h⟩ ⟨d1, d2, d3⟩
    refine ⟨C.isDeg_d _ _ d1, C.isDeg_d _ _ d2, ?_⟩
    refine deg_sub (deg_sub (deg_comp hf0 d1 (by ring)) (deg_comp d2 hf0 (by ring)))
      (degc (C.isDeg_d _ _ d3) (by ring))
  isDeg_eps := by
    rintro n ⟨a, b, h⟩ ⟨d1, d2, d3⟩
    have e1 := C.isDeg_eps _ _ d1
    have e2 := C.isDeg_eps _ _ d2
    have e3 := C.isDeg_eps _ _ d3
    by_cases hn : n % 2 = 0
    · have hn' : ¬ (n - 1) % 2 = 0 := by omega
      simp only [hn, hn', if_true, if_false] at e1 e2 e3 ⊢
      refine t_ext ?_ ?_ ?_ <;> simp only [eeps, e1, e2, e3, hneg, neg_neg]
    · have hn' : (n - 1) % 2 = 0 := by omega
      simp only [hn, hn', if_true, if_false] at e1 e2 e3 ⊢
      refine t_ext ?_ ?_ ?_ <;> simp only [eeps, e1, e2, e3, hneg, Prod.fst_neg, Prod.snd_neg]
  isDeg_disjoint := by
    rintro p q ⟨a, b, h⟩ hpq ⟨d1, d2, d3⟩ ⟨d1', d2', d3'⟩
    refine t_ext (C.isDeg_disjoint _ _ _ hpq d1 d1') (C.isDeg_disjoint _ _ _ hpq d2 d2')
      (C.isDeg_disjoint _ _ _ (by omega) d3 d3')

def pHom (hf0 : C.isDeg 0 f) (hdf : C.d f = 0) : DGAHom (Ecyl hf0 hdf) (EndDGA C x) where
  toFun p := p.1
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h.1

def qHom (hf0 : C.isDeg 0 f) (hdf : C.d f = 0) : DGAHom (Ecyl hf0 hdf) (EndDGA C y) where
  toFun p := p.2.1
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h.2.1

theorem cyc_iff (hf0 : C.isDeg 0 f) (hdf : C.d f = 0) (p : (Ecyl hf0 hdf).carrier) :
    (Ecyl hf0 hdf).d p = (Ecyl hf0 hdf).zero ↔
      C.d p.1 = 0 ∧ C.d p.2.1 = 0 ∧ C.d p.2.2 = C.comp f p.1 - C.comp p.2.1 f := by
  show ed C f p = 0 ↔ _
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t => t.2.1) h
    have h3 := congrArg (fun t => t.2.2) h
    simp only [ed] at h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    have h3' : C.comp f p.1 - C.comp p.2.1 f - C.d p.2.2 = 0 := h3
    rw [sub_eq_zero] at h3'
    exact h3'.symm
  · rintro ⟨h1, h2, h3⟩
    refine t_ext h1 h2 ?_
    show C.comp f p.1 - C.comp p.2.1 f - C.d p.2.2 = 0
    rw [h3, sub_self]

theorem p_qi {g : C.Hom y x} {hx : C.Hom x x} (hf0 : C.isDeg 0 f) (hdf : C.d f = 0)
    (hg0 : C.isDeg 0 g) (hdg : C.d g = 0) (hhx : C.isDeg (-1) hx) {hy : C.Hom y y}
    (hhy : C.isDeg (-1) hy)
    (ex : C.comp g f - C.id x = C.d hx) (ey : C.comp f g - C.id y = C.d hy) :
    IsQuasiIso (pHom hf0 hdf) := by
  have dhx : C.d hx = C.comp g f - C.id x := ex.symm
  have dhy : C.d hy = C.comp f g - C.id y := ey.symm
  refine ⟨?_, ?_⟩
  · intro n a ha hda
    change C.Hom x x at a
    have hda' : C.d a = 0 := hda
    refine ⟨((a, C.comp f (C.comp a g), -(C.comp (C.eps (C.comp f a)) hx)) :
      T3 C (x := x) (y := y)), C.zero, ⟨ha, deg_comp hf0 (deg_comp ha hg0 (by ring)) (by ring),
      C.isDeg_neg _ _ (deg_comp (deg_eps (deg_comp hf0 ha (by ring))) hhx (by ring))⟩,
      ?_, C.isDeg_zero _, ?_⟩
    · refine (cyc_iff hf0 hdf _).2 ?_
      simp only [d_comp', d_neg', d_eps', C.eps_eps, hdf, hdg, hda', cl_zero, cr_zero, e_zero',
        neg_zero, zero_add, add_zero, dhx, cr_sub, C.comp_assoc, C.comp_id,
        eps_deg0 f hf0, eps_deg0 g hg0, C.eps_comp]
      refine ⟨trivial, trivial, ?_⟩
      abel
    · show C.add a (C.neg a) = C.d C.zero
      rw [C.add_neg, hzero, d_zero']
  · rintro n ⟨a, b, h⟩ ⟨da, db, dh⟩ hc ⟨α, hα, hαa⟩
    obtain ⟨hda, hdb, hdh⟩ := (cyc_iff hf0 hdf ((a, b, h) : T3 C (x := x) (y := y))).1 hc
    change C.Hom x x at α
    simp only at hda hdb hdh
    have hαa' : a = C.d α := hαa
    let h' := h - C.comp f α
    let b1 := -(C.comp h' g) - C.comp (C.eps b) hy
    let w := h' + C.comp b1 f
    let b0 := b1 - C.comp w g
    let k := C.comp (C.eps w) hx
    have dh' : C.isDeg (n - 1) h' := deg_sub dh (deg_comp hf0 hα (by ring))
    have db1 : C.isDeg (n - 1) b1 := deg_sub (C.isDeg_neg _ _ (deg_comp dh' hg0 (by ring)))
      (deg_comp (deg_eps db) hhy (by ring))
    have dw : C.isDeg (n - 1) w := C.isDeg_add _ _ _ dh' (deg_comp db1 hf0 (by ring))
    refine ⟨((α, b0, k) : T3 C (x := x) (y := y)), ⟨hα, deg_sub db1 (deg_comp dw hg0 (by ring)),
      deg_comp (deg_eps dw) hhx (by ring)⟩, ?_⟩
    show _ = ed C f _
    refine t_ext hαa' ?_ ?_
    · simp only [ed, b0, b1, w, k, h', d_comp', d_neg', d_sub', d_add', d_eps', C.eps_eps, hdf,
        hdg, hda, hdb, hdh, ← hαa', cl_zero, cr_zero, e_zero', e_neg', e_sub', e_add',
        neg_zero, zero_add, add_zero, dhx, dhy, cr_sub, cr_add, cr_neg, cl_sub, cl_add, cl_neg,
        C.comp_assoc, C.comp_id, C.id_comp, eps_deg0 f hf0, eps_deg0 g hg0, C.eps_comp, eps_id']
      abel
    · simp only [ed, b0, b1, w, k, h', d_comp', d_neg', d_sub', d_add', d_eps', C.eps_eps, hdf,
        hdg, hda, hdb, hdh, ← hαa', cl_zero, cr_zero, e_zero', e_neg', e_sub', e_add',
        neg_zero, zero_add, add_zero, dhx, dhy, cr_sub, cr_add, cr_neg, cl_sub, cl_add, cl_neg,
        C.comp_assoc, C.comp_id, C.id_comp, eps_deg0 f hf0, eps_deg0 g hg0, C.eps_comp, eps_id']
      abel

theorem q_qi {g : C.Hom y x} {hx : C.Hom x x} (hf0 : C.isDeg 0 f) (hdf : C.d f = 0)
    (hg0 : C.isDeg 0 g) (hdg : C.d g = 0) (hhx : C.isDeg (-1) hx) {hy : C.Hom y y}
    (hhy : C.isDeg (-1) hy)
    (ex : C.comp g f - C.id x = C.d hx) (ey : C.comp f g - C.id y = C.d hy) :
    IsQuasiIso (qHom hf0 hdf) := by
  have dhx : C.d hx = C.comp g f - C.id x := ex.symm
  have dhy : C.d hy = C.comp f g - C.id y := ey.symm
  refine ⟨?_, ?_⟩
  · intro n b hb hdb
    change C.Hom y y at b
    have hdb' : C.d b = 0 := hdb
    refine ⟨((C.comp g (C.comp b f), b, C.comp hy (C.comp b f)) :
      T3 C (x := x) (y := y)), C.zero, ⟨deg_comp hg0 (deg_comp hb hf0 (by ring)) (by ring), hb,
      deg_comp hhy (deg_comp hb hf0 (by ring)) (by ring)⟩,
      ?_, C.isDeg_zero _, ?_⟩
    · refine (cyc_iff hf0 hdf _).2 ?_
      simp only [d_comp', d_neg', d_eps', C.eps_eps, hdf, hdg, hdb', cl_zero, cr_zero, e_zero',
        neg_zero, zero_add, add_zero, dhy, cl_sub, C.comp_assoc, C.id_comp,
        eps_deg0 f hf0, eps_deg0 g hg0, C.eps_comp]
      refine ⟨trivial, trivial, ?_⟩
      trivial
    · show C.add b (C.neg b) = C.d C.zero
      rw [C.add_neg, hzero, d_zero']
  · rintro n ⟨a, b, h⟩ ⟨da, db, dh⟩ hc ⟨β, hβ, hβb⟩
    obtain ⟨hda, hdb, hdh⟩ := (cyc_iff hf0 hdf ((a, b, h) : T3 C (x := x) (y := y))).1 hc
    change C.Hom y y at β
    have hβb' : b = C.d β := hβb
    let h' := h + C.comp β f
    let a1 := C.comp g h' - C.comp hx a
    let w := h' - C.comp f a1
    let a0 := a1 + C.comp g w
    let k := C.comp hy w
    have dh' : C.isDeg (n - 1) h' := C.isDeg_add _ _ _ dh (deg_comp hβ hf0 (by ring))
    have da1 : C.isDeg (n - 1) a1 := deg_sub (deg_comp hg0 dh' (by ring))
      (deg_comp hhx da (by ring))
    have dw : C.isDeg (n - 1) w := deg_sub dh' (deg_comp hf0 da1 (by ring))
    refine ⟨((a0, β, k) : T3 C (x := x) (y := y)),
      ⟨C.isDeg_add _ _ _ da1 (deg_comp hg0 dw (by ring)), hβ,
      deg_comp hhy dw (by ring)⟩, ?_⟩
    show _ = ed C f _
    refine t_ext ?_ hβb' ?_
    · simp only [ed, a0, a1, w, k, h', d_comp', d_neg', d_sub', d_add', d_eps', C.eps_eps, hdf,
        hdg, hda, hdb, hdh, ← hβb', cl_zero, cr_zero, e_zero', e_neg', e_sub', e_add',
        neg_zero, zero_add, add_zero, dhx, dhy, cr_sub, cr_add, cr_neg, cl_sub, cl_add, cl_neg,
        C.comp_assoc, C.comp_id, C.id_comp, eps_deg0 f hf0, eps_deg0 g hg0, C.eps_comp, eps_id']
      abel
    · simp only [ed, a0, a1, w, k, h', d_comp', d_neg', d_sub', d_add', d_eps', C.eps_eps, hdf,
        hdg, hda, hdb, hdh, ← hβb', cl_zero, cr_zero, e_zero', e_neg', e_sub', e_add',
        neg_zero, zero_add, add_zero, dhx, dhy, cr_sub, cr_add, cr_neg, cl_sub, cl_add, cl_neg,
        C.comp_assoc, C.comp_id, C.id_comp, eps_deg0 f hf0, eps_deg0 g hg0, C.eps_comp, eps_id']
      abel

end Cyl

end OMA.X113w8G

namespace OMA.X113w8G
open OMA.S_mo_269869

theorem dga_self_add (A : DGAlgebra) (t : A.carrier) (h : A.add t t = t) : t = A.zero := by
  have h2 : A.add (A.add t t) (A.neg t) = A.zero := by rw [h]; exact A.add_neg _
  rw [A.add_assoc, A.add_neg, A.add_comm, A.zero_add] at h2
  exact h2

theorem dga_hom_zero {A B : DGAlgebra} (φ : DGAHom A B) : φ.toFun A.zero = B.zero := by
  apply dga_self_add
  rw [← φ.map_add, A.zero_add]

theorem dga_neg_unique (B : DGAlgebra) (u v : B.carrier) (h : B.add u v = B.zero) :
    v = B.neg u := by
  have : B.add (B.add (B.neg u) u) v = B.neg u := by
    rw [B.add_assoc, h, B.add_comm, B.zero_add]
  rw [B.add_comm (B.neg u) u, B.add_neg, B.zero_add] at this
  exact this

theorem dga_hom_neg {A B : DGAlgebra} (φ : DGAHom A B) (a : A.carrier) :
    φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  apply dga_neg_unique
  rw [← φ.map_add, A.add_neg, dga_hom_zero]

def compHom {E B A : DGAlgebra} (ψ : DGAHom B A) (p : DGAHom E B) : DGAHom E A where
  toFun e := ψ.toFun (p.toFun e)
  map_one := by rw [p.map_one, ψ.map_one]
  map_add a b := by rw [p.map_add, ψ.map_add]
  map_mul a b := by rw [p.map_mul, ψ.map_mul]
  map_d a := by rw [p.map_d, ψ.map_d]
  map_eps a := by rw [p.map_eps, ψ.map_eps]
  map_deg n a h := ψ.map_deg n _ (p.map_deg n a h)

theorem qi_comp_iso {E A B : DGAlgebra} (p : DGAHom E B) (hp : IsQuasiIso p)
    (φ : DGAIso A B) : IsQuasiIso (compHom φ.invHom p) := by
  refine ⟨?_, ?_⟩
  · intro n yA hyA hdyA
    have hyB : B.isDeg n (φ.toHom.toFun yA) := φ.toHom.map_deg n yA hyA
    have hdyB : B.d (φ.toHom.toFun yA) = B.zero := by
      rw [← φ.toHom.map_d, hdyA, dga_hom_zero]
    obtain ⟨x0, b, hx0, hc, hb, heq⟩ := hp.1 n _ hyB hdyB
    refine ⟨x0, φ.invHom.toFun b, hx0, hc, φ.invHom.map_deg _ _ hb, ?_⟩
    show A.add (φ.invHom.toFun (p.toFun x0)) (A.neg yA) = A.d (φ.invHom.toFun b)
    have heq' : B.add (p.toFun x0) (B.neg (φ.toHom.toFun yA)) = B.d b := heq
    rw [← φ.invHom.map_d, ← heq', φ.invHom.map_add, dga_hom_neg, φ.left_inv]
  · rintro n x0 hx0 hc ⟨b, hb, hxb⟩
    refine hp.2 n x0 hx0 hc ⟨φ.toHom.toFun b, φ.toHom.map_deg _ _ hb, ?_⟩
    have hxb' : φ.invHom.toFun (p.toFun x0) = A.d b := hxb
    rw [← φ.right_inv (p.toFun x0), hxb', φ.toHom.map_d]

theorem part2 : ∀ A B, Cond3 A B → Cond2 A B := by
  rintro A B ⟨C, x, y, ⟨f, g, hx, hy, hf0, hdf, hg0, hdg, hhx, ex, hhy, ey⟩, ⟨φ⟩, ⟨ψ⟩⟩
  exact ⟨Ecyl hf0 hdf, compHom φ.invHom (pHom hf0 hdf), compHom ψ.invHom (qHom hf0 hdf),
    qi_comp_iso _ (p_qi hf0 hdf hg0 hdg hhx hhy ex ey) φ,
    qi_comp_iso _ (q_qi hf0 hdf hg0 hdg hhx hhy ex ey) ψ⟩

end OMA.X113w8G


namespace OMA.X114w3P4
open OMA.S_mo_269869

def bmul (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1, p.1 * q.2 + p.2 * q.1)
def bd (p : ℤ × ℤ) : ℤ × ℤ := (p.2, 0)
def beps (p : ℤ × ℤ) : ℤ × ℤ := (p.1, -p.2)
def bdeg (n : Int) (p : ℤ × ℤ) : Prop :=
  (n = 0 ∧ p.2 = 0) ∨ (n = -1 ∧ p.1 = 0) ∨ p = 0

abbrev H (a b : Bool) := {p : ℤ × ℤ // (a && b) = false → p = 0}

theorem hz {a b : Bool} (f : H a b) (h : (a && b) = false) : f.1 = 0 := f.2 h

theorem comp_ok (a b c : Bool) (g : H b c) (f : H a b) :
    (a && c) = false → bmul g.1 f.1 = 0 := by
  intro h
  cases a
  · rw [f.2 (by simp)]; simp [bmul]
  · cases c
    · rw [g.2 (by simp)]; simp [bmul]
    · simp at h

theorem idc (a b : Bool) (f : H a b) :
    bmul (if b = true then ((1, 0) : ℤ × ℤ) else 0) f.1 = f.1 := by
  cases b
  · have := f.2 (by simp); simp [this, bmul]
  · simp [bmul]

theorem cid (a b : Bool) (f : H a b) :
    bmul f.1 (if a = true then ((1, 0) : ℤ × ℤ) else 0) = f.1 := by
  cases a
  · have := f.2 (by simp); simp [this, bmul]
  · simp [bmul]

def cat : DGCategory.{1, 0} where
  Obj := ULift Bool
  Hom a b := H a.down b.down
  zero := ⟨0, fun _ => rfl⟩
  add f g := ⟨f.1 + g.1, fun h => by rw [f.2 h, g.2 h]; rfl⟩
  neg f := ⟨-f.1, fun h => by rw [f.2 h]; rfl⟩
  id a := ⟨if a.down then (1, 0) else 0, fun h => by
    cases ha : a.down <;> simp_all⟩
  comp {a b c} g f := ⟨bmul g.1 f.1, comp_ok a.down b.down c.down g f⟩
  d f := ⟨bd f.1, fun h => by rw [f.2 h]; rfl⟩
  eps f := ⟨beps f.1, fun h => by rw [f.2 h]; rfl⟩
  isDeg n f := bdeg n f.1
  add_assoc a b c := Subtype.ext (add_assoc _ _ _)
  add_comm a b := Subtype.ext (add_comm _ _)
  zero_add a := Subtype.ext (zero_add _)
  add_neg a := Subtype.ext (add_neg_cancel _)
  comp_assoc h g f := Subtype.ext (by
    simp only [bmul]; ext <;> simp only <;> ring)
  id_comp {x y} f := Subtype.ext (idc x.down y.down f)
  comp_id {x y} f := Subtype.ext (cid x.down y.down f)
  comp_add_left g₁ g₂ f := Subtype.ext (by
    simp only [bmul]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
  comp_add_right g f₁ f₂ := Subtype.ext (by
    simp only [bmul]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
  d_add a b := Subtype.ext (by simp only [bd]; ext <;> simp)
  d_d a := Subtype.ext (by simp [bd])
  d_comp g f := Subtype.ext (by
    simp only [bd, bmul, beps]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
  eps_add a b := Subtype.ext (by simp only [beps]; ext <;> simp; ring)
  eps_comp g f := Subtype.ext (by
    simp only [bmul, beps]; ext <;> simp only <;> ring)
  eps_eps a := Subtype.ext (by simp [beps])
  eps_d a := Subtype.ext (by simp only [beps, bd]; ext <;> simp)
  isDeg_zero n := Or.inr (Or.inr rfl)
  isDeg_id x := by
    cases hx : x.down
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl ⟨rfl, by simp⟩
  isDeg_add n a b ha hb := by
    obtain ⟨a, ha'⟩ := a
    obtain ⟨b, hb'⟩ := b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [bdeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
      Prod.snd_zero] at ha hb ⊢
    omega
  isDeg_neg n a ha := by
    obtain ⟨⟨a1, a2⟩, ha'⟩ := a
    simp only [bdeg, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero,
      Prod.snd_zero] at ha ⊢
    omega
  isDeg_comp q p g f hg hf := by
    obtain ⟨⟨a1, a2⟩, ha'⟩ := g
    obtain ⟨⟨b1, b2⟩, hb'⟩ := f
    simp only [bdeg, bmul, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hg hf ⊢
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst_vars <;> simp
  isDeg_d n a ha := by
    obtain ⟨⟨a1, a2⟩, ha'⟩ := a
    show bdeg (n + 1) (bd (a1, a2))
    change bdeg n (a1, a2) at ha
    simp only [bdeg, bd, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at ha ⊢
    simp only [and_true]
    omega
  isDeg_eps n a ha := by
    obtain ⟨⟨a1, a2⟩, ha'⟩ := a
    simp only [bdeg, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at ha
    apply Subtype.ext
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst_vars
    · simp [beps]
    · split
      · simp at *
      · show beps (0, a2) = -(0, a2)
        simp [beps]
    · split
      · simp [beps]
      · show beps (0, 0) = -(0, 0)
        simp [beps]
  isDeg_disjoint p q a hpq hp hq := by
    obtain ⟨⟨a1, a2⟩, ha'⟩ := a
    apply Subtype.ext
    simp only [bdeg, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hp hq
    show ((a1, a2) : ℤ × ℤ) = 0
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    omega

def xF : cat.Obj := ULift.up false
def xT : cat.Obj := ULift.up true

def isoRefl (A : DGAlgebra) : DGAIso A A where
  toHom := ⟨fun a => a, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ h => h⟩
  invHom := ⟨fun a => a, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ h => h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem iso_FT : IsoInHo cat xF xT := by
  refine ⟨cat.zero, cat.zero, cat.zero, ⟨(0, -1), fun h => by simp [xT] at h⟩,
    cat.isDeg_zero 0, rfl, cat.isDeg_zero 0, rfl, cat.isDeg_zero _, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show bmul 0 0 + -(if false = true then ((1, 0) : ℤ × ℤ) else 0) = bd 0
    simp [bmul, bd]
  · show bdeg (-1) ((0, -1) : ℤ × ℤ)
    simp [bdeg]
  · apply Subtype.ext
    show bmul 0 0 + -(if true = true then ((1, 0) : ℤ × ℤ) else 0) = bd (0, -1)
    simp [bmul, bd]

theorem self_add_eq (A : DGAlgebra) (t : A.carrier) (h : A.add t t = t) : t = A.zero := by
  have h2 : A.add (A.add t t) (A.neg t) = A.zero := by rw [h]; exact A.add_neg _
  rw [A.add_assoc, A.add_neg, A.add_comm, A.zero_add] at h2
  exact h2

theorem hom_zero {A B : DGAlgebra} (φ : DGAHom A B) : φ.toFun A.zero = B.zero := by
  apply self_add_eq
  rw [← φ.map_add, A.zero_add]

theorem not_c1 : ¬ Cond1 (EndDGA cat xF) (EndDGA cat xT) := by
  rintro ⟨φ, -⟩
  have h1 := φ.map_one
  have h0 := hom_zero φ
  have e : (EndDGA cat xF).one = (EndDGA cat xF).zero := Subtype.ext (by
    show (if false = true then ((1, 0) : ℤ × ℤ) else 0) = 0
    simp)
  rw [e, h0] at h1
  have := congrArg (fun t : H true true => t.1.1) h1
  change (0 : ℤ) = (if true = true then ((1, 0) : ℤ × ℤ) else 0).1 at this
  simp at this

theorem part4 : ∃ A B, Cond3 A B ∧ ¬ Cond1 A B :=
  ⟨EndDGA cat xF, EndDGA cat xT, ⟨cat, xF, xT, iso_FT, ⟨isoRefl _⟩, ⟨isoRefl _⟩⟩, not_c1⟩

end OMA.X114w3P4


namespace OMA.X114w3P5
open OMA.S_mo_269869

theorem q_mod_add_zero {A : DGAlgebra} (M : DGMod A) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]


theorem q_modHom_map_zero {A : DGAlgebra} {M N : DGMod A}
    (f : DGModHom A M N) (n : Int) : f.comp n M.zero = N.zero := by
  have h : f.comp n M.zero = N.add (f.comp n M.zero) (f.comp n M.zero) := by
    have := f.map_add n M.zero M.zero
    rw [M.zero_add] at this
    exact this
  have h2 : N.add (f.comp n M.zero) (N.neg (f.comp n M.zero)) =
      N.add (N.add (f.comp n M.zero) (f.comp n M.zero)) (N.neg (f.comp n M.zero)) := by
    rw [← h]
  rw [N.add_neg, N.add_assoc, N.add_neg, q_mod_add_zero] at h2
  exact h2.symm


theorem q_modSum_zero {A : DGAlgebra} (M : DGMod A) (lo : Int) (len : Nat)
    (F : Int → M.carrier) (hF : ∀ k, lo ≤ k → k < lo + (len : Int) → F k = M.zero) :
    modSum M lo len F = M.zero := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [modSum]
    rw [ih (fun k h1 h2 => hF k h1 (by omega)),
        hF (lo + (n : Int)) (by omega) (by omega), M.zero_add]


theorem q_modSum_split {A : DGAlgebra} (M : DGMod A) (lo : Int) (a b : Nat)
    (F : Int → M.carrier) :
    modSum M lo (a + b) F = M.add (modSum M lo a F) (modSum M (lo + (a : Int)) b F) := by
  induction b with
  | zero => simp only [Nat.add_zero, modSum]; rw [q_mod_add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [modSum]
    rw [ih, M.add_assoc]
    have h : lo + (a : Int) + (n : Int) = lo + ((a + n : Nat) : Int) := by omega
    rw [h]


theorem q_modSum_eq_of_support {A : DGAlgebra} (M : DGMod A)
    (lo1 lo2 : Int) (len1 len2 : Nat) (F : Int → M.carrier)
    (h1 : ∀ k, (k < lo1 ∨ lo1 + (len1 : Int) ≤ k) → F k = M.zero)
    (h2 : ∀ k, (k < lo2 ∨ lo2 + (len2 : Int) ≤ k) → F k = M.zero) :
    modSum M lo1 len1 F = modSum M lo2 len2 F := by
  let lo := min lo1 lo2
  let hi := max (lo1 + (len1 : Int)) (lo2 + (len2 : Int))
  have step : ∀ (l : Int) (n : Nat),
      lo ≤ l → l + (n : Int) ≤ hi →
      (∀ k, (k < l ∨ l + (n : Int) ≤ k) → F k = M.zero) →
      modSum M l n F = modSum M lo (hi - lo).toNat F := by
    intro l n hlo hhi hsupp
    have hpre : (l - lo).toNat + n + (hi - (l + (n : Int))).toNat = (hi - lo).toNat := by omega
    rw [← hpre, q_modSum_split, q_modSum_split]
    have hz1 : modSum M lo (l - lo).toNat F = M.zero :=
      q_modSum_zero M lo _ F (fun k _ hk => hsupp k (Or.inl (by omega)))
    have hz2 : modSum M (lo + ((l - lo).toNat + n : Nat)) (hi - (l + (n : Int))).toNat F = M.zero :=
      q_modSum_zero M _ _ F (fun k hk _ => hsupp k (Or.inr (by omega)))
    have hl : lo + ((l - lo).toNat : Int) = l := by omega
    rw [hz1, M.zero_add, hl, hz2, q_mod_add_zero]
  rw [step lo1 len1 (Int.min_le_left _ _) (Int.le_max_left _ _) h1,
      step lo2 len2 (Int.min_le_right _ _) (Int.le_max_right _ _) h2]


theorem q_compMod_eq_sum {A : DGAlgebra} {M N P : DGMod A}
    (g : DGModHom A N P) (f : DGModHom A M N) (n : Int) (x : M.carrier)
    (lo hi : Int) (hsupp : ∀ p, (p < lo ∨ hi < p) → ∀ y, f.comp p y = N.zero) :
    (DGModHom.compMod g f).comp n x =
      modSum P lo (hi - lo + 1).toNat (fun p => g.comp (n - p) (f.comp p x)) := by
  dsimp only [DGModHom.compMod]
  have hf := Classical.choose_spec (Classical.choose_spec f.finite_support)
  apply q_modSum_eq_of_support
  · intro p hp
    have hlt : p < Classical.choose f.finite_support ∨
        Classical.choose (Classical.choose_spec f.finite_support) < p := by omega
    rw [hf p hlt x, q_modHom_map_zero]
  · intro p hp
    have hlt : p < lo ∨ hi < p := by omega
    rw [hsupp p hlt x, q_modHom_map_zero]


section Grp
variable {A : DGAlgebra}

instance mAdd (M : DGMod A) : Add M.carrier := ⟨M.add⟩
instance mZero (M : DGMod A) : Zero M.carrier := ⟨M.zero⟩
instance mNeg (M : DGMod A) : Neg M.carrier := ⟨M.neg⟩
instance mSub (M : DGMod A) : Sub M.carrier := ⟨fun a b => M.add a (M.neg b)⟩

instance mACG (M : DGMod A) : AddCommGroup M.carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero a := by
    show M.add a M.zero = a
    rw [M.add_comm, M.zero_add]
  add_comm := M.add_comm
  neg_add_cancel a := by
    show M.add (M.neg a) a = M.zero
    rw [M.add_comm, M.add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

theorem self_zero {G : Type} [AddCommGroup G] (t : G) (h : t = t + t) : t = 0 := by
  calc t = (t + t) - t := by abel
    _ = t - t := by rw [← h]
    _ = 0 := sub_self _

theorem msmul_zero (M : DGMod A) (a : A.carrier) : M.smul a 0 = 0 :=
  (AddMonoidHom.mk' (M.smul a) (M.smul_add a)).map_zero
theorem msmul_neg (M : DGMod A) (a : A.carrier) (x : M.carrier) : M.smul a (-x) = -M.smul a x :=
  (AddMonoidHom.mk' (M.smul a) (M.smul_add a)).map_neg x
theorem msmul_addr (M : DGMod A) (a : A.carrier) (x y : M.carrier) :
    M.smul a (x + y) = M.smul a x + M.smul a y := M.smul_add a x y
theorem md_add (M : DGMod A) (x y : M.carrier) : M.d (x + y) = M.d x + M.d y := M.d_add x y
theorem meps_add (M : DGMod A) (x y : M.carrier) : M.eps (x + y) = M.eps x + M.eps y :=
  M.eps_add x y
theorem md_zero (M : DGMod A) : M.d 0 = 0 := (AddMonoidHom.mk' M.d M.d_add).map_zero
theorem md_neg (M : DGMod A) (x : M.carrier) : M.d (-x) = -M.d x :=
  (AddMonoidHom.mk' M.d M.d_add).map_neg x
theorem mzero_smul (M : DGMod A) (x : M.carrier) : M.smul A.zero x = 0 := by
  apply self_zero
  have := M.add_smul A.zero A.zero x
  rw [A.zero_add] at this
  exact this
theorem hmap_add {M N : DGMod A} (f : DGModHom A M N) (n : Int) (x y : M.carrier) :
    f.comp n (x + y) = f.comp n x + f.comp n y := f.map_add n x y
theorem hmap_zero {M N : DGMod A} (f : DGModHom A M N) (n : Int) : f.comp n 0 = 0 :=
  (AddMonoidHom.mk' (f.comp n) (f.map_add n)).map_zero

theorem hext {M N : DGMod A} {f g : DGModHom A M N} (h : ∀ n x, f.comp n x = g.comp n x) :
    f = g := by
  rcases f with ⟨c1, _, _, _, _⟩
  rcases g with ⟨c2, _, _, _, _⟩
  have : c1 = c2 := funext fun n => funext fun x => h n x
  subst this
  rfl

end Grp

theorem cat_self_zero (C : DGCategory.{1, 0}) {a b : C.Obj} (t : C.Hom a b)
    (h : C.add t t = t) : t = C.zero := by
  have h2 : C.add (C.add t t) (C.neg t) = C.zero := by rw [h]; exact C.add_neg _
  rw [C.add_assoc, C.add_neg, C.add_comm, C.zero_add] at h2
  exact h2

theorem catd_zero (C : DGCategory.{1, 0}) {a b : C.Obj} : C.d (C.zero (x := a) (y := b)) = C.zero := by
  apply cat_self_zero
  rw [← C.d_add, C.zero_add]

theorem catd_id (C : DGCategory.{1, 0}) (a : C.Obj) : C.d (C.id a) = C.zero := by
  apply cat_self_zero
  have h := C.d_comp (C.id a) (C.id a)
  rw [C.id_comp, C.isDeg_eps 0 _ (C.isDeg_id a)] at h
  rw [if_pos (by decide), C.comp_id, C.id_comp] at h
  exact h.symm

def Fid (C : DGCategory.{1, 0}) : DGFunctor C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_d _ := rfl
  map_eps _ := rfl
  map_deg _ _ h := h

theorem qe_id (C : DGCategory.{1, 0}) : IsQuasiEquiv (Fid C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y n g hg hdg
    exact ⟨g, C.zero, hg, hdg, C.isDeg_zero _, (C.add_neg g).trans (catd_zero C).symm⟩
  · rintro x y n f - - ⟨h, hh, hfh⟩
    exact ⟨h, hh, hfh⟩
  · intro y
    refine ⟨y, C.id y, C.id y, C.zero, C.zero, C.isDeg_id y, catd_id C y, C.isDeg_id y,
      catd_id C y, C.isDeg_zero _, ?_, C.isDeg_zero _, ?_⟩ <;>
    · show C.add (C.comp (C.id y) (C.id y)) (C.neg (C.id y)) = C.d C.zero
      rw [C.id_comp, C.add_neg, catd_zero]


abbrev zA : DGAlgebra where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun a => -a
  mul := (· * ·)
  d := fun _ => 0
  eps := fun a => a
  isDeg := fun n a => n = 0 ∨ a = 0
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  one_mul := fun a => one_mul a
  mul_one := fun a => mul_one a
  left_distrib := fun a b c => mul_add a b c
  right_distrib := fun a b c => add_mul a b c
  d_add := fun _ _ => by simp
  d_d := fun _ => rfl
  d_mul := fun _ _ => by simp
  eps_add := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_eps := fun _ => rfl
  eps_d := fun _ => by simp
  isDeg_zero := fun _ => Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_add := by
    rintro n a b (h | h) (h' | h') <;> simp_all
  isDeg_neg := by
    rintro n a (h | h) <;> simp_all
  isDeg_mul := by
    rintro p q a b (h | h) (h' | h') <;> simp_all
  isDeg_d := fun _ _ _ => Or.inr rfl
  isDeg_eps := by
    rintro n a (h | h) <;> simp_all
  isDeg_disjoint := by
    rintro p q a hpq (h | h) (h' | h') <;> simp_all

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

abbrev mA : DGAlgebra where
  carrier := Mat
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun a => -a
  mul := (· * ·)
  d := fun _ => 0
  eps := fun a => a
  isDeg := fun n a => n = 0 ∨ a = 0
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  one_mul := fun a => one_mul a
  mul_one := fun a => mul_one a
  left_distrib := fun a b c => mul_add a b c
  right_distrib := fun a b c => add_mul a b c
  d_add := fun _ _ => by simp
  d_d := fun _ => rfl
  d_mul := fun _ _ => by simp
  eps_add := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_eps := fun _ => rfl
  eps_d := fun _ => by simp
  isDeg_zero := fun _ => Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_add := by
    rintro n a b (h | h) (h' | h') <;> simp_all
  isDeg_neg := by
    rintro n a (h | h) <;> simp_all
  isDeg_mul := by
    rintro p q a b (h | h) (h' | h') <;> simp_all
  isDeg_d := fun _ _ _ => Or.inr rfl
  isDeg_eps := by
    rintro n a (h | h) <;> simp_all
  isDeg_disjoint := by
    rintro p q a hpq (h | h) (h' | h') <;> simp_all

section ZMod
variable (M : DGMod zA)

theorem zs_mul (k l : ℤ) (x : M.carrier) : M.smul (k * l) x = M.smul k (M.smul l x) :=
  M.smul_assoc k l x
theorem zs_add (k l : ℤ) (x : M.carrier) : M.smul (k + l) x = M.smul k x + M.smul l x :=
  M.add_smul k l x
theorem zs_one (x : M.carrier) : M.smul 1 x = x := M.one_smul x
theorem zs_zero (x : M.carrier) : M.smul 0 x = 0 := mzero_smul M x
theorem zs_d (k : ℤ) (x : M.carrier) : M.d (M.smul k x) = M.smul k (M.d x) := by
  rw [M.d_smul]
  show M.smul 0 x + M.smul k (M.d x) = _
  rw [zs_zero, zero_add]
theorem zs_eps (k : ℤ) (x : M.carrier) : M.eps (M.smul k x) = M.smul k (M.eps x) :=
  M.eps_smul k x

def sm (a : Mat) (p : M.carrier × M.carrier) : M.carrier × M.carrier :=
  (M.smul (a 0 0) p.1 + M.smul (a 0 1) p.2, M.smul (a 1 0) p.1 + M.smul (a 1 1) p.2)

abbrev dbl : DGMod mA where
  carrier := M.carrier × M.carrier
  zero := 0
  add := (· + ·)
  neg := fun p => -p
  d p := (M.d p.1, M.d p.2)
  eps p := (M.eps p.1, M.eps p.2)
  isDeg n p := M.isDeg n p.1 ∧ M.isDeg n p.2
  smul := sm M
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  smul_assoc a b x := by
    show sm M (a * b) x = sm M a (sm M b x)
    ext <;> simp only [sm, Matrix.mul_apply, Fin.sum_univ_two, zs_add, zs_mul, msmul_addr] <;>
      abel
  one_smul x := by
    show sm M 1 x = x
    ext <;> simp [sm, zs_one, zs_zero]
  smul_add a x y := by
    show sm M a (x + y) = sm M a x + sm M a y
    ext <;> simp only [sm, Prod.fst_add, Prod.snd_add, msmul_addr] <;> abel
  add_smul a b x := by
    show sm M (a + b) x = sm M a x + sm M b x
    ext <;> simp only [sm, Prod.fst_add, Prod.snd_add, Matrix.add_apply, zs_add] <;> abel
  d_add x y := Prod.ext (M.d_add _ _) (M.d_add _ _)
  d_d x := Prod.ext (M.d_d _) (M.d_d _)
  d_smul a x := by
    show ((M.d (sm M a x).1, M.d (sm M a x).2) : M.carrier × M.carrier) =
      sm M 0 x + sm M a (M.d x.1, M.d x.2)
    ext <;> simp [sm, md_add, zs_d, zs_zero]
  eps_add x y := Prod.ext (M.eps_add _ _) (M.eps_add _ _)
  eps_smul a x := by
    show ((M.eps (sm M a x).1, M.eps (sm M a x).2) : M.carrier × M.carrier) =
      sm M a (M.eps x.1, M.eps x.2)
    ext <;> simp [sm, meps_add, zs_eps]
  eps_eps x := Prod.ext (M.eps_eps _) (M.eps_eps _)
  eps_d x := Prod.ext (M.eps_d _) (M.eps_d _)
  isDeg_zero n := ⟨M.isDeg_zero n, M.isDeg_zero n⟩
  isDeg_add n x y hx hy := ⟨M.isDeg_add n _ _ hx.1 hy.1, M.isDeg_add n _ _ hx.2 hy.2⟩
  isDeg_neg n x hx := ⟨M.isDeg_neg n _ hx.1, M.isDeg_neg n _ hx.2⟩
  isDeg_smul p q a x ha hx := by
    rcases ha with h | h
    · subst h
      have hs : ∀ (k : ℤ) (y : M.carrier), M.isDeg q y → M.isDeg (0 + q) (M.smul k y) :=
        fun k y hy => M.isDeg_smul 0 q k y (Or.inl rfl) hy
      exact ⟨M.isDeg_add _ _ _ (hs _ _ hx.1) (hs _ _ hx.2),
        M.isDeg_add _ _ _ (hs _ _ hx.1) (hs _ _ hx.2)⟩
    · have h' : a = 0 := h
      subst h'
      have : sm M 0 x = 0 := by ext <;> simp [sm, zs_zero]
      show M.isDeg (p + q) (sm M 0 x).1 ∧ M.isDeg (p + q) (sm M 0 x).2
      rw [this]
      exact ⟨M.isDeg_zero _, M.isDeg_zero _⟩
  isDeg_d n x hx := ⟨M.isDeg_d n _ hx.1, M.isDeg_d n _ hx.2⟩
  isDeg_eps n x hx := by
    have h1 := M.isDeg_eps n _ hx.1
    have h2 := M.isDeg_eps n _ hx.2
    split
    · rename_i hn
      rw [if_pos hn] at h1 h2
      exact Prod.ext h1 h2
    · rename_i hn
      rw [if_neg hn] at h1 h2
      exact Prod.ext h1 h2
  isDeg_disjoint p q x hpq hp hq :=
    Prod.ext (M.isDeg_disjoint p q _ hpq hp.1 hq.1) (M.isDeg_disjoint p q _ hpq hp.2 hq.2)

end ZMod

def gmap {M N : DGMod zA} (f : DGModHom zA M N) : DGModHom mA (dbl M) (dbl N) where
  comp n p := (f.comp n p.1, f.comp n p.2)
  map_add n x y := Prod.ext (f.map_add n _ _) (f.map_add n _ _)
  map_deg n k x hx := ⟨f.map_deg n k _ hx.1, f.map_deg n k _ hx.2⟩
  map_smul n a x := by
    have e : (if n % 2 = 0 then a else mA.eps a) = a := by split <;> rfl
    rw [e]
    have hs : ∀ k y, f.comp n (M.smul k y) = N.smul k (f.comp n y) := fun k y => by
      rw [f.map_smul]; split <;> rfl
    show ((f.comp n (sm M a x).1, f.comp n (sm M a x).2) : N.carrier × N.carrier) =
      sm N a (f.comp n x.1, f.comp n x.2)
    simp only [sm, hmap_add, hs]
  finite_support := by
    obtain ⟨lo, hi, h⟩ := f.finite_support
    exact ⟨lo, hi, fun n hn x => Prod.ext (h n hn x.1) (h n hn x.2)⟩

theorem modSum_dbl (M : DGMod zA) (lo : Int) (len : Nat) (F : Int → M.carrier × M.carrier) :
    modSum (dbl M) lo len F =
      (modSum M lo len (fun k => (F k).1), modSum M lo len (fun k => (F k).2)) := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [modSum]
    rw [ih]
    rfl

noncomputable def Gf : DGFunctor (DGModCat zA) (DGModCat mA) where
  obj := dbl
  map f := gmap f
  map_id M := hext fun n x => by
    show ((if n = 0 then x.1 else M.zero, if n = 0 then x.2 else M.zero) :
      M.carrier × M.carrier) = if n = 0 then x else (dbl M).zero
    split <;> rfl
  map_comp {M N P} g f := hext fun n x => by
    obtain ⟨lo, hi, h⟩ := f.finite_support
    show (((DGModHom.compMod g f).comp n x.1, (DGModHom.compMod g f).comp n x.2) :
      P.carrier × P.carrier) = (DGModHom.compMod (gmap g) (gmap f)).comp n x
    rw [q_compMod_eq_sum g f n x.1 lo hi h, q_compMod_eq_sum g f n x.2 lo hi h,
      q_compMod_eq_sum (gmap g) (gmap f) n x lo hi
        (fun p hp y => Prod.ext (h p hp y.1) (h p hp y.2))]
    exact (modSum_dbl (P : DGMod zA) lo _
      (fun p => (gmap g).comp (n - p) ((gmap f).comp p x))).symm
  map_add _ _ := hext fun _ _ => rfl
  map_d {M N} a := hext fun n x => by
    show (((DGModHom.dMod a).comp n x.1, (DGModHom.dMod a).comp n x.2) :
      N.carrier × N.carrier) = (DGModHom.dMod (gmap a)).comp n x
    simp only [DGModHom.dMod]
    split <;> rfl
  map_eps {M N} a := hext fun n x => by
    show (((DGModHom.epsMod a).comp n x.1, (DGModHom.epsMod a).comp n x.2) :
      N.carrier × N.carrier) = (DGModHom.epsMod (gmap a)).comp n x
    simp only [DGModHom.epsMod]
    split <;> rfl
  map_deg n a ha := fun m hm x => Prod.ext (ha m hm x.1) (ha m hm x.2)


def E11 : Mat := !![1, 0; 0, 0]
def E12 : Mat := !![0, 1; 0, 0]
def E21 : Mat := !![0, 0; 1, 0]
def scal (k : ℤ) : Mat := !![k, 0; 0, k]

theorem sm_E11 (M : DGMod zA) (p : M.carrier × M.carrier) : sm M E11 p = (p.1, 0) := by
  ext <;> simp [sm, E11, zs_one, zs_zero]
theorem sm_E21 (M : DGMod zA) (p : M.carrier × M.carrier) : sm M E21 p = (0, p.1) := by
  ext <;> simp [sm, E21, zs_one, zs_zero]
theorem sm_scal (M : DGMod zA) (k : ℤ) (p : M.carrier × M.carrier) :
    sm M (scal k) p = (M.smul k p.1, M.smul k p.2) := by
  ext <;> simp [sm, scal, zs_zero]

section Un
variable {M N : DGMod zA}

theorem gadd (g : DGModHom mA (dbl M) (dbl N)) (n : Int) (p q : M.carrier × M.carrier) :
    g.comp n (p + q) = g.comp n p + g.comp n q := g.map_add n p q

theorem gsm (g : DGModHom mA (dbl M) (dbl N)) (n : Int) (a : Mat) (p : M.carrier × M.carrier) :
    g.comp n (sm M a p) = sm N a (g.comp n p) := by
  rw [show sm M a p = (dbl M).smul a p from rfl, g.map_smul]
  split <;> rfl

def un (g : DGModHom mA (dbl M) (dbl N)) : DGModHom zA M N where
  comp n x := (g.comp n (x, 0)).1
  map_add n x y := by
    show (g.comp n (x + y, 0)).1 = (g.comp n (x, 0)).1 + (g.comp n (y, 0)).1
    have : ((x + y, 0) : M.carrier × M.carrier) = (x, 0) + (y, 0) := by simp
    rw [this, gadd g]
    rfl
  map_deg n k x hx := (g.map_deg n k (x, 0) ⟨hx, M.isDeg_zero k⟩).1
  map_smul n k x := by
    have e : (if n % 2 = 0 then k else zA.eps k) = k := by split <;> rfl
    rw [e]
    show (g.comp n (M.smul k x, 0)).1 = N.smul k (g.comp n (x, 0)).1
    have : ((M.smul k x, 0) : M.carrier × M.carrier) = sm M (scal k) (x, 0) := by
      rw [sm_scal]; simp [msmul_zero]
    rw [this, gsm, sm_scal]
  finite_support := by
    obtain ⟨lo, hi, h⟩ := g.finite_support
    exact ⟨lo, hi, fun n hn x => congrArg Prod.fst (h n hn (x, 0))⟩

theorem gun (g : DGModHom mA (dbl M) (dbl N)) : gmap (un g) = g := by
  apply hext
  intro n x
  have hx : x = sm M E11 (x.1, 0) + sm M E21 (x.2, 0) := by
    rw [sm_E11, sm_E21]; ext <;> simp
  show (((g.comp n (x.1, 0)).1, (g.comp n (x.2, 0)).1) : N.carrier × N.carrier) = g.comp n x
  conv_rhs => rw [hx]
  rw [gadd, gsm, gsm, sm_E11, sm_E21]
  ext <;> simp

theorem gmap_inj {f f' : DGModHom zA M N} (h : gmap f = gmap f') : f = f' :=
  hext fun n x => congrArg Prod.fst (congrArg (fun t => t.comp n (x, 0)) h)

theorem gmap_zero : gmap (DGModHom.zeroMod : DGModHom zA M N) = DGModHom.zeroMod :=
  hext fun _ _ => rfl

theorem gmap_d (f : DGModHom zA M N) : gmap (DGModHom.dMod f) = DGModHom.dMod (gmap f) :=
  Gf.map_d (x := M) (y := N) f

end Un

theorem qe_G12 : (∀ (x y : (DGModCat zA).Obj) (n : Int)
      (g : (DGModCat mA).Hom (Gf.obj x) (Gf.obj y)),
      (DGModCat mA).isDeg n g → (DGModCat mA).d g = (DGModCat mA).zero →
      ∃ (f : (DGModCat zA).Hom x y) (h : (DGModCat mA).Hom (Gf.obj x) (Gf.obj y)),
        (DGModCat zA).isDeg n f ∧ (DGModCat zA).d f = (DGModCat zA).zero ∧
        (DGModCat mA).isDeg (n - 1) h ∧
        (DGModCat mA).add (Gf.map f) ((DGModCat mA).neg g) = (DGModCat mA).d h) ∧
    (∀ (x y : (DGModCat zA).Obj) (n : Int) (f : (DGModCat zA).Hom x y),
      (DGModCat zA).isDeg n f → (DGModCat zA).d f = (DGModCat zA).zero →
      (∃ (h : (DGModCat mA).Hom (Gf.obj x) (Gf.obj y)), (DGModCat mA).isDeg (n - 1) h ∧
        Gf.map f = (DGModCat mA).d h) →
      ∃ (k : (DGModCat zA).Hom x y), (DGModCat zA).isDeg (n - 1) k ∧ f = (DGModCat zA).d k) := by
  refine ⟨?_, ?_⟩
  · rintro (M : DGMod zA) (N : DGMod zA) n (g : DGModHom mA (dbl M) (dbl N)) hg hdg
    refine ⟨un g, (DGModCat mA).zero, fun m hm x => congrArg Prod.fst (hg m hm (x, 0)), ?_,
      (DGModCat mA).isDeg_zero _, ?_⟩
    · apply gmap_inj
      change gmap (DGModHom.dMod (un g)) = gmap DGModHom.zeroMod
      rw [gmap_d, gun, gmap_zero]
      exact hdg
    · change DGModHom.addMod (gmap (un g)) (DGModHom.negMod g) = _
      rw [gun]
      exact ((DGModCat mA).add_neg g).trans (catd_zero _).symm
  · rintro (M : DGMod zA) (N : DGMod zA) n (f : DGModHom zA M N) - -
      ⟨(h : DGModHom mA (dbl M) (dbl N)), hh, hfh⟩
    refine ⟨un h, fun m hm x => congrArg Prod.fst (hh m hm (x, 0)), ?_⟩
    apply gmap_inj
    change gmap f = gmap (DGModHom.dMod (un h))
    rw [gmap_d, gun]
    exact hfh


section PM
variable (P : DGMod mA)

theorem ps_mul (a b : Mat) (p : P.carrier) : P.smul (a * b) p = P.smul a (P.smul b p) :=
  P.smul_assoc a b p
theorem ps_add (a b : Mat) (p : P.carrier) : P.smul (a + b) p = P.smul a p + P.smul b p :=
  P.add_smul a b p
theorem ps_one (p : P.carrier) : P.smul 1 p = p := P.one_smul p
theorem ps_zero (p : P.carrier) : P.smul 0 p = 0 := mzero_smul P p
theorem pd_smul (a : Mat) (p : P.carrier) : P.d (P.smul a p) = P.smul a (P.d p) := by
  rw [P.d_smul]
  show P.smul 0 p + P.smul a (P.d p) = _
  rw [ps_zero, zero_add]
theorem peps_smul (a : Mat) (p : P.carrier) : P.eps (P.smul a p) = P.smul a (P.eps p) :=
  P.eps_smul a p

theorem sm_fix {u : P.carrier} (hu : P.smul E11 u = u) {X Y : Mat} (h : X * E11 = Y * E11) :
    P.smul X u = P.smul Y u := by
  rw [← hu, ← ps_mul, ← ps_mul, h]

end PM

theorem E11_scal (k : ℤ) : E11 * scal k = scal k * E11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E11, scal, Matrix.mul_apply, Fin.sum_univ_two]
theorem scal_mul (k l : ℤ) : scal (k * l) = scal k * scal l := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scal, Matrix.mul_apply, Fin.sum_univ_two]
theorem scal_add (k l : ℤ) : scal (k + l) = scal k + scal l := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scal]
theorem scal_one : scal 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scal]
theorem scal_zero : scal 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scal]

def eP (P : DGMod mA) : DGMod zA where
  carrier := {p : P.carrier // P.smul E11 p = p}
  zero := ⟨0, msmul_zero P E11⟩
  add x y := ⟨x.1 + y.1, by rw [msmul_addr, x.2, y.2]⟩
  neg x := ⟨-x.1, by rw [msmul_neg, x.2]⟩
  d x := ⟨P.d x.1, by rw [← pd_smul, x.2]⟩
  eps x := ⟨P.eps x.1, by rw [← peps_smul, x.2]⟩
  isDeg n x := P.isDeg n x.1
  smul k x := ⟨P.smul (scal k) x.1, by rw [← ps_mul, E11_scal k, ps_mul, x.2]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_neg a := Subtype.ext (add_neg_cancel a.1)
  smul_assoc k l x := Subtype.ext (by
    show P.smul (scal (k * l)) x.1 = P.smul (scal k) (P.smul (scal l) x.1)
    rw [← ps_mul, scal_mul])
  one_smul x := Subtype.ext (by
    show P.smul (scal 1) x.1 = x.1
    rw [scal_one, ps_one])
  smul_add k x y := Subtype.ext (msmul_addr P _ _ _)
  add_smul k l x := Subtype.ext (by
    show P.smul (scal (k + l)) x.1 = P.smul (scal k) x.1 + P.smul (scal l) x.1
    rw [scal_add, ps_add])
  d_add x y := Subtype.ext (md_add P _ _)
  d_d x := Subtype.ext (P.d_d _)
  d_smul k x := Subtype.ext (by
    show P.d (P.smul (scal k) x.1) = P.smul (scal 0) x.1 + P.smul (scal k) (P.d x.1)
    rw [scal_zero, ps_zero, zero_add, pd_smul])
  eps_add x y := Subtype.ext (meps_add P _ _)
  eps_smul k x := Subtype.ext (peps_smul P _ _)
  eps_eps x := Subtype.ext (P.eps_eps _)
  eps_d x := Subtype.ext (P.eps_d _)
  isDeg_zero n := P.isDeg_zero n
  isDeg_add n x y hx hy := P.isDeg_add n _ _ hx hy
  isDeg_neg n x hx := P.isDeg_neg n _ hx
  isDeg_smul p q k x hk hx := by
    rcases hk with h | h
    · subst h
      exact P.isDeg_smul 0 q (scal k) x.1 (Or.inl rfl) hx
    · have h' : k = 0 := h
      subst h'
      show P.isDeg (p + q) (P.smul (scal 0) x.1)
      rw [scal_zero, ps_zero]
      exact P.isDeg_zero _
  isDeg_d n x hx := P.isDeg_d n _ hx
  isDeg_eps n x hx := by
    have h1 := P.isDeg_eps n x.1 hx
    split
    · rename_i hn
      rw [if_pos hn] at h1
      exact Subtype.ext h1
    · rename_i hn
      rw [if_neg hn] at h1
      exact Subtype.ext h1
  isDeg_disjoint p q x hpq hp hq := Subtype.ext (P.isDeg_disjoint p q _ hpq hp hq)

section Iso
variable (P : DGMod mA)

def fM : DGModHom mA (dbl (eP P)) P where
  comp n m := if n = 0 then m.1.1 + P.smul E21 m.2.1 else 0
  map_add n x y := by
    split
    · show x.1.1 + y.1.1 + P.smul E21 (x.2.1 + y.2.1) =
        (x.1.1 + P.smul E21 x.2.1) + (y.1.1 + P.smul E21 y.2.1)
      rw [msmul_addr]; abel
    · exact (zero_add (0 : P.carrier)).symm
  map_deg n k m hm := by
    split
    · rename_i h
      subst h
      have h2 := P.isDeg_smul 0 k E21 _ (Or.inl rfl) hm.2
      rw [zero_add] at h2
      rw [add_zero]
      exact P.isDeg_add k _ _ hm.1 h2
    · exact P.isDeg_zero _
  map_smul n a m := by
    change Mat at a
    have e : (if n % 2 = 0 then a else mA.eps a) = a := by split <;> rfl
    rw [e]
    split
    · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := m
      show P.smul (scal (a 0 0)) u + P.smul (scal (a 0 1)) v +
          P.smul E21 (P.smul (scal (a 1 0)) u + P.smul (scal (a 1 1)) v) =
          P.smul a (u + P.smul E21 v)
      have key : P.smul a (u + P.smul E21 v) =
          P.smul (scal (a 0 0) + E21 * scal (a 1 0)) u +
            P.smul (scal (a 0 1) + E21 * scal (a 1 1)) v := by
        rw [msmul_addr, ← ps_mul,
          sm_fix P hu (X := a) (Y := scal (a 0 0) + E21 * scal (a 1 0)) (by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [E11, E21, scal, Matrix.mul_apply, Fin.sum_univ_two]),
          sm_fix P hv (X := a * E21) (Y := scal (a 0 1) + E21 * scal (a 1 1)) (by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [E11, E21, scal, Matrix.mul_apply, Fin.sum_univ_two])]
      rw [key]
      simp only [ps_add, ps_mul, msmul_addr]
      abel
    · exact (msmul_zero P a).symm
  finite_support := ⟨0, 0, fun n hn x => if_neg (by omega)⟩

theorem hE11 (p : P.carrier) : P.smul E11 (P.smul E11 p) = P.smul E11 p := by
  rw [← ps_mul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [E11, Matrix.mul_apply, Fin.sum_univ_two]
theorem hE12 (p : P.carrier) : P.smul E11 (P.smul E12 p) = P.smul E12 p := by
  rw [← ps_mul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E12, Matrix.mul_apply, Fin.sum_univ_two]

def gM : DGModHom mA P (dbl (eP P)) where
  comp n p := if n = 0 then (⟨P.smul E11 p, hE11 P p⟩, ⟨P.smul E12 p, hE12 P p⟩) else 0
  map_add n x y := by
    split
    · exact Prod.ext (Subtype.ext (msmul_addr P _ _ _)) (Subtype.ext (msmul_addr P _ _ _))
    · exact (zero_add _).symm
  map_deg n k p hp := by
    split
    · rename_i h
      subst h
      have h1 := P.isDeg_smul 0 k E11 p (Or.inl rfl) hp
      have h2 := P.isDeg_smul 0 k E12 p (Or.inl rfl) hp
      rw [zero_add] at h1 h2
      rw [add_zero]
      exact ⟨h1, h2⟩
    · exact ⟨P.isDeg_zero _, P.isDeg_zero _⟩
  map_smul n a p := by
    change Mat at a
    have e : (if n % 2 = 0 then a else mA.eps a) = a := by split <;> rfl
    rw [e]
    split
    · apply Prod.ext <;> apply Subtype.ext
      · show P.smul E11 (P.smul a p) =
          P.smul (scal (a 0 0)) (P.smul E11 p) + P.smul (scal (a 0 1)) (P.smul E12 p)
        rw [← ps_mul, ← ps_mul, ← ps_mul, ← ps_add]
        congr 1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E11, E12, scal, Matrix.mul_apply, Fin.sum_univ_two]
      · show P.smul E12 (P.smul a p) =
          P.smul (scal (a 1 0)) (P.smul E11 p) + P.smul (scal (a 1 1)) (P.smul E12 p)
        rw [← ps_mul, ← ps_mul, ← ps_mul, ← ps_add]
        congr 1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E11, E12, scal, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (msmul_zero (dbl (eP P)) a).symm
  finite_support := ⟨0, 0, fun n hn x => if_neg (by omega)⟩


theorem modSum_one {A : DGAlgebra} (M : DGMod A) (lo : Int) (F : Int → M.carrier) :
    modSum M lo 1 F = F lo := by
  show M.add M.zero (F (lo + ((0 : Nat) : Int))) = F lo
  rw [M.zero_add]
  simp

theorem comp_gf : DGModHom.compMod (gM P) (fM P) = DGModHom.idMod (dbl (eP P)) := by
  apply hext
  intro n x
  rw [q_compMod_eq_sum (gM P) (fM P) n x 0 0 (fun p hp y => if_neg (by omega)),
    show ((0 : Int) - 0 + 1).toNat = 1 from rfl, modSum_one, sub_zero]
  by_cases hn : n = 0
  · subst hn
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := x
    simp only [gM, fM, DGModHom.idMod, if_true]
    apply Prod.ext <;> apply Subtype.ext
    · show P.smul E11 (u + P.smul E21 v) = u
      rw [msmul_addr, ← ps_mul, show E11 * E21 = 0 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E11, E21, Matrix.mul_apply, Fin.sum_univ_two], ps_zero, add_zero, hu]
    · show P.smul E12 (u + P.smul E21 v) = v
      rw [msmul_addr, ← ps_mul, show E12 * E21 = E11 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E11, E12, E21, Matrix.mul_apply, Fin.sum_univ_two], hv,
        sm_fix P hu (X := E12) (Y := 0) (by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [E11, E12, Matrix.mul_apply, Fin.sum_univ_two]), ps_zero, zero_add]
  · simp only [gM, DGModHom.idMod, if_neg hn]

theorem comp_fg : DGModHom.compMod (fM P) (gM P) = DGModHom.idMod P := by
  apply hext
  intro n x
  rw [q_compMod_eq_sum (fM P) (gM P) n x 0 0 (fun p hp y => if_neg (by omega)),
    show ((0 : Int) - 0 + 1).toNat = 1 from rfl, modSum_one, sub_zero]
  by_cases hn : n = 0
  · subst hn
    simp only [gM, fM, DGModHom.idMod, if_true]
    show P.smul E11 x + P.smul E21 (P.smul E12 x) = x
    rw [← ps_mul, ← ps_add, show E11 + E21 * E12 = 1 by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E11, E12, E21, Matrix.mul_apply, Fin.sum_univ_two], ps_one]
  · simp only [fM, DGModHom.idMod, if_neg hn]
    rfl

theorem d_fM : DGModHom.dMod (fM P) = DGModHom.zeroMod := by
  apply hext
  intro n x
  simp only [DGModHom.dMod, DGModHom.zeroMod]
  by_cases hn : n - 1 = 0
  · have h2 : (n - 1) % 2 = 0 := by omega
    rw [if_pos h2]
    simp only [fM, if_pos hn]
    show P.d (x.1.1 + P.smul E21 x.2.1) + -(P.d x.1.1 + P.smul E21 (P.d x.2.1)) = 0
    rw [md_add, pd_smul, add_neg_cancel]
  · simp only [fM, if_neg hn]
    split
    · show P.d 0 + -0 = 0
      rw [md_zero, neg_zero, add_zero]
    · show P.d 0 + - -0 = 0
      rw [md_zero, neg_zero, neg_zero, add_zero]

theorem d_gM : DGModHom.dMod (gM P) = DGModHom.zeroMod := by
  apply hext
  intro n x
  simp only [DGModHom.dMod, DGModHom.zeroMod]
  by_cases hn : n - 1 = 0
  · have h2 : (n - 1) % 2 = 0 := by omega
    rw [if_pos h2]
    simp only [gM, if_pos hn]
    apply Prod.ext <;> apply Subtype.ext
    · show P.d (P.smul E11 x) + -P.smul E11 (P.d x) = 0
      rw [pd_smul, add_neg_cancel]
    · show P.d (P.smul E12 x) + -P.smul E12 (P.d x) = 0
      rw [pd_smul, add_neg_cancel]
  · simp only [gM, if_neg hn]
    split
    · show (dbl (eP P)).d 0 + -0 = 0
      rw [md_zero, neg_zero, add_zero]
    · show (dbl (eP P)).d 0 + - -0 = 0
      rw [md_zero, neg_zero, neg_zero, add_zero]

theorem ess : IsoInHo (DGModCat mA) (Gf.obj (eP P)) P := by
  refine ⟨fM P, gM P, (DGModCat mA).zero, (DGModCat mA).zero, fun n hn x => if_neg hn,
    d_fM P, fun n hn x => if_neg hn, d_gM P, (DGModCat mA).isDeg_zero _, ?_,
    (DGModCat mA).isDeg_zero _, ?_⟩
  · change DGModHom.addMod (DGModHom.compMod (gM P) (fM P))
      (DGModHom.negMod (DGModHom.idMod _)) = _
    rw [comp_gf]
    exact ((DGModCat mA).add_neg _).trans (catd_zero _).symm
  · change DGModHom.addMod (DGModHom.compMod (fM P) (gM P))
      (DGModHom.negMod (DGModHom.idMod _)) = _
    rw [comp_fg]
    exact ((DGModCat mA).add_neg _).trans (catd_zero _).symm

end Iso

theorem qe_G : IsQuasiEquiv Gf :=
  ⟨qe_G12.1, qe_G12.2, fun P => ⟨eP P, ess P⟩⟩

theorem cond4 : Cond4 zA mA :=
  ⟨DGModCat zA, Fid _, Gf, qe_id _, qe_G⟩


section Alg
variable (C : DGAlgebra)

theorem a_self_zero (t : C.carrier) (h : C.add t t = t) : t = C.zero := by
  have h2 : C.add (C.add t t) (C.neg t) = C.zero := by rw [h]; exact C.add_neg _
  rw [C.add_assoc, C.add_neg, C.add_comm, C.zero_add] at h2
  exact h2

theorem a_mul_zero (a : C.carrier) : C.mul a C.zero = C.zero := by
  apply a_self_zero
  rw [← C.left_distrib, C.zero_add]

theorem a_zero_mul (a : C.carrier) : C.mul C.zero a = C.zero := by
  apply a_self_zero
  rw [← C.right_distrib, C.zero_add]

theorem a_neg_zero : C.neg C.zero = C.zero := by
  have := C.add_neg C.zero
  rw [C.zero_add] at this
  exact this

theorem a_neg_unique (u v : C.carrier) (h : C.add u v = C.zero) : v = C.neg u := by
  have : C.add (C.add (C.neg u) u) v = C.neg u := by
    rw [C.add_assoc, h, C.add_comm, C.zero_add]
  rw [C.add_comm (C.neg u) u, C.add_neg, C.zero_add] at this
  exact this

theorem a_d_zero : C.d C.zero = C.zero := by
  apply a_self_zero
  rw [← C.d_add, C.zero_add]

theorem a_d_neg (a : C.carrier) : C.d (C.neg a) = C.neg (C.d a) := by
  apply a_neg_unique
  rw [← C.d_add, C.add_neg, a_d_zero]

end Alg

theorem a_hom_zero {A B : DGAlgebra} (φ : DGAHom A B) : φ.toFun A.zero = B.zero := by
  apply a_self_zero
  rw [← φ.map_add, A.zero_add]

theorem a_hom_neg {A B : DGAlgebra} (φ : DGAHom A B) (a : A.carrier) :
    φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  apply a_neg_unique
  rw [← φ.map_add, A.add_neg, a_hom_zero]

theorem not_c2 : ¬ Cond2 zA mA := by
  rintro ⟨C, u, v, hu, hv⟩
  obtain ⟨x1, b1, hx1, hdx1, -, he1⟩ := hv.1 0 E11 (Or.inl rfl) rfl
  obtain ⟨x2, b2, hx2, hdx2, -, he2⟩ := hv.1 0 E12 (Or.inl rfl) rfl
  have v1 : v.toFun x1 = E11 := sub_eq_zero.mp he1
  have v2 : v.toFun x2 = E12 := sub_eq_zero.mp he2
  have hdm : ∀ a b : C.carrier, C.d a = C.zero → C.d b = C.zero → C.d (C.mul a b) = C.zero := by
    intro a b ha hb
    rw [C.d_mul, ha, hb, a_zero_mul, a_mul_zero, C.zero_add]
  have hc0 : C.isDeg 0 (C.add (C.mul x1 x2) (C.neg (C.mul x2 x1))) :=
    C.isDeg_add 0 _ _ (C.isDeg_mul 0 0 _ _ hx1 hx2)
      (C.isDeg_neg 0 _ (C.isDeg_mul 0 0 _ _ hx2 hx1))
  have hdc : C.d (C.add (C.mul x1 x2) (C.neg (C.mul x2 x1))) = C.zero := by
    rw [C.d_add, a_d_neg, hdm _ _ hdx1 hdx2, hdm _ _ hdx2 hdx1, a_neg_zero, C.zero_add]
  have huc : u.toFun (C.add (C.mul x1 x2) (C.neg (C.mul x2 x1))) = zA.d zA.zero := by
    rw [u.map_add, a_hom_neg, u.map_mul, u.map_mul]
    show u.toFun x1 * u.toFun x2 + -(u.toFun x2 * u.toFun x1) = 0
    ring
  obtain ⟨a, -, ha⟩ := hu.2 0 _ hc0 hdc ⟨zA.zero, Or.inr rfl, huc⟩
  have hvc := congrArg v.toFun ha
  rw [v.map_d, v.map_add, a_hom_neg, v.map_mul, v.map_mul, v1, v2] at hvc
  have h01 := congrFun (congrFun hvc 0) 1
  change (E11 * E12 + -(E12 * E11)) 0 1 = (0 : Mat) 0 1 at h01
  simp [E11, E12, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem part5 : ∃ A B, Cond4 A B ∧ ¬ Cond2 A B := ⟨zA, mA, cond4, not_c2⟩

end OMA.X114w3P5

theorem OMA.solution : type_of% @OMA.S_mo_269869.main :=
  ⟨OMA.X269869.part1, OMA.X113w8G.part2, OMA.X269869.part3, OMA.X114w3P4.part4,
    OMA.X114w3P5.part5⟩
