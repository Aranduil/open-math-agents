import OMAStatements.S_mo_296505
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_296505

section
variable {catA catB : Cat} (adj : Adjunction catA catB)

def x4φ {X : catA.Obj} {Y : catB.Obj} (g : catB.Hom (adj.L.obj X) Y) :
    catA.Hom X (adj.R.obj Y) := catA.comp (adj.R.map g) (adj.unit X)

def x4ψ {X : catA.Obj} {Y : catB.Obj} (f : catA.Hom X (adj.R.obj Y)) :
    catB.Hom (adj.L.obj X) Y := catB.comp (adj.counit Y) (adj.L.map f)

theorem x4φψ {X : catA.Obj} {Y : catB.Obj} (f : catA.Hom X (adj.R.obj Y)) :
    x4φ adj (x4ψ adj f) = f := by
  unfold x4φ x4ψ
  rw [adj.R.map_comp, catA.comp_assoc, adj.unit_nat, ← catA.comp_assoc, adj.right_tri,
    catA.id_comp]

theorem x4ψφ {X : catA.Obj} {Y : catB.Obj} (g : catB.Hom (adj.L.obj X) Y) :
    x4ψ adj (x4φ adj g) = g := by
  unfold x4φ x4ψ
  rw [adj.L.map_comp, ← catB.comp_assoc, ← adj.counit_nat, catB.comp_assoc, adj.left_tri,
    catB.comp_id]

theorem x4φ_inj {X : catA.Obj} {Y : catB.Obj} {g g' : catB.Hom (adj.L.obj X) Y}
    (h : x4φ adj g = x4φ adj g') : g = g' := by
  rw [← x4ψφ adj g, h, x4ψφ]

theorem x4ψ_inj {X : catA.Obj} {Y : catB.Obj} {f f' : catA.Hom X (adj.R.obj Y)}
    (h : x4ψ adj f = x4ψ adj f') : f = f' := by
  rw [← x4φψ adj f, h, x4φψ]

theorem x4φ_natL {X X' : catA.Obj} {Y : catB.Obj} (g : catB.Hom (adj.L.obj X') Y)
    (h : catA.Hom X X') : x4φ adj (catB.comp g (adj.L.map h)) = catA.comp (x4φ adj g) h := by
  unfold x4φ
  rw [adj.R.map_comp, catA.comp_assoc, adj.unit_nat, catA.comp_assoc]

theorem x4φ_natR {X : catA.Obj} {Y Y' : catB.Obj} (k : catB.Hom Y Y')
    (g : catB.Hom (adj.L.obj X) Y) :
    x4φ adj (catB.comp k g) = catA.comp (adj.R.map k) (x4φ adj g) := by
  unfold x4φ
  rw [adj.R.map_comp, catA.comp_assoc]

theorem x4ψ_natL {X X' : catA.Obj} {Y : catB.Obj} (f : catA.Hom X' (adj.R.obj Y))
    (h : catA.Hom X X') : x4ψ adj (catA.comp f h) = catB.comp (x4ψ adj f) (adj.L.map h) := by
  unfold x4ψ
  rw [adj.L.map_comp, catB.comp_assoc]

theorem x4ψ_natR {X : catA.Obj} {Y Y' : catB.Obj} (k : catB.Hom Y Y')
    (f : catA.Hom X (adj.R.obj Y)) :
    x4ψ adj (catA.comp (adj.R.map k) f) = catB.comp k (x4ψ adj f) := by
  unfold x4ψ
  rw [adj.L.map_comp, ← catB.comp_assoc, ← adj.counit_nat, catB.comp_assoc]

theorem x4φ_id (X : catA.Obj) : x4φ adj (catB.id (adj.L.obj X)) = adj.unit X := by
  unfold x4φ; rw [adj.R.map_id, catA.id_comp]

theorem x4ψ_id (Y : catB.Obj) : x4ψ adj (catA.id (adj.R.obj Y)) = adj.counit Y := by
  unfold x4ψ; rw [adj.L.map_id, catB.comp_id]

end

section
variable {catA catB : Cat} {A : SymMonCat catA} {B : SymMonCat catB} (adj : Adjunction catA catB)

theorem x4φ_def {X : catA.Obj} {Y : catB.Obj} (g : catB.Hom (adj.L.obj X) Y) :
    catA.comp (adj.R.map g) (adj.unit X) = x4φ adj g := rfl

theorem x4φ_L {X X' : catA.Obj} (h : catA.Hom X X') :
    x4φ adj (adj.L.map h) = catA.comp (adj.unit X') h := adj.unit_nat h

def x4δ (M : LaxSymMon A B adj.R) (X Y : catA.Obj) :
    catB.Hom (adj.L.obj (A.tObj X Y)) (B.tObj (adj.L.obj X) (adj.L.obj Y)) :=
  x4ψ adj (catA.comp (M.mu _ _) (A.tHom (adj.unit X) (adj.unit Y)))

theorem x4φδ (M : LaxSymMon A B adj.R) (X Y : catA.Obj) :
    x4φ adj (x4δ adj M X Y) = catA.comp (M.mu _ _) (A.tHom (adj.unit X) (adj.unit Y)) :=
  x4φψ adj _

theorem x4_dnat (M : LaxSymMon A B adj.R) {X X' Y Y' : catA.Obj} (f : catA.Hom X X')
    (g : catA.Hom Y Y') :
    catB.comp (B.tHom (adj.L.map f) (adj.L.map g)) (x4δ adj M X Y) =
      catB.comp (x4δ adj M X' Y') (adj.L.map (A.tHom f g)) := by
  apply x4φ_inj adj
  rw [x4φ_natR, x4φ_natL, x4φδ, x4φδ, ← catA.comp_assoc, M.mu_nat, catA.comp_assoc,
    ← A.tHom_comp, x4φ_def, x4φ_def, x4φ_L, x4φ_L, A.tHom_comp, catA.comp_assoc]

end

section
variable {catA catB : Cat} {A : SymMonCat catA} {B : SymMonCat catB} (adj : Adjunction catA catB)

theorem x4_tl {cat : Cat} (S : SymMonCat cat) {X X' X'' Y Y' : cat.Obj} (f : cat.Hom X' X'')
    (g : cat.Hom X X') (h : cat.Hom Y Y') :
    S.tHom (cat.comp f g) h = cat.comp (S.tHom f (cat.id Y')) (S.tHom g h) := by
  rw [← S.tHom_comp, cat.id_comp]

theorem x4_tr {cat : Cat} (S : SymMonCat cat) {X X' X'' Y Y' : cat.Obj} (f : cat.Hom X' X'')
    (g : cat.Hom X X') (h : cat.Hom Y Y') :
    S.tHom h (cat.comp f g) = cat.comp (S.tHom (cat.id Y') f) (S.tHom h g) := by
  rw [← S.tHom_comp, cat.id_comp]

theorem x4_ts1 {cat : Cat} (S : SymMonCat cat) {X X' Y Y' : cat.Obj} (f : cat.Hom X X')
    (g : cat.Hom Y Y') :
    S.tHom f g = cat.comp (S.tHom f (cat.id Y')) (S.tHom (cat.id X) g) := by
  rw [← S.tHom_comp, cat.comp_id, cat.id_comp]

theorem x4_ts2 {cat : Cat} (S : SymMonCat cat) {X X' Y Y' : cat.Obj} (f : cat.Hom X X')
    (g : cat.Hom Y Y') :
    S.tHom f g = cat.comp (S.tHom (cat.id X') g) (S.tHom f (cat.id Y)) := by
  rw [← S.tHom_comp, cat.comp_id, cat.id_comp]

theorem x4_dassoc (M : LaxSymMon A B adj.R) (X Y Z : catA.Obj) :
    catB.comp (B.assoc (adj.L.obj X) (adj.L.obj Y) (adj.L.obj Z))
      (catB.comp (B.tHom (x4δ adj M X Y) (catB.id (adj.L.obj Z))) (x4δ adj M (A.tObj X Y) Z)) =
    catB.comp (B.tHom (catB.id (adj.L.obj X)) (x4δ adj M Y Z))
      (catB.comp (x4δ adj M X (A.tObj Y Z)) (adj.L.map (A.assoc X Y Z))) := by
  apply x4φ_inj adj
  conv_lhs =>
    rw [x4φ_natR adj (B.assoc _ _ _), x4φ_natR adj (B.tHom (x4δ adj M X Y) _), x4φδ,
      ← catA.comp_assoc (adj.R.map _) (M.mu _ _), M.mu_nat, catA.comp_assoc (M.mu _ _),
      ← A.tHom_comp, x4φ_def, adj.R.map_id, catA.id_comp, x4φδ, x4_tl,
      ← catA.comp_assoc (M.mu _ _), ← catA.comp_assoc (adj.R.map _), M.mu_assoc]
  conv_rhs =>
    rw [x4φ_natR adj (B.tHom _ (x4δ adj M Y Z)), x4φ_natL, x4φδ, catA.comp_assoc (M.mu _ _),
      ← catA.comp_assoc (adj.R.map _) (M.mu _ _), M.mu_nat, catA.comp_assoc (M.mu _ _),
      ← catA.comp_assoc (A.tHom _ _) (A.tHom _ _), ← A.tHom_comp, x4φ_def, x4φ_id, x4φ_def, x4φδ, x4_tr]
  simp only [catA.comp_assoc, A.assoc_nat]

theorem x4_dlunit (M : LaxSymMon A B adj.R) (X : catA.Obj) :
    catB.comp (B.lunit (adj.L.obj X))
      (catB.comp (B.tHom (x4ψ adj M.eta0) (catB.id (adj.L.obj X))) (x4δ adj M A.unit X)) =
    adj.L.map (A.lunit X) := by
  apply x4φ_inj adj
  rw [x4φ_natR, x4φ_natR, x4φδ, x4φ_L, ← catA.comp_assoc (adj.R.map _) (M.mu _ _), M.mu_nat,
    catA.comp_assoc (M.mu _ _), ← A.tHom_comp, x4φ_def, x4φ_def, x4φψ,
    x4φ_id, x4_ts1 A M.eta0, ← catA.comp_assoc (M.mu _ _), ← catA.comp_assoc (adj.R.map _),
    M.mu_lunit, A.lunit_nat]

theorem x4_drunit (M : LaxSymMon A B adj.R) (X : catA.Obj) :
    catB.comp (B.runit (adj.L.obj X))
      (catB.comp (B.tHom (catB.id (adj.L.obj X)) (x4ψ adj M.eta0)) (x4δ adj M X A.unit)) =
    adj.L.map (A.runit X) := by
  apply x4φ_inj adj
  rw [x4φ_natR, x4φ_natR, x4φδ, x4φ_L, ← catA.comp_assoc (adj.R.map _) (M.mu _ _), M.mu_nat,
    catA.comp_assoc (M.mu _ _), ← A.tHom_comp, x4φ_def, x4φ_def, x4φψ,
    x4φ_id, x4_ts2 A _ M.eta0, ← catA.comp_assoc (M.mu _ _), ← catA.comp_assoc (adj.R.map _),
    M.mu_runit, A.runit_nat]

theorem x4_dbraid (M : LaxSymMon A B adj.R) (X Y : catA.Obj) :
    catB.comp (B.braid (adj.L.obj X) (adj.L.obj Y)) (x4δ adj M X Y) =
      catB.comp (x4δ adj M Y X) (adj.L.map (A.braid X Y)) := by
  apply x4φ_inj adj
  rw [x4φ_natR, x4φ_natL, x4φδ, x4φδ, ← catA.comp_assoc, M.mu_braid, catA.comp_assoc,
    A.braid_nat, catA.comp_assoc]

def x4toOp (M : LaxSymMon A B adj.R) : OpmonSymMon A B adj.L where
  delta := x4δ adj M
  eps0 := x4ψ adj M.eta0
  delta_nat := x4_dnat adj M
  delta_assoc := x4_dassoc adj M
  delta_lunit := x4_dlunit adj M
  delta_runit := x4_drunit adj M
  delta_braid := x4_dbraid adj M

end

section
variable {catA catB : Cat} {A : SymMonCat catA} {B : SymMonCat catB} (adj : Adjunction catA catB)

theorem x4ψ_def {X : catA.Obj} {Y : catB.Obj} (f : catA.Hom X (adj.R.obj Y)) :
    catB.comp (adj.counit Y) (adj.L.map f) = x4ψ adj f := rfl

def x4μ (D : OpmonSymMon A B adj.L) (X Y : catB.Obj) :
    catA.Hom (A.tObj (adj.R.obj X) (adj.R.obj Y)) (adj.R.obj (B.tObj X Y)) :=
  x4φ adj (catB.comp (B.tHom (adj.counit X) (adj.counit Y)) (D.delta _ _))

theorem x4ψμ (D : OpmonSymMon A B adj.L) (X Y : catB.Obj) :
    x4ψ adj (x4μ adj D X Y) = catB.comp (B.tHom (adj.counit X) (adj.counit Y)) (D.delta _ _) :=
  x4ψφ adj _

theorem x4_mnat (D : OpmonSymMon A B adj.L) {X X' Y Y' : catB.Obj} (f : catB.Hom X X')
    (g : catB.Hom Y Y') :
    catA.comp (adj.R.map (B.tHom f g)) (x4μ adj D X Y) =
      catA.comp (x4μ adj D X' Y') (A.tHom (adj.R.map f) (adj.R.map g)) := by
  apply x4ψ_inj adj
  rw [x4ψ_natR, x4ψ_natL, x4ψμ, x4ψμ, ← catB.comp_assoc, ← B.tHom_comp, adj.counit_nat,
    adj.counit_nat, B.tHom_comp, catB.comp_assoc, D.delta_nat, catB.comp_assoc]

theorem x4_massoc (D : OpmonSymMon A B adj.L) (X Y Z : catB.Obj) :
    catA.comp (adj.R.map (B.assoc X Y Z))
      (catA.comp (x4μ adj D (B.tObj X Y) Z) (A.tHom (x4μ adj D X Y) (catA.id (adj.R.obj Z)))) =
    catA.comp (x4μ adj D X (B.tObj Y Z))
      (catA.comp (A.tHom (catA.id (adj.R.obj X)) (x4μ adj D Y Z))
        (A.assoc (adj.R.obj X) (adj.R.obj Y) (adj.R.obj Z))) := by
  apply x4ψ_inj adj
  conv_lhs =>
    rw [x4ψ_natR, x4ψ_natL, x4ψμ, catB.comp_assoc (B.tHom _ _), ← D.delta_nat,
      ← catB.comp_assoc (B.tHom _ _) (B.tHom _ _), ← B.tHom_comp, x4ψ_def, x4ψ_def, x4ψ_id,
      x4ψμ, x4_tl, x4_ts2 B (D.delta _ _)]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (B.tHom _ _) (B.tHom _ _), ← B.tHom_comp, catB.comp_id, catB.id_comp,
      ← catB.comp_assoc (B.assoc _ _ _), B.assoc_nat]
    simp only [catB.comp_assoc]
    rw [D.delta_assoc]
  conv_rhs =>
    rw [x4ψ_natL, adj.L.map_comp, x4ψμ]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (D.delta _ _), ← D.delta_nat]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (B.tHom _ _) (B.tHom _ _), ← B.tHom_comp, x4ψ_def, x4ψ_def, x4ψ_id,
      x4ψμ, x4_tr, x4_ts1 B _ (D.delta _ _)]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (B.tHom _ _) (B.tHom _ _), ← B.tHom_comp, catB.comp_id, catB.id_comp]

theorem x4_mlunit (D : OpmonSymMon A B adj.L) (X : catB.Obj) :
    catA.comp (adj.R.map (B.lunit X))
      (catA.comp (x4μ adj D B.unit X) (A.tHom (x4φ adj D.eps0) (catA.id (adj.R.obj X)))) =
    A.lunit (adj.R.obj X) := by
  apply x4ψ_inj adj
  rw [x4ψ_natR, x4ψ_natL, x4ψμ]
  simp only [catB.comp_assoc]
  rw [← D.delta_nat]
  rw [← catB.comp_assoc (B.tHom _ _) (B.tHom _ _), ← B.tHom_comp, x4ψ_def, x4ψ_def, x4ψφ,
    x4ψ_id, x4_ts2 B D.eps0]
  simp only [catB.comp_assoc]
  rw [← catB.comp_assoc (B.lunit _), B.lunit_nat]
  simp only [catB.comp_assoc]
  rw [D.delta_lunit]
  rfl

theorem x4_mrunit (D : OpmonSymMon A B adj.L) (X : catB.Obj) :
    catA.comp (adj.R.map (B.runit X))
      (catA.comp (x4μ adj D X B.unit) (A.tHom (catA.id (adj.R.obj X)) (x4φ adj D.eps0))) =
    A.runit (adj.R.obj X) := by
  apply x4ψ_inj adj
  rw [x4ψ_natR, x4ψ_natL, x4ψμ]
  simp only [catB.comp_assoc]
  rw [← D.delta_nat]
  rw [← catB.comp_assoc (B.tHom _ _) (B.tHom _ _), ← B.tHom_comp, x4ψ_def, x4ψ_def, x4ψφ,
    x4ψ_id, x4_ts1 B _ D.eps0]
  simp only [catB.comp_assoc]
  rw [← catB.comp_assoc (B.runit _), B.runit_nat]
  simp only [catB.comp_assoc]
  rw [D.delta_runit]
  rfl

theorem x4_mbraid (D : OpmonSymMon A B adj.L) (X Y : catB.Obj) :
    catA.comp (adj.R.map (B.braid X Y)) (x4μ adj D X Y) =
      catA.comp (x4μ adj D Y X) (A.braid (adj.R.obj X) (adj.R.obj Y)) := by
  apply x4ψ_inj adj
  rw [x4ψ_natR, x4ψ_natL, x4ψμ, x4ψμ, ← catB.comp_assoc, B.braid_nat, catB.comp_assoc,
    D.delta_braid, catB.comp_assoc]

def x4toLax (D : OpmonSymMon A B adj.L) : LaxSymMon A B adj.R where
  mu := x4μ adj D
  eta0 := x4φ adj D.eps0
  mu_nat := x4_mnat adj D
  mu_assoc := x4_massoc adj D
  mu_lunit := x4_mlunit adj D
  mu_runit := x4_mrunit adj D
  mu_braid := x4_mbraid adj D

end

section
variable {catA catB : Cat} {A : SymMonCat catA} {B : SymMonCat catB} (adj : Adjunction catA catB)

theorem x4_lax_ext {M M' : LaxSymMon A B adj.R} (h1 : M.mu = M'.mu) (h2 : M.eta0 = M'.eta0) :
    M = M' := by
  cases M; cases M'; cases h1; cases h2; rfl

theorem x4_op_ext {D D' : OpmonSymMon A B adj.L} (h1 : D.delta = D'.delta)
    (h2 : D.eps0 = D'.eps0) : D = D' := by
  cases D; cases D'; cases h1; cases h2; rfl

theorem x4_rt1 (M : LaxSymMon A B adj.R) : x4toLax adj (x4toOp adj M) = M := by
  apply x4_lax_ext
  · funext X Y
    show x4φ adj (catB.comp (B.tHom (adj.counit X) (adj.counit Y)) (x4δ adj M _ _)) = M.mu X Y
    rw [x4φ_natR, x4φδ, ← catA.comp_assoc, M.mu_nat, catA.comp_assoc, ← A.tHom_comp,
      adj.right_tri, adj.right_tri, A.tHom_id, catA.comp_id]
  · exact x4φψ adj _

theorem x4_rt2 (D : OpmonSymMon A B adj.L) : x4toOp adj (x4toLax adj D) = D := by
  apply x4_op_ext
  · funext X Y
    show x4ψ adj (catA.comp (x4μ adj D _ _) (A.tHom (adj.unit X) (adj.unit Y))) = D.delta X Y
    rw [x4ψ_natL, x4ψμ, catB.comp_assoc, ← D.delta_nat, ← catB.comp_assoc, ← B.tHom_comp,
      adj.left_tri, adj.left_tri, B.tHom_id, catB.id_comp]
  · exact x4ψφ adj _

def x4equiv : LaxSymMon A B adj.R ≃ OpmonSymMon A B adj.L where
  toFun := x4toOp adj
  invFun := x4toLax adj
  left_inv := x4_rt1 adj
  right_inv := x4_rt2 adj

end

section
variable {catA catB : Cat} {A : CartSymMonCat catA} {B : SymMonCat catB} (adj : Adjunction catA catB)

theorem x4_dnatL (D : OpmonSymMon A.sm B adj.L) {X X' : catA.Obj} (Y : catA.Obj)
    (f : catA.Hom X X') :
    catB.comp (B.tHom (adj.L.map f) (catB.id (adj.L.obj Y))) (D.delta X Y) =
      catB.comp (D.delta X' Y) (adj.L.map (A.sm.tHom f (catA.id Y))) := by
  rw [← adj.L.map_id, D.delta_nat]

theorem x4_dnatR (D : OpmonSymMon A.sm B adj.L) (X : catA.Obj) {Y Y' : catA.Obj}
    (f : catA.Hom Y Y') :
    catB.comp (B.tHom (catB.id (adj.L.obj X)) (adj.L.map f)) (D.delta X Y) =
      catB.comp (D.delta X Y') (adj.L.map (A.sm.tHom (catA.id X) f)) := by
  rw [← adj.L.map_id, D.delta_nat]

def x4str (D : OpmonSymMon A.sm B adj.L) (X : catA.Obj) : CocomonStruct B (adj.L.obj X) where
  comul := catB.comp (D.delta X X) (adj.L.map (A.diag X))
  counit := catB.comp D.eps0 (adj.L.map (A.term X))
  coassoc := by
    conv_lhs =>
      rw [x4_tl]
      simp only [catB.comp_assoc]
      rw [← catB.comp_assoc (B.tHom (adj.L.map _) _) (D.delta _ _), x4_dnatL]
      simp only [catB.comp_assoc]
      rw [← catB.comp_assoc (B.tHom _ _) (D.delta _ _), ← catB.comp_assoc (B.assoc _ _ _),
        D.delta_assoc]
      simp only [catB.comp_assoc]
      rw [← adj.L.map_comp, ← adj.L.map_comp, A.diag_coassoc]
    conv_rhs =>
      rw [x4_tr]
      simp only [catB.comp_assoc]
      rw [← catB.comp_assoc (B.tHom _ (adj.L.map _)) (D.delta _ _), x4_dnatR]
      simp only [catB.comp_assoc]
      rw [← adj.L.map_comp]
  counit_left := by
    rw [x4_tl]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (B.tHom (adj.L.map _) _) (D.delta _ _), x4_dnatL]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (B.tHom _ _) (D.delta _ _), ← catB.comp_assoc (B.lunit _),
      D.delta_lunit, ← adj.L.map_comp, ← adj.L.map_comp, A.diag_counit_left, adj.L.map_id]
  counit_right := by
    rw [x4_tr]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (B.tHom _ (adj.L.map _)) (D.delta _ _), x4_dnatR]
    simp only [catB.comp_assoc]
    rw [← catB.comp_assoc (B.tHom _ _) (D.delta _ _), ← catB.comp_assoc (B.runit _),
      D.delta_runit, ← adj.L.map_comp, ← adj.L.map_comp, A.diag_counit_right, adj.L.map_id]
  cocomm := by
    rw [← catB.comp_assoc, D.delta_braid, catB.comp_assoc, ← adj.L.map_comp, A.diag_cocomm]

def x4lift (D : OpmonSymMon A.sm B adj.L) : CocomonLift B adj.L where
  str := x4str adj D
  comul_nat := by
    intro X X' f
    show catB.comp (B.tHom (adj.L.map f) (adj.L.map f))
        (catB.comp (D.delta X X) (adj.L.map (A.diag X))) =
      catB.comp (catB.comp (D.delta X' X') (adj.L.map (A.diag X'))) (adj.L.map f)
    rw [← catB.comp_assoc, D.delta_nat, catB.comp_assoc, catB.comp_assoc, ← adj.L.map_comp,
      ← adj.L.map_comp, A.diag_nat]
  counit_nat := by
    intro X X' f
    show catB.comp (catB.comp D.eps0 (adj.L.map (A.term X'))) (adj.L.map f) =
      catB.comp D.eps0 (adj.L.map (A.term X))
    rw [catB.comp_assoc, ← adj.L.map_comp, A.term_nat]

end

def x4ring (E : AssocRing) : Ring E.R :=
  letI : Add E.R := ⟨E.add⟩
  letI : Mul E.R := ⟨E.mul⟩
  letI : Neg E.R := ⟨E.neg⟩
  letI : Zero E.R := ⟨E.zero⟩
  letI : One E.R := ⟨E.one⟩
  Ring.ofMinimalAxioms E.add_assoc E.zero_add
    (fun a => by show E.add (E.neg a) a = E.zero; rw [E.add_comm]; exact E.add_neg a)
    E.mul_assoc E.one_mul E.mul_one E.left_distrib E.right_distrib

theorem x4_hom_neg (P Q : AssocRing) (f : AssocRingHom P Q) (x : P.R) :
    f.toFun (P.neg x) = Q.neg (f.toFun x) := by
  let _ := x4ring Q
  have h : f.toFun (P.neg x) + f.toFun x = 0 := by
    show Q.add _ _ = Q.zero
    rw [← f.map_add, ← f.map_zero, P.add_comm, P.add_neg]
  exact eq_neg_of_add_eq_zero_left h

theorem x4_lie_ring {α : Type} [Ring α] (x1 x2 y1 y2 : α) (h11 : x1 * y1 = y1 * x1)
    (h12 : x1 * y2 = y2 * x1) (h21 : x2 * y1 = y1 * x2) (h22 : x2 * y2 = y2 * x2) :
    (x1 + y1) * (x2 + y2) + -((x2 + y2) * (x1 + y1)) =
      (x1 * x2 + -(x2 * x1)) + (y1 * y2 + -(y2 * y1)) := by
  simp only [mul_add, add_mul, h11, h12, h21, h22]
  abel

theorem x4_grp_ring {α : Type} [Ring α] (x1 x2 y1 y2 : α) (h : y1 * x2 = x2 * y1) :
    (x1 * y1) * (x2 * y2) = (x1 * x2) * (y1 * y2) := by
  rw [mul_assoc, ← mul_assoc y1, h, mul_assoc, mul_assoc]

theorem x4_part3a : ∀ (B C E : AssocRing) (i₁ : AssocRingHom B E) (i₂ : AssocRingHom C E),
      (∀ (b : B.R) (c : C.R), E.mul (i₁.toFun b) (i₂.toFun c) = E.mul (i₂.toFun c) (i₁.toFun b)) →
      (∀ (b₁ b₂ : B.R) (c₁ c₂ : C.R),
        lieBracket E (E.add (i₁.toFun b₁) (i₂.toFun c₁)) (E.add (i₁.toFun b₂) (i₂.toFun c₂)) =
          E.add (i₁.toFun (lieBracket B b₁ b₂)) (i₂.toFun (lieBracket C c₁ c₂))) ∧
      (∀ (b₁ b₂ : B.R) (c₁ c₂ : C.R),
        E.mul (E.mul (i₁.toFun b₁) (i₂.toFun c₁)) (E.mul (i₁.toFun b₂) (i₂.toFun c₂)) =
          E.mul (i₁.toFun (B.mul b₁ b₂)) (i₂.toFun (C.mul c₁ c₂))) := by
  intro B C E i₁ i₂ hc
  let _ := x4ring E
  refine ⟨fun b₁ b₂ c₁ c₂ => ?_, fun b₁ b₂ c₁ c₂ => ?_⟩
  · unfold lieBracket
    rw [i₁.map_add, i₂.map_add, x4_hom_neg, x4_hom_neg, i₁.map_mul, i₁.map_mul, i₂.map_mul,
      i₂.map_mul]
    exact x4_lie_ring (α := E.R) _ _ _ _ (hc _ _) (hc _ _) (hc _ _) (hc _ _)
  · rw [i₁.map_mul, i₂.map_mul]
    exact x4_grp_ring (α := E.R) _ _ _ _ (hc _ _).symm

theorem x4_part4 :
    ringMat2F2.one ≠ ringMat2F2.zero ∧ IsEmpty (AssocRingHom ringMat2F2 ringF2) := by
  refine ⟨fun h => ?_, ⟨fun f => ?_⟩⟩
  · have := congrArg Mat2F2.a11 h
    exact absurd this (by decide)
  · have h1 : ringMat2F2.add (ringMat2F2.mul (⟨false, true, false, false⟩ : Mat2F2)
        (⟨false, false, true, false⟩ : Mat2F2)) (ringMat2F2.mul (⟨false, false, true, false⟩ : Mat2F2)
        (⟨false, true, false, false⟩ : Mat2F2)) = ringMat2F2.one := rfl
    have h2 := f.map_add (ringMat2F2.mul (⟨false, true, false, false⟩ : Mat2F2)
        (⟨false, false, true, false⟩ : Mat2F2)) (ringMat2F2.mul (⟨false, false, true, false⟩ : Mat2F2)
        (⟨false, true, false, false⟩ : Mat2F2))
    rw [h1, f.map_one] at h2
    have h3 := f.map_mul (⟨false, true, false, false⟩ : Mat2F2) (⟨false, false, true, false⟩ : Mat2F2)
    have h4 := f.map_mul (⟨false, false, true, false⟩ : Mat2F2) (⟨false, true, false, false⟩ : Mat2F2)
    rw [h3, h4] at h2
    revert h2
    generalize f.toFun (⟨false, true, false, false⟩ : Mat2F2) = a
    generalize f.toFun (⟨false, false, true, false⟩ : Mat2F2) = b
    revert a b
    change ∀ a b : Bool, true = xor (a && b) (b && a) → False
    decide

theorem x4_mh_ext {M N : MonObj} {f g : MonHom M N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f with
  | mk f1 _ _ =>
    cases g with
    | mk g1 _ _ =>
      have : f1 = g1 := funext h
      subst this
      rfl

def x4setSM : CartSymMonCat setCat where
  sm := {
    tObj := fun X Y => Prod (X : Type) (Y : Type)
    tHom := fun f g p => (f p.1, g p.2)
    tHom_id := fun _ _ => rfl
    tHom_comp := fun _ _ _ _ => rfl
    unit := Unit
    assoc := fun _ _ _ p => (p.1.1, (p.1.2, p.2))
    assoc_nat := fun _ _ _ => rfl
    lunit := fun _ p => p.2
    lunit_nat := fun _ => rfl
    runit := fun _ p => p.1
    runit_nat := fun _ => rfl
    braid := fun _ _ p => (p.2, p.1)
    braid_nat := fun _ _ => rfl }
  diag := fun _ x => (x, x)
  term := fun _ _ => ()
  diag_nat := fun _ => rfl
  term_nat := fun _ => rfl
  diag_coassoc := fun _ => rfl
  diag_counit_left := fun _ => rfl
  diag_counit_right := fun _ => rfl
  diag_cocomm := fun _ => rfl

def x4prodMon (M N : MonObj) : MonObj where
  X := M.X × N.X
  one := (M.one, N.one)
  mul := fun a b => (M.mul a.1 b.1, N.mul a.2 b.2)
  mul_assoc := fun a b c => Prod.ext (M.mul_assoc _ _ _) (N.mul_assoc _ _ _)
  one_mul := fun a => Prod.ext (M.one_mul _) (N.one_mul _)
  mul_one := fun a => Prod.ext (M.mul_one _) (N.mul_one _)

def x4unitMon : MonObj where
  X := Unit
  one := ()
  mul := fun _ _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl

def x4monSM : SymMonCat monCat where
  tObj := x4prodMon
  tHom := fun f g => ⟨fun p => (f.toFun p.1, g.toFun p.2), Prod.ext f.map_one g.map_one,
    fun _ _ => Prod.ext (f.map_mul _ _) (g.map_mul _ _)⟩
  tHom_id := fun _ _ => rfl
  tHom_comp := fun _ _ _ _ => rfl
  unit := x4unitMon
  assoc := fun _ _ _ => ⟨fun p => (p.1.1, (p.1.2, p.2)), rfl, fun _ _ => rfl⟩
  assoc_nat := fun _ _ _ => rfl
  lunit := fun _ => ⟨fun p => p.2, rfl, fun _ _ => rfl⟩
  lunit_nat := fun _ => rfl
  runit := fun _ => ⟨fun p => p.1, rfl, fun _ _ => rfl⟩
  runit_nat := fun _ => rfl
  braid := fun _ _ => ⟨fun p => (p.2, p.1), rfl, fun _ _ => rfl⟩
  braid_nat := fun _ _ => rfl

def x4freeMon (X : Type) : MonObj where
  X := List X
  one := []
  mul := fun a b => a ++ b
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

def x4fold (M : MonObj) : MonHom (x4freeMon M.X) M where
  toFun := fun l => l.foldr M.mul M.one
  map_one := rfl
  map_mul := by
    intro (x : List M.X) (y : List M.X)
    induction x with
    | nil => exact (M.one_mul _).symm
    | cons a l ih =>
      show M.mul a ((l ++ y).foldr M.mul M.one) = M.mul (M.mul a (l.foldr M.mul M.one)) _
      rw [M.mul_assoc]
      exact congrArg (M.mul a) ih

def x4adj : Adjunction setCat monCat where
  L := {
    obj := x4freeMon
    map := fun f => ⟨List.map f, rfl, fun x y => List.map_append⟩
    map_id := fun _ => x4_mh_ext (fun l => List.map_id l)
    map_comp := fun _ _ => x4_mh_ext (fun l => by
      show List.map _ l = List.map _ (List.map _ l)
      induction l with
      | nil => rfl
      | cons a l ih => exact congrArg (List.cons _) ih) }
  R := {
    obj := MonObj.X
    map := fun f => f.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  unit := fun _ x => [x]
  counit := x4fold
  unit_nat := fun _ => rfl
  counit_nat := by
    intro Y Y' g
    apply x4_mh_ext
    intro l
    induction l with
    | nil => exact g.map_one
    | cons a l ih =>
      show g.toFun (Y.mul a (l.foldr Y.mul Y.one)) = Y'.mul (g.toFun a) _
      rw [g.map_mul]
      exact congrArg (Y'.mul (g.toFun a)) ih
  left_tri := by
    intro X
    apply x4_mh_ext
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih
  right_tri := by
    intro Y
    funext m
    exact Y.mul_one m

theorem x4_part3b : ∃ (setSM : CartSymMonCat setCat) (monSM : SymMonCat monCat)
       (adj : Adjunction setCat monCat),
      (∀ X : Type, (adj.L.obj X).X = List X) ∧
      Nonempty (LaxSymMon setSM.sm monSM adj.R) ∧
      Nonempty (CocomonLift monSM adj.L) := by
  refine ⟨x4setSM, x4monSM, x4adj, fun _ => rfl, ⟨?_⟩, ⟨?_⟩⟩
  · exact {
      mu := fun _ _ p => p
      eta0 := fun _ => ()
      mu_nat := fun _ _ => rfl
      mu_assoc := fun _ _ _ => rfl
      mu_lunit := fun _ => rfl
      mu_runit := fun _ => rfl
      mu_braid := fun _ _ => rfl }
  · exact {
      str := fun X => {
        comul := ⟨fun l => (l, l), rfl, fun _ _ => rfl⟩
        counit := ⟨fun _ => (), rfl, fun _ _ => rfl⟩
        coassoc := rfl
        counit_left := rfl
        counit_right := rfl
        cocomm := rfl }
      comul_nat := fun _ => rfl
      counit_nat := fun _ => rfl }

theorem OMA.solution : type_of% @OMA.S_mo_296505.main := by
  refine ⟨?_, ?_, x4_part3a, x4_part3b, x4_part4⟩
  · intro catA catB A B adj
    exact ⟨x4equiv adj⟩
  · intro catA catB A B adj
    refine ⟨fun M => ⟨x4lift adj (x4toOp adj M)⟩, fun Lf X => ⟨⟨(Lf.str X).counit⟩, ?_⟩⟩
    exact ⟨x4φ adj (Lf.str X).counit⟩
