import OMAStatements.S_mo_485101

open OMA.S_mo_485101
open TrivSqZeroExt
open scoped BigOperators

namespace OMA.P_mo_485101

abbrev R := TrivSqZeroExt ℚ ℚ
abbrev T := TrivSqZeroExt R R

def cR : Fin 2 → R →ₗ[ℚ] ℚ :=
  ![LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ]

def cT : Fin 4 → T →ₗ[ℚ] ℚ :=
  ![(cR 0).comp (LinearMap.fst ℚ R R), (cR 0).comp (LinearMap.snd ℚ R R),
    (cR 1).comp (LinearMap.fst ℚ R R), (cR 1).comp (LinearMap.snd ℚ R R)]

def degR : Fin 2 → ℕ := ![0, 3]

def degT : Fin 4 → ℕ := fun k => k.val

def grade {V : Type*} [AddCommGroup V] [Module ℚ V] {k : ℕ}
    (c : Fin k → V →ₗ[ℚ] ℚ) (deg : Fin k → ℕ) (n : ℕ) : Submodule ℚ V where
  carrier := {x | ∀ j, n ≠ deg j → c j x = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb j hj; simp [ha j hj, hb j hj]
  smul_mem' := by intro r x hx j hj; simp [hx j hj]

lemma internal {V : Type*} [AddCommGroup V] [Module ℚ V] {k : ℕ}
    (c : Fin k → V →ₗ[ℚ] ℚ) (deg : Fin k → ℕ) (b : Fin k → V)
    (sep : ∀ x, (∀ i, c i x = 0) → x = 0)
    (decomp : ∀ x, (∑ i, c i x • b i) = x)
    (hb : ∀ i, b i ∈ grade c deg (deg i)) : DirectSum.IsInternal (grade c deg) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_def]
  refine ⟨fun n => Submodule.disjoint_def.mpr ?_, eq_top_iff.mpr ?_⟩
  · intro x hx hy
    apply sep
    intro i
    by_cases h : n = deg i
    · have hle : (⨆ j : ℕ, ⨆ _ : j ≠ n, grade c deg j) ≤ LinearMap.ker (c i) := by
        refine iSup_le fun j => iSup_le fun hj y hy => ?_
        exact hy i (by simpa [h] using hj)
      exact hle hy
    · exact hx i h
  · intro x _
    rw [← decomp x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem (deg i) ((grade c deg (deg i)).smul_mem _ (hb i))

@[simp] lemma memR (n : ℕ) (x : R) : x ∈ grade cR degR n ↔
    (n ≠ 0 → x.fst = 0) ∧ (n ≠ 3 → x.snd = 0) := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0,h1⟩ j; fin_cases j <;> assumption

@[simp] lemma memT (n : ℕ) (x : T) : x ∈ grade cT degT n ↔
    (n ≠ 0 → x.fst.fst = 0) ∧ (n ≠ 1 → x.snd.fst = 0) ∧
    (n ≠ 2 → x.fst.snd = 0) ∧ (n ≠ 3 → x.snd.snd = 0) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ j; fin_cases j <;> assumption

def mkR (a b : ℚ) : R := (a,b)

@[simp] lemma mkR0 (a b : ℚ) : (mkR a b).fst = a := rfl
@[simp] lemma mkR1 (a b : ℚ) : (mkR a b).snd = b := rfl

def mkT (a b c d : ℚ) : T := ((a,c),(b,d))

@[simp] lemma mkT00 (a b c d : ℚ) : (mkT a b c d).fst.fst = a := rfl
@[simp] lemma mkT01 (a b c d : ℚ) : (mkT a b c d).snd.fst = b := rfl
@[simp] lemma mkT02 (a b c d : ℚ) : (mkT a b c d).fst.snd = c := rfl
@[simp] lemma mkT03 (a b c d : ℚ) : (mkT a b c d).snd.snd = d := rfl

@[simp] lemma mkTZero : mkT 0 0 0 0 = 0 := rfl

def bR : Fin 2 → R := ![mkR 1 0, mkR 0 1]
def bT : Fin 4 → T := ![mkT 1 0 0 0, mkT 0 1 0 0, mkT 0 0 1 0, mkT 0 0 0 1]

lemma intR : DirectSum.IsInternal (grade cR degR) := by
  apply internal cR degR bR
  · intro x h; exact TrivSqZeroExt.ext (h 0) (h 1)
  · intro x
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change x.fst • mkR 1 0 + (x.snd • mkR 0 1 + 0) = x
    apply TrivSqZeroExt.ext <;> simp
  · intro i; fin_cases i <;> rw [memR] <;> norm_num [degR,bR,Matrix.cons_val_zero,Matrix.cons_val_succ]

lemma intT : DirectSum.IsInternal (grade cT degT) := by
  apply internal cT degT bT
  · intro x h; exact TrivSqZeroExt.ext (TrivSqZeroExt.ext (h 0) (h 2))
      (TrivSqZeroExt.ext (h 1) (h 3))
  · intro x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change x.fst.fst • mkT 1 0 0 0 + (x.snd.fst • mkT 0 1 0 0 +
      (x.fst.snd • mkT 0 0 1 0 + x.snd.snd • mkT 0 0 0 1)) = x
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  · intro i; fin_cases i <;> rw [memT] <;> norm_num [degT,bT,Matrix.cons_val_zero,Matrix.cons_val_succ]

def dT : T →ₗ[ℚ] T where
  toFun x := mkT 0 0 x.snd.fst 0
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro r x; ext <;> simp

@[simp] lemma dT_apply (x : T) : dT x = mkT 0 0 x.snd.fst 0 := rfl

lemma Rzero {n : ℕ} {x : R} (hn : 3 < n) (hx : x ∈ grade cR degR n) : x = 0 := by
  rw [memR] at hx
  exact TrivSqZeroExt.ext (hx.1 (by omega)) (hx.2 (by omega))

lemma Tzero {n : ℕ} {x : T} (hn : 3 < n) (hx : x ∈ grade cT degT n) : x = 0 := by
  rw [memT] at hx
  exact TrivSqZeroExt.ext (TrivSqZeroExt.ext (hx.1 (by omega)) (hx.2.2.1 (by omega)))
    (TrivSqZeroExt.ext (hx.2.1 (by omega)) (hx.2.2.2 (by omega)))

abbrev D : CDGA where
  carrier := R
  grade := grade cR degR
  directSum := intR
  one_mem := by simp
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i ≤ 3
    · by_cases hj : j ≤ 3
      · interval_cases i <;> interval_cases j <;>
          norm_num [memR, op_smul_eq_mul, Rat.smul_def] at ha hb ⊢ <;>
          simp_all
      · simp [Rzero (by omega) hb]
    · simp [Rzero (by omega) ha]
  graded_comm := by
    intro i j a b ha hb
    by_cases hi : i ≤ 3
    · by_cases hj : j ≤ 3
      · interval_cases i <;> interval_cases j <;> ext <;>
          norm_num [memR, op_smul_eq_mul, Rat.smul_def] at ha hb ⊢ <;>
          simp_all [mul_comm]
      · simp [Rzero (by omega) hb]
    · simp [Rzero (by omega) ha]
  d := 0
  d_mem := by simp
  d_sq := by simp
  leibniz := by simp

set_option maxHeartbeats 2000000 in
abbrev E : CDGA where
  carrier := T
  grade := grade cT degT
  directSum := intT
  one_mem := by simp
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i ≤ 3
    · by_cases hj : j ≤ 3
      · interval_cases i <;> interval_cases j <;>
          norm_num [memT, op_smul_eq_mul, smul_eq_mul] at ha hb ⊢ <;> simp_all
      · simp [Tzero (by omega) hb]
    · simp [Tzero (by omega) ha]
  graded_comm := by
    intro i j a b ha hb
    by_cases hi : i ≤ 3
    · by_cases hj : j ≤ 3
      · interval_cases i <;> interval_cases j <;> ext <;>
          norm_num [memT, op_smul_eq_mul, smul_eq_mul] at ha hb ⊢ <;>
          simp_all [mul_comm, add_comm]
      · simp [Tzero (by omega) hb]
    · simp [Tzero (by omega) ha]
  d := dT
  d_mem := by
    intro i a ha
    by_cases hi : i ≤ 3
    · interval_cases i <;> norm_num [memT] at ha ⊢ <;> simp_all
    · simp [Tzero (by omega) ha]
  d_sq := by intro a; rfl
  leibniz := by
    intro i a ha b
    by_cases hi : i ≤ 3
    · interval_cases i <;> ext <;>
        norm_num [memT, op_smul_eq_mul, smul_eq_mul] at ha ⊢ <;>
        simp_all [mul_comm, add_comm]
    · simp [Tzero (by omega) ha]

def inc : R →ₐ[ℚ] T where
  toFun x := mkT x.fst 0 0 x.snd
  map_one' := rfl
  map_zero' := rfl
  map_add' := by intro a b; ext <;> simp
  map_mul' := by intro a b; ext <;> simp [smul_eq_mul, op_smul_eq_mul, add_comm]
  commutes' := by intro r; rfl

@[simp] lemma inc_apply (x : R) : inc x = mkT x.fst 0 0 x.snd := rfl

def f : Hom D E where
  alg := inc
  graded := by
    intro n x hx
    change x ∈ grade cR degR n at hx
    change inc x ∈ grade cT degT n
    simpa only [memR,memT,inc_apply,mkT00,mkT01,mkT02,mkT03,imp_true_iff,true_and] using (memR n x).mp hx
  comm_d := by intro a; rfl

def iD : Hom D D where
  alg := AlgHom.id ℚ _
  graded := by intro n a ha; exact ha
  comm_d := by simp

lemma quasi : QuasiIso f := by
  constructor
  · intro n a ha hda hb
    left
    rcases hb with h | ⟨m,y,hm,hy,h⟩
    · change inc a = 0 at h
      exact TrivSqZeroExt.ext (congrArg (fun x : T => x.fst.fst) h)
        (congrArg (fun x : T => x.snd.snd) h)
    · change dT y = inc a at h
      exact TrivSqZeroExt.ext (congrArg (fun x : T => x.fst.fst) h).symm
        (congrArg (fun x : T => x.snd.snd) h).symm
  · intro n b hb hdb
    change b ∈ grade cT degT n at hb
    change dT b = 0 at hdb
    have h1 : b.snd.fst = 0 := congrArg (fun x : T => x.fst.snd) hdb
    refine ⟨mkR b.fst.fst b.snd.snd, ?_, rfl, ?_⟩
    · change mkR b.fst.fst b.snd.snd ∈ grade cR degR n
      rw [memR]
      rw [memT] at hb
      exact ⟨hb.1,hb.2.2.2⟩
    · by_cases hn : n = 2
      · right
        refine ⟨1, mkT 0 b.fst.snd 0 0, by omega, ?_, ?_⟩
        · change _ ∈ grade cT degT 1
          norm_num
        · change dT _ = b - inc _
          ext <;> simp [h1]
      · left
        change b - inc _ = 0
        have h2 := (memT n b).mp hb |>.2.2.1 hn
        ext <;> simp [h1,h2]

universe u

abbrev liftCDGA (A : CDGA.{0}) : CDGA.{u} where
  carrier := ULift.{u} A.carrier
  grade n := (A.grade n).comap ULift.moduleEquiv.toLinearMap
  directSum := by
    let e : Submodule ℚ A.carrier ≃o Submodule ℚ (ULift.{u} A.carrier) :=
      (Submodule.orderIsoMapComap ULift.moduleEquiv).symm
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    change iSupIndep (e ∘ A.grade) ∧ (⨆ n, e (A.grade n)) = ⊤
    exact ⟨A.directSum.submodule_iSupIndep.map_orderIso e, by
      rw [← e.map_iSup, A.directSum.submodule_iSup_eq_top, e.map_top]⟩
  one_mem := A.one_mem
  mul_mem := by intro i j a b ha hb; exact A.mul_mem ha hb
  graded_comm := by
    intro i j a b ha hb
    exact ULift.ext _ _ (A.graded_comm ha hb)
  d := ULift.moduleEquiv.symm.toLinearMap.comp (A.d.comp ULift.moduleEquiv.toLinearMap)
  d_mem := by intro i a ha; exact A.d_mem ha
  d_sq := by intro a; exact ULift.ext _ _ (A.d_sq a.down)
  leibniz := by intro i a ha b; exact ULift.ext _ _ (A.leibniz ha b.down)

def liftHom {A B : CDGA.{0}} (g : Hom A B) : Hom (liftCDGA.{u} A) (liftCDGA.{u} B) where
  alg := ULift.algEquiv.symm.toAlgHom.comp (g.alg.comp ULift.algEquiv.toAlgHom)
  graded := by intro n a ha; exact g.graded n a.down ha
  comm_d := by intro a; exact ULift.ext _ _ (g.comm_d a.down)

lemma liftBoundary (A : CDGA.{0}) (n : ℕ) (a : ULift.{u} A.carrier) :
    IsBoundary (liftCDGA A) n a ↔ IsBoundary A n a.down := by
  constructor
  · rintro (h|⟨m,y,hm,hy,h⟩)
    · exact Or.inl (congrArg ULift.down h)
    · exact Or.inr ⟨m,y.down,hm,hy,congrArg ULift.down h⟩
  · rintro (h|⟨m,y,hm,hy,h⟩)
    · exact Or.inl (ULift.ext _ _ h)
    · exact Or.inr ⟨m,ULift.up y,hm,hy,ULift.ext _ _ h⟩

lemma liftQuasi {A B : CDGA.{0}} {g : Hom A B} (h : QuasiIso g) :
    QuasiIso (liftHom.{u} g) := by
  constructor
  · intro n a ha hda hb
    exact (liftBoundary A n a).mpr (h.1 n a.down ha (congrArg ULift.down hda)
      ((liftBoundary B n _).mp hb))
  · intro n b hb hdb
    obtain ⟨a,ha,hda,hab⟩ := h.2 n b.down hb (congrArg ULift.down hdb)
    exact ⟨ULift.up a,ha,ULift.ext _ _ hda,(liftBoundary B n _).mpr hab⟩

lemma modelOfQuasi {A B : CDGA.{u}} (g : Hom A B) (h : QuasiIso g) : HasModelRetraction g := by
  let i : Hom A A := ⟨AlgHom.id ℚ _,fun _ _ ha => ha,fun _ => rfl⟩
  refine ⟨A,i,g,i,?_,h,by rfl,by rfl⟩
  refine ⟨ULift.{u} Empty,fun _ _ => False,fun j => j.down.elim,fun j => j.down.elim,
    inferInstance,fun j => j.down.elim,fun j => j.down.elim,?_⟩
  intro C g' w hg hw
  refine ⟨g',⟨hg,by simp [i],fun j => j.down.elim⟩,?_⟩
  intro k hk
  simpa [i] using hk.2.1

lemma noPathLift : ¬ HasPathRetraction (liftHom.{u} f) := by
  rintro ⟨r,⟨H⟩⟩
  let x : ULift.{u} T := ULift.up (mkT 0 0 1 0)
  let y : ULift.{u} T := ULift.up (mkT 0 1 0 0)
  let z : ULift.{u} R := ULift.up (mkR 0 1)
  have hx := r.graded 2 x (by change x.down ∈ grade cT degT 2; norm_num [x])
  change (r.alg x).down ∈ grade cR degR 2 at hx
  have hx0 : r.alg x = 0 := by
    apply ULift.ext
    have hh := (memR 2 (r.alg x).down).mp hx
    exact TrivSqZeroExt.ext (hh.1 (by decide)) (hh.2 (by decide))
  have hprod : (liftHom.{u} f).alg z = x*y := by
    apply ULift.ext
    change inc z.down = x.down * y.down
    ext <;> norm_num [x,y,z,smul_eq_mul,op_smul_eq_mul]
  have hp0 : H.p z 0 = 0 := by
    have h0 := H.at_zero z
    change H.p z 0 = r.alg ((liftHom.{u} f).alg z) at h0
    rw [hprod, map_mul, hx0, zero_mul] at h0
    exact h0
  have hp : ∀ n, H.p z n = 0 := by
    intro n
    cases n with
    | zero => exact hp0
    | succ n =>
      have h := H.q_d 3 n z (by change z.down ∈ grade cR degR 3; norm_num [z])
      change H.q (0 : ULift.{u} R) n = 0 + ((-1 : ℚ)^3 * (n+1 : ℚ)) • H.p z (n+1) at h
      simp only [map_zero,Finsupp.zero_apply,zero_add] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by norm_num) (by positivity))
  have he : H.p z = 0 := Finsupp.ext fun n => by rw [Finsupp.zero_apply]; exact hp n
  have h := H.at_one z
  rw [he] at h
  change (0 : ULift.{u} R) = z at h
  have hh := congrArg (fun a : ULift.{u} R => a.down.snd) h
  norm_num [z] at hh

end OMA.P_mo_485101

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485101.main) := by
  intro h
  exact OMA.P_mo_485101.noPathLift ((h (OMA.P_mo_485101.liftHom OMA.P_mo_485101.f)).mp
    (OMA.P_mo_485101.modelOfQuasi _ (OMA.P_mo_485101.liftQuasi OMA.P_mo_485101.quasi)))
