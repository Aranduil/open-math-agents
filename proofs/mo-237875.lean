import OMAStatements.S_mo_237875
import Mathlib

-- Problem: mo-237875
-- Upstream: https://mathoverflow.net/questions/237875
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_237875
open OMA.S_mo_237875
variable {R : CommRingData} {X Y A B W : ModuleData R}

lemma mz (f : LinMap X Y) : f.toFun X.zero = Y.zero := by
  have h := congrArg (Y.add (Y.neg (f.toFun X.zero))) (f.map_add X.zero X.zero)
  rw [X.zero_add, ← Y.add_assoc, Y.add_left_neg, Y.zero_add] at h
  exact h.symm

lemma az (x : X.carrier) : X.add x X.zero = x := by rw [X.add_comm, X.zero_add]

lemma subeq (x y : X.carrier) : X.add x (X.neg y) = X.zero ↔ x = y :=
  ⟨fun h => by
    simpa only [X.add_assoc, X.add_left_neg, az, X.zero_add] using congrArg (X.add · y) h,
    by rintro rfl; rw [X.add_comm, X.add_left_neg]⟩

lemma nz (M : ModuleData R) : M.neg M.zero = M.zero := by
  simpa only [az] using M.add_left_neg M.zero

lemma extL {f g : LinMap X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma ap {f g : LinMap X Y} (h : f = g) (x : X.carrier) : f.toFun x = g.toFun x := by rw [h]

def primal (a : LinMap A Y) (b : LinMap Y B) (f : LinMap X Y) :=
  (∀ x u, a.toFun u = f.toFun x → x = X.zero) ∧
  (∀ y, b.toFun y = B.zero → ∃ x u, a.toFun u = Y.add (f.toFun x) (Y.neg y))

def dual (a : LinMap A Y) (b : LinMap Y B) (f : LinMap X Y) (M : ModuleData R) :=
  (∀ p : LinMap Y M, (∀ u, p.toFun (a.toFun u) = M.zero) →
    (∀ x, p.toFun (f.toFun x) = M.zero) →
    ∃ q : LinMap B M, ∀ y, q.toFun (b.toFun y) = p.toFun y) ∧
  (∀ t : LinMap X M, ∃ p : LinMap Y M, (∀ u, p.toFun (a.toFun u) = M.zero) ∧
    ∀ x, p.toFun (f.toFun x) = t.toFun x)

variable (C : CochainComplex R) (F : CochainMap (concentratedZero R (regModule R)) C)
abbrev S (R : CommRingData) := concentratedZero R (regModule R)

lemma primalIff : IsQuasiIso F ↔ ∀ i, primal (C.d i) (C.d (i+1)) (F.f (i+1)) := by
  constructor
  · intro h i
    exact ⟨fun x u hu => (h.1 i x rfl ⟨u, hu⟩).choose_spec.symm, fun y hy => by
      obtain ⟨x, _, hx⟩ := h.2 i y hy; exact ⟨x, hx⟩⟩
  · intro h
    exact ⟨fun i x _ ⟨u, hu⟩ => ⟨(S R |>.obj i).zero, ((h i).1 x u hu).symm⟩, fun i y hy => by
      obtain ⟨x,hx⟩ := (h i).2 y hy; exact ⟨x,rfl,hx⟩⟩

lemma traceIff (M : ModuleData R) (d : Int) :
    IsQuasiIso (grothendieckTraceMap R C M d F) ↔
    ∀ i, dual (C.d i) (C.d (i+1)) (F.f (i+1)) M := by
  unfold IsQuasiIso IsCocycle IsCoboundaryAtSucc
  dsimp only [grothendieckTraceMap, dualComplex]
  refine forall_and.symm.trans ((forall_congr' (q := fun n =>
    dual (C.d (d-(n+1+1))) (C.d (d-(n+1+1)+1)) (F.f (d-(n+1+1)+1)) M) fun n => ?_).trans
    ⟨fun h i => ?_, fun h n => h _⟩)
  · generalize_proofs p q
    revert p q
    rw [show d-(n+1) = d-(n+1+1)+1 by omega, show d-n = d-(n+1+1)+1+1 by omega]
    generalize d-(n+1+1) = i
    intro p q
    dsimp only [dualDiffAux]
    constructor
    · intro h
      constructor
      · intro p hp hf
        obtain ⟨q,hq⟩ := h.1 p (extL hp) ⟨zeroLinMap _ _, extL (fun x => (hf x).symm)⟩
        exact ⟨q, ap hq⟩
      · intro t
        obtain ⟨p,hp,q,hq⟩ := h.2 t (extL fun _ => mz t)
        exact ⟨p, ap hp, fun x => (subeq _ _).mp ((ap hq x).symm.trans (mz q))⟩
    · intro h
      constructor
      · rintro p hp ⟨q,hq⟩
        obtain ⟨t,ht⟩ := h.1 p (ap hp) (fun x => (ap hq x).symm.trans (mz q))
        exact ⟨t,extL ht⟩
      · intro t _
        obtain ⟨p,hp,hf⟩ := h.2 t
        exact ⟨p,extL hp,zeroLinMap _ _,extL fun x => ((subeq _ _).mpr (hf x)).symm⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = d-(n+1+1) := ⟨d-i-2, by omega⟩
    exact h n

lemma mn (f : LinMap X Y) (x : X.carrier) :
    f.toFun (X.neg x) = Y.neg (f.toFun x) := by
  have h := congrArg (Y.add (Y.neg (f.toFun x))) (f.map_add x (X.neg x))
  rw [← Y.add_assoc, Y.add_left_neg, Y.zero_add, (subeq x x).mpr rfl, mz, az] at h
  exact h.symm

def kerM (g : LinMap X Y) : ModuleData R where
  carrier := {x // g.toFun x = Y.zero}
  zero := ⟨_,mz g⟩
  add x y := ⟨X.add x.val y.val, by rw [g.map_add,x.property,y.property,Y.zero_add]⟩
  neg x := ⟨X.neg x.val, by rw [mn,x.property,nz]⟩
  smul r x := ⟨X.smul r x.val, by
    rw [g.map_smul,x.property]
    exact ((zeroLinMap X Y).map_smul r X.zero).symm⟩
  add_assoc _ _ _ := Subtype.ext (X.add_assoc _ _ _)
  zero_add _ := Subtype.ext (X.zero_add _)
  add_comm _ _ := Subtype.ext (X.add_comm _ _)
  add_left_neg _ := Subtype.ext (X.add_left_neg _)
  one_smul _ := Subtype.ext (X.one_smul _)
  mul_smul _ _ _ := Subtype.ext (X.mul_smul _ _ _)
  smul_add _ _ _ := Subtype.ext (X.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (X.add_smul _ _ _)

lemma factor (inj : IsInjectiveDualizing R W) (g : LinMap X Y) (t : LinMap X W)
    (h : ∀ x, g.toFun x = Y.zero → t.toFun x = W.zero) :
    ∃ p : LinMap Y W, ∀ x, p.toFun (g.toFun x) = t.toFun x :=
  inj (kerM g) X Y ⟨fun x => x.val,fun _ _ => rfl,fun _ _ => rfl⟩ g
    (fun x => x.property) (fun x hx => ⟨⟨x,hx⟩,rfl⟩) t (fun x => h _ x.property)

lemma flipSub {x y z : Y.carrier} (h : z = Y.add x (Y.neg y)) :
    Y.add x (Y.neg z) = y := by
  apply (subeq _ _).mp
  rw [Y.add_assoc,Y.add_comm (Y.neg z),← Y.add_assoc,← h,(subeq z z).mpr rfl]

def pr1 (M N : ModuleData R) : LinMap (prodModule M N) M := ⟨Prod.fst,fun _ _ => rfl,fun _ _ => rfl⟩
def pr2 (M N : ModuleData R) : LinMap (prodModule M N) N := ⟨Prod.snd,fun _ _ => rfl,fun _ _ => rfl⟩

variable (a : LinMap A Y) (b : LinMap Y B) (f : LinMap X Y)

def joinL : LinMap (prodModule X A) Y :=
  (homModule R _ Y).add (compLinMap f (pr1 X A)) ((homModule R _ Y).neg (compLinMap a (pr2 X A)))

lemma dualOf (inj : IsInjectiveDualizing R W) (h : primal a b f) : dual a b f W := by
  constructor
  · intro p ha hf
    apply factor inj
    intro y hy
    obtain ⟨x,u,hu⟩ := h.2 y hy
    rw [← flipSub hu,p.map_add,mn,ha,hf,nz,W.zero_add]
  · intro t
    obtain ⟨p,hp⟩ := factor inj (joinL a f) (compLinMap t (pr1 X A)) (fun v hv =>
      (congrArg t.toFun (h.1 v.1 v.2 ((subeq _ _).mp hv).symm)).trans (mz t))
    refine ⟨p,?_,?_⟩
    · intro u
      have e := hp (X.zero,u)
      change p.toFun (Y.add (f.toFun X.zero) (Y.neg (a.toFun u))) = t.toFun X.zero at e
      rw [mz,Y.zero_add,mn,mz] at e
      have k := W.add_left_neg (p.toFun (a.toFun u))
      rwa [e,W.zero_add] at k
    · intro x
      have e := hp (x,A.zero)
      change p.toFun (Y.add (f.toFun x) (Y.neg (a.toFun A.zero))) = t.toFun x at e
      rwa [mz,nz,az] at e

lemma primalOf (faith : IsFaithfulDualizing R W) (h : dual a b f W) : primal a b f := by
  constructor
  · intro x u hu
    by_contra hx
    obtain ⟨t,_,ht⟩ := faith X X (zeroLinMap X X) x (fun ⟨_,e⟩ => hx e.symm)
    obtain ⟨p,ha,hf⟩ := h.2 t
    exact ht (by rw [← hf,← hu,ha])
  · intro y hy
    by_contra hno
    obtain ⟨p,hp,hn⟩ := faith _ _ (joinL a f) y (by
      rintro ⟨⟨x,u⟩,e⟩
      exact hno ⟨x,u,(flipSub (x := f.toFun x) (y := a.toFun u) e.symm).symm⟩)
    have aux (x : X.carrier) (u : A.carrier) : p.toFun (f.toFun x) = p.toFun (a.toFun u) := by
      have e := hp (x,u)
      change p.toFun (Y.add (f.toFun x) (Y.neg (a.toFun u))) = _ at e
      rwa [p.map_add,mn,subeq] at e
    obtain ⟨q,hq⟩ := h.1 p (fun u => by rw [← aux X.zero,mz,mz])
      (fun x => by rw [aux x A.zero,mz,mz])
    exact hn (by rw [← hq,hy,mz])

lemma rn (T : CommRingData) : T.neg T.zero = T.zero := nz (regModule T)
lemma ra (x : R.carrier) : R.add x R.zero = x := az (X := regModule R) x

def cut (T : CommRingData) (P Q : Nat → Int → Prop) (D : Int → Prop)
    [DecidablePred D] (h : ∀ a b, P a b → D b → Q a b) :
    LinMap (chartModule T P) (chartModule T Q) where
  toFun x := ⟨fun a b => if D b then x.val a b else T.zero, by
    intro a b hb
    dsimp only
    split
    · rename_i e
      exact x.property a b (fun k => hb (h a b k e))
    · rfl⟩
  map_add x y := by
    apply Subtype.ext
    funext a b
    dsimp only [chartModule]
    split
    · rfl
    · exact (T.zero_add _).symm
  map_smul r x := by
    apply Subtype.ext
    funext a b
    dsimp only [chartModule]
    split
    · rfl
    · exact (zeroLinMap (regModule T) (regModule T)).map_smul r T.zero

abbrev U (T : CommRingData) := prodModule (blowupU0 T) (blowupU1 T)

def retractL (T : CommRingData) : LinMap (U T) (affinePlaneModule T) :=
  compLinMap (cut T (fun a b => b ≤ (a : Int)) (fun a b => 0 ≤ b ∧ b ≤ (a : Int))
    (fun b => 0 ≤ b) (fun _ _ h e => ⟨e,h⟩)) (pr2 _ _)

def splitL (T : CommRingData) : LinMap (blowupU01 T) (U T) :=
  let l : LinMap (blowupU01 T) (blowupU0 T) :=
    (homModule T _ (blowupU0 T)).neg
      (cut T (fun _ _ => True) (fun _ b => 0 ≤ b) (fun b => 0 ≤ b) (fun _ _ _ e => e))
  let r := cut T (fun _ _ => True) (fun a b => b ≤ (a : Int)) (fun b => b < 0)
    (fun _ _ _ e => by omega)
  ⟨fun x => (l.toFun x,r.toFun x),fun x y => Prod.ext (l.map_add x y) (r.map_add x y),
    fun s x => Prod.ext (l.map_smul s x) (r.map_smul s x)⟩

lemma swapNeg (x y : R.carrier) : R.add y (R.neg x) = R.neg (R.add x (R.neg y)) := by
  have e : R.add (R.add x (R.neg y)) (R.add y (R.neg x)) = R.zero := by
    rw [R.add_assoc,← R.add_assoc (R.neg y),R.add_left_neg,R.zero_add,
      R.add_comm,R.add_left_neg]
  have k := congrArg (R.add (R.neg (R.add x (R.neg y)))) e
  rw [← R.add_assoc,R.add_left_neg,R.zero_add,ra] at k
  exact k

end OMA.Aux_mo_237875

open OMA.Aux_mo_237875 OMA.S_mo_237875 in
theorem OMA.solution : type_of% @OMA.S_mo_237875.main := by
  refine ⟨?_,?_,?_,?_,?_,fun T => ⟨⟨fun | .ofNat 0 => retractL T | _ => zeroLinMap _ _,
      fun | .ofNat 0, _ | .ofNat (_+1), _ | .negSucc (_+1), _ => rfl
          | .negSucc 0, _ => (mz (retractL T)).symm⟩,
    fun _ => zeroLinMap _ _, fun | .ofNat 0 => splitL T | _ => zeroLinMap _ _, ?_, ?_⟩,?_,
    Int.one_ne_zero, fun m hm he =>
      Nat.one_ne_zero ((Nat.mod_eq_of_lt hm).symm.trans (congrArg Fin.val he))⟩
  · rintro R C M d F ⟨H⟩
    refine (traceIff C F M d).mpr fun i => ⟨fun p ha hf => ?_, fun t => ?_⟩
    · refine ⟨(homModule R _ M).neg (compLinMap p (H.hD (i+1))), fun y => ?_⟩
      have e := congrArg p.toFun (H.right_inv i y)
      rw [p.map_add,p.map_add,hf,ha,M.zero_add,M.zero_add,mn] at e
      exact (congrArg M.neg e).symm.trans ((subeq _ _).mp (M.add_left_neg _))
    · refine ⟨compLinMap t (H.inv.f (i+1)),
        fun u => (congrArg t.toFun (H.inv.comm i u)).symm.trans (mz t),
        fun x => congrArg t.toFun ((subeq _ _).mp ((H.left_inv i x).trans
          ((ModuleData.zero_add _ _).trans (mz (H.hC (i+1))))))⟩
  · intro R C M d F inj faith
    rw [traceIff,primalIff]
    exact ⟨fun h i => primalOf _ _ _ faith (h i), fun h i => dualOf _ _ _ inj (h i)⟩
  · intro C M d G
    have z (x : M.carrier) : x = M.zero := by
      have h : M.smul (zmodRing 1 le_rfl).one x = _ :=
        M.add_smul (zmodRing 1 le_rfl).one (zmodRing 1 le_rfl).one x
      rw [M.one_smul] at h
      have k := congrArg (M.add (M.neg x)) h
      rw [← M.add_assoc,M.add_left_neg,M.zero_add] at k
      exact k.symm
    exact (traceIff C G M d).mpr fun i =>
      ⟨fun p _ _ => ⟨zeroLinMap _ _, fun y => (z (p.toFun y)).symm⟩,
        fun t => ⟨zeroLinMap _ _,fun _ => rfl,fun x => (z (t.toFun x)).symm⟩⟩
  · intro m d hm hd hdvd φ
    let e : Fin d := ⟨1 % d,Nat.mod_lt _ hd⟩
    let v : Fin m := φ.toFun e
    have act (n : Nat) : (φ.toFun ⟨n % d,Nat.mod_lt _ hd⟩).val = (n * v.val) % m := by
      have H := φ.map_smul ⟨n % m,Nat.mod_lt _ hm⟩ e
      change φ.toFun ⟨(n % m * (1 % d)) % d,_⟩ = (⟨(n % m * v.val) % m,_⟩ : Fin m) at H
      simpa only [Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_one,Nat.mod_mod_of_dvd _ hdvd]
        using congrArg Fin.val H
    have hv : m ∣ d * v.val := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← act]
      simp only [Nat.mod_self]
      exact congrArg Fin.val (mz φ)
    obtain ⟨c,hc⟩ := (Nat.div_dvd_iff_dvd_mul hdvd hd).2 hv
    refine ⟨⟨c % m,Nat.mod_lt _ hm⟩,fun (x : Fin d) => Fin.ext ?_⟩
    have hx := act x.val
    simp only [Nat.mod_eq_of_lt x.isLt,Fin.eta,hc] at hx
    simp only [hx,Nat.mod_mul_mod]
    ring_nf
  · intro m d hm hd hdvd x hx
    let k := m / d
    have ek : k * d = m := Nat.div_mul_cancel hdvd
    have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hm hdvd) hd
    have lt (y : Fin d) : k * y.val < m := (Nat.mul_lt_mul_of_pos_left y.isLt hk).trans_eq ek
    have red (n : Nat) : k * (n % d) = (k*n) % m := by rw [← ek,Nat.mul_mod_mul_left]
    refine ⟨⟨fun y => ⟨k*y.val,lt y⟩,fun y z => Fin.ext ?_,fun r y => Fin.ext ?_⟩,fun h => ?_⟩
    · change k * ((y.val + z.val) % d) = (k*y.val+k*z.val) % m
      rw [red,Nat.mul_add]
    · change k * ((r.val * y.val) % d) = (r.val*(k*y.val)) % m
      rw [red,Nat.mul_left_comm]
    · have e : k*x.val = 0 := congrArg Fin.val h
      exact hx (Fin.ext ((Nat.mul_eq_zero.mp e).resolve_left hk.ne'))
  · intro n x
    match n with
    | .negSucc 0 =>
      refine ((subeq (X := affinePlaneModule T) _ _).mpr ?_).trans
        ((affinePlaneModule T).zero_add _).symm
      apply Subtype.ext
      funext a b
      change (if 0 ≤ b then x.val a b else T.zero) = x.val a b
      split_ifs with h
      exacts [rfl, (x.property a b fun e => h e.1).symm]
    | .negSucc (_+1) | .ofNat _ => rfl
  · intro n x
    match n with
    | .negSucc 0 =>
      refine Eq.trans ?_ ((U T).zero_add _).symm
      apply Prod.ext
      · apply Subtype.ext
        funext a b
        change T.add (if 0 ≤ b then x.2.val a b else T.zero) (T.neg (x.1.val a b)) =
          T.neg (if 0 ≤ b then T.add (x.1.val a b) (T.neg (x.2.val a b)) else T.zero)
        split
        · exact swapNeg _ _
        · rename_i h
          rw [x.1.property a b h,T.zero_add]
      · apply Subtype.ext
        funext a b
        change T.add (if 0 ≤ b then x.2.val a b else T.zero) (T.neg (x.2.val a b)) =
          if b < 0 then T.add (x.1.val a b) (T.neg (x.2.val a b)) else T.zero
        by_cases h : 0 ≤ b
        · rw [if_pos h,if_neg (not_lt.mpr h),T.add_comm,T.add_left_neg]
        · rw [if_neg h,if_pos (lt_of_not_ge h),x.1.property a b h]
    | .ofNat 0 =>
      refine ((blowupU01 T).zero_add _).trans (.trans ?_ (az _).symm)
      apply Subtype.ext
      funext a b
      change T.neg (x.val a b) = T.add (T.neg (if 0 ≤ b then x.val a b else T.zero))
        (T.neg (if b < 0 then x.val a b else T.zero))
      by_cases h : 0 ≤ b
      · rw [if_pos h,if_neg (not_lt.mpr h),rn,ra]
      · rw [if_neg h,if_pos (lt_of_not_ge h),rn,T.zero_add]
    | .ofNat (_+1) | .negSucc (_+1) => rfl
  · intro T d ht h
    have H := (traceIff _ _ _ _).mp h 1
    let p : LinMap (p2C2 T) (regModule T) :=
      ⟨fun x => x.val (-1) (-1),fun _ _ => rfl,fun _ _ => rfl⟩
    have ha (u : (p2C1 T).carrier) : p.toFun ((p2Diff1 T).toFun u) = T.zero := by
      change T.add (u.1.val (-1) (-1))
        (T.add (T.neg (u.2.1.val (-1) (-1))) (u.2.2.val (-1) (-1))) = _
      rw [u.1.property (-1) (-1) (by decide),u.2.1.property (-1) (-1) (by decide),
        u.2.2.property (-1) (-1) (by decide),rn,T.zero_add,T.zero_add]
    obtain ⟨q,hq⟩ := H.1 p ha (fun _ => rfl)
    exact ht ((hq ⟨fun _ _ => T.one,fun _ _ e => (e trivial).elim⟩).symm.trans (mz q))
