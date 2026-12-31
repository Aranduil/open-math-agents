import OMAStatements.S_mo_71386
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_71386
namespace OMA.X113w2B

theorem part1 (C : SmallCat) (T : TerminalObj C) (N1 N2 : LawvereNNO C T) :
    Nonempty (NNOIso C T N1 N2) ∧ ∀ (f g : NNOMor C T N1 N2), f.hom = g.hom := by
  have uniq : ∀ (M1 M2 : LawvereNNO C T) (f : NNOMor C T M1 M2),
      f.hom = M1.iter M2.zero M2.succ := fun M1 M2 f =>
    M1.iter_uniq _ _ _ f.map_zero f.map_succ
  let mk : ∀ (M1 M2 : LawvereNNO C T), NNOMor C T M1 M2 := fun M1 M2 =>
    { hom := M1.iter M2.zero M2.succ
      map_zero := M1.iter_zero _ _
      map_succ := M1.iter_succ _ _ }
  have selfid : ∀ (M : LawvereNNO C T) (h : C.Hom M.obj M.obj), C.comp h M.zero = M.zero →
      C.comp h M.succ = C.comp M.succ h → h = C.id M.obj := by
    intro M h h0 hs
    rw [M.iter_uniq M.zero M.succ h h0 hs,
      M.iter_uniq M.zero M.succ (C.id M.obj) (C.id_comp _) (by rw [C.id_comp, C.comp_id])]
  have compmor : ∀ (M1 M2 : LawvereNNO C T),
      C.comp (mk M2 M1).hom (mk M1 M2).hom = C.id M1.obj := by
    intro M1 M2
    apply selfid
    · rw [C.comp_assoc, (mk M1 M2).map_zero, (mk M2 M1).map_zero]
    · rw [C.comp_assoc, (mk M1 M2).map_succ, ← C.comp_assoc, (mk M2 M1).map_succ, C.comp_assoc]
  refine ⟨⟨⟨mk N1 N2, mk N2 N1, compmor N1 N2, compmor N2 N1⟩⟩, fun f g => ?_⟩
  rw [uniq _ _ f, uniq _ _ g]

end OMA.X113w2B
namespace OMA.X113w2B

theorem pair_comp (F : FinProdCat) {A B X Y : F.C.Obj} (a : F.C.Hom X A) (b : F.C.Hom X B)
    (k : F.C.Hom Y X) :
    F.C.comp ((F.prod A B).pair a b) k = (F.prod A B).pair (F.C.comp a k) (F.C.comp b k) := by
  apply (F.prod A B).pair_uniq
  · rw [← F.C.comp_assoc, (F.prod A B).fst_pair]
  · rw [← F.C.comp_assoc, (F.prod A B).snd_pair]

/-- generic recursion: r(a,0) = c, r(a, s n) = op(r(a,n), a) -/
theorem genRec (F : FinProdCat) (N : ParamNNO F) (op : F.C.Hom (F.prod N.obj N.obj).obj N.obj)
    (c : F.C.Hom F.term.obj N.obj) :
    ∃ r : F.C.Hom (F.prod N.obj N.obj).obj N.obj,
      F.C.comp r ((F.prod N.obj N.obj).pair (F.C.id N.obj)
        (F.C.comp N.zero (F.term.bang N.obj))) = F.C.comp c (F.term.bang N.obj) ∧
      F.C.comp r (prodMap F (F.C.id N.obj) N.succ) =
        F.C.comp op ((F.prod N.obj N.obj).pair r (F.prod N.obj N.obj).fst) := by
  let P := F.prod N.obj N.obj
  let g : F.C.Hom N.obj P.obj := P.pair (F.C.id N.obj) (F.C.comp c (F.term.bang N.obj))
  let f : F.C.Hom P.obj P.obj := P.pair P.fst (F.C.comp op (P.pair P.snd P.fst))
  let H := N.prec g f
  have hfst : F.C.comp P.fst H = P.fst := by
    have e1 := N.prec_uniq (F.C.id N.obj) (F.C.id N.obj) (F.C.comp P.fst H)
      (by rw [F.C.comp_assoc, N.prec_zero, P.fst_pair])
      (by rw [F.C.comp_assoc, N.prec_succ, ← F.C.comp_assoc, P.fst_pair, F.C.id_comp])
    have e2 := N.prec_uniq (F.C.id N.obj) (F.C.id N.obj) P.fst
      (by rw [P.fst_pair])
      (by rw [prodMap, P.fst_pair, F.C.id_comp])
    rw [e1, e2]
  refine ⟨F.C.comp P.snd H, ?_, ?_⟩
  · rw [F.C.comp_assoc, N.prec_zero, P.snd_pair]
  · rw [F.C.comp_assoc, N.prec_succ, ← F.C.comp_assoc, P.snd_pair, F.C.comp_assoc,
      pair_comp, hfst]

theorem part2 (F : FinProdCat) (N : ParamNNO F) :
    ∃ (A : InternalArith F N.obj N.zero N.succ),
        Nonempty (InternalExp F N.obj N.zero N.succ A) := by
  let P := F.prod N.obj N.obj
  let add := N.prec (A := N.obj) (F.C.id N.obj) N.succ
  obtain ⟨mul, hm0, hms⟩ := genRec F N add N.zero
  let A : InternalArith F N.obj N.zero N.succ :=
    { add := add, mul := mul
      add_zero := N.prec_zero _ _
      add_succ := N.prec_succ _ _
      mul_zero := hm0
      mul_succ := hms }
  obtain ⟨ex, he0, hes⟩ := genRec F N mul (F.C.comp N.succ N.zero)
  exact ⟨A, ⟨⟨ex, he0, hes⟩⟩⟩

end OMA.X113w2B
namespace OMA.X113w2B

def qsucc : Option Nat → Option Nat
  | none => none
  | some n => some (n + 1)

def qadd : Option Nat → Option Nat → Option Nat
  | _, none => none
  | none, some _ => none
  | some a, some b => some (a + b)

def qmul : Option Nat → Option Nat → Option Nat
  | _, some 0 => some 0
  | _, none => none
  | none, some (_ + 1) => none
  | some a, some b => some (a * b)

def qModel : RobinsonQModel where
  Carrier := Option Nat
  zero := some 0
  succ := qsucc
  add := qadd
  mul := qmul
  q1 x := by cases x <;> simp [qsucc]
  q2 x y := by cases x <;> cases y <;> simp [qsucc]
  q3 x := by
    intro hx
    rcases x with _ | _ | n
    · exact ⟨none, rfl⟩
    · exact absurd rfl hx
    · exact ⟨some n, rfl⟩
  q4 x := by cases x <;> rfl
  q5 x y := by rcases x with _ | a <;> rcases y with _ | b <;> rfl
  q6 x := by cases x <;> rfl
  q7 x y := by
    rcases x with _ | a <;> rcases y with _ | _ | b <;> simp [qmul, qadd, qsucc] <;> ring

theorem part3 : ∃ (M : RobinsonQModel),
      (¬ ∃ f : M.Carrier → Nat, ∀ x, f (M.succ x) = f x + 1) ∧
      (∃ x : M.Carrier, M.mul M.zero x ≠ M.zero) ∧
      Nonempty (CommSemiringCut M) := by
  refine ⟨qModel, ?_, ⟨none, by simp [qModel, qmul]⟩, ⟨?_⟩⟩
  · rintro ⟨f, hf⟩
    have := hf none
    simp [qModel, qsucc] at this
  · exact
    { mem := fun x => x ≠ none
      mem_zero := by simp [qModel]
      mem_succ := by rintro (_ | x) h <;> simp_all [qModel, qsucc]
      mem_add := by rintro (_ | x) (_ | y) h1 h2 <;> simp_all [qModel, qadd]
      mem_mul := by
        rintro (_ | x) (_ | _ | y) h1 h2 <;> simp_all [qModel, qmul]
      add_comm := by
        rintro (_ | x) (_ | y) h1 h2 <;> simp_all [qModel, qadd, Nat.add_comm]
      add_assoc := by
        rintro (_ | x) (_ | y) (_ | z) h1 h2 h3 <;> simp_all [qModel, qadd, Nat.add_assoc]
      zero_add := by rintro (_ | x) h <;> simp_all [qModel, qadd]
      mul_comm := by
        rintro (_ | _ | x) (_ | _ | y) h1 h2 <;> simp_all [qModel, qmul, Nat.mul_comm]
      mul_assoc := by
        rintro (_ | _ | x) (_ | _ | y) (_ | _ | z) h1 h2 h3 <;>
          simp_all [qModel, qmul, Nat.mul_assoc]
      zero_mul := by rintro (_ | _ | x) h <;> simp_all [qModel, qmul]
      left_distrib := by
        rintro (_ | _ | x) (_ | _ | y) (_ | _ | z) h1 h2 h3 <;>
          simp_all [qModel, qmul, qadd, Nat.left_distrib] <;> ring }

end OMA.X113w2B
namespace OMA.X113w2B

def finCat : SmallCat where
  Obj := Nat
  Hom m n := Fin m → Fin n
  id _ := fun x => x
  comp g f := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def finProd (A B : Nat) : BinProd finCat A B where
  obj := A * B
  fst := fun x => (finProdFinEquiv.symm x).1
  snd := fun x => (finProdFinEquiv.symm x).2
  pair f g := fun x => finProdFinEquiv (f x, g x)
  fst_pair f g := by funext x; simp only [finCat, Equiv.symm_apply_apply]
  snd_pair f g := by funext x; simp only [finCat, Equiv.symm_apply_apply]
  pair_uniq f g h h1 h2 := by
    funext x
    subst h1 h2
    simp only [finCat, Prod.mk.eta, Equiv.apply_symm_apply]

def finFP : FinProdCat where
  C := finCat
  term := ⟨(1 : Nat), fun _ _ => 0, fun f => funext fun x => Subsingleton.elim _ _⟩
  prod := finProd

def zz : finFP.C.Hom finFP.term.obj (2 : Nat) := fun _ => (0 : Fin 2)
def ss : finFP.C.Hom (2 : Nat) (2 : Nat) := fun x => (x + 1 : Fin 2)

def enc (a b : Fin 2) : Fin (2 * 2) := finProdFinEquiv (a, b)

theorem eval_pair {A B X : Nat} (f : finFP.C.Hom X A) (g : finFP.C.Hom X B) (x : Fin X) :
    (finFP.prod A B).pair f g x = finProdFinEquiv (f x, g x) := rfl

theorem eval_comp {A B X : Nat} (f : finFP.C.Hom B A) (g : finFP.C.Hom X B) (x : Fin X) :
    finFP.C.comp f g x = f (g x) := rfl

def arith : InternalArith finFP (2 : Nat) zz ss where
  add := fun x => (finProdFinEquiv.symm x).1 + (finProdFinEquiv.symm x).2
  mul := fun x => (finProdFinEquiv.symm x).1 * (finProdFinEquiv.symm x).2
  add_zero := by funext x; change Fin 2 at x; fin_cases x <;> rfl
  add_succ := by funext x; change Fin 4 at x; fin_cases x <;> rfl
  mul_zero := by funext x; change Fin 2 at x; fin_cases x <;> rfl
  mul_succ := by funext x; change Fin 4 at x; fin_cases x <;> rfl

theorem noExp : ¬ Nonempty (InternalExp finFP (2 : Nat) zz ss arith) := by
  rintro ⟨E⟩
  have h0 := congrFun E.exp_zero (0 : Fin 2)
  have h1 := congrFun E.exp_succ (0 : Fin 4)
  have h2 := congrFun E.exp_succ (1 : Fin 4)
  generalize E.exp = e at h0 h1 h2
  revert e
  show ∀ e : Fin 4 → Fin 2, _
  decide

theorem noPNNO : ¬ ∃ (P : ParamNNO finFP) (hN : P.obj = (2 : Nat)),
    (hN ▸ P.zero) = zz ∧ (hN ▸ P.succ) = ss := by
  rintro ⟨⟨obj, zero, succ, prec, prec_zero, prec_succ, _⟩, hN, hz, hs⟩
  dsimp only at hN
  subst hN
  dsimp only at hz hs
  subst hz hs
  have h0 := congrFun (prec_zero (A := (1 : Nat)) (X := (3 : Nat)) (fun _ => (0 : Fin 3))
    (fun x => x + 1)) (0 : Fin 1)
  have h1 := congrFun (prec_succ (A := (1 : Nat)) (X := (3 : Nat)) (fun _ => (0 : Fin 3))
    (fun x => x + 1)) (0 : Fin 2)
  have h2 := congrFun (prec_succ (A := (1 : Nat)) (X := (3 : Nat)) (fun _ => (0 : Fin 3))
    (fun x => x + 1)) (1 : Fin 2)
  generalize prec (A := (1 : Nat)) (X := (3 : Nat)) (fun _ => (0 : Fin 3)) (fun x => x + 1) = h
    at h0 h1 h2
  revert h
  show ∀ h : Fin 2 → Fin 3, _
  decide

end OMA.X113w2B
namespace OMA.X113w2B

theorem vecSum_succ {m : Nat} (v : Fin (m + 1) → Nat) :
    vecSum v = vecSum (fun i : Fin m => v (Fin.castAdd 1 i)) + v (Fin.natAdd m 0) := by
  unfold vecSum
  rw [Fin.foldl_succ_last]
  rfl

theorem vecSum_one (v : Fin 1 → Nat) : vecSum v = v 0 := by
  unfold vecSum
  simp [Fin.foldl_succ]

theorem addCases_eta {m : Nat} (v : Fin (m + 1) → Nat) :
    Fin.addCases (fun i : Fin m => v (Fin.castAdd 1 i)) (fun _ : Fin 1 => v (Fin.natAdd m 0)) = v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · rw [Fin.addCases_right, Subsingleton.elim j 0]

def recF {m : Nat} (g : PolyHom m 1) (f : PolyHom (m + 1) 1) (a : Fin m → Nat) : Nat → Nat
  | 0 => g.fn a 0
  | y + 1 => f.fn (Fin.addCases a (fun _ => recF g f a y)) 0

theorem recF_bound {m : Nat} (g : PolyHom m 1) (f : PolyHom (m + 1) 1) (C d : Nat)
    (hf : ∀ (a : Fin m → Nat) (y : Nat),
      f.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩ ≤ y + C * (vecSum a + 1) ^ d)
    (a : Fin m → Nat) (y : Nat) :
    recF g f a y ≤ g.fn a 0 + y * (C * (vecSum a + 1) ^ d) := by
  induction y with
  | zero => simp [recF]
  | succ y ih =>
    have := hf a (recF g f a y)
    simp only [recF]
    calc _ ≤ recF g f a y + C * (vecSum a + 1) ^ d := this
      _ ≤ _ := by nlinarith

theorem part5 (m : Nat) (g : PolyHom m 1) (f : PolyHom (m + 1) 1) (hfb : AdditiveBoundedStep m f) :
      ∃ (h : PolyHom (m + 1) 1),
        (∀ a : Fin m → Nat,
          h.fn (Fin.addCases a (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
            g.fn a ⟨0, Nat.zero_lt_one⟩) ∧
        (∀ (a : Fin m → Nat) (y : Nat),
          h.fn (Fin.addCases a (fun _ => y + 1)) ⟨0, Nat.zero_lt_one⟩ =
            f.fn (Fin.addCases a (fun _ =>
              h.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩))
              ⟨0, Nat.zero_lt_one⟩) ∧
        (∀ (h' : PolyHom (m + 1) 1),
          (∀ a : Fin m → Nat,
            h'.fn (Fin.addCases a (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
              g.fn a ⟨0, Nat.zero_lt_one⟩) →
          (∀ (a : Fin m → Nat) (y : Nat),
            h'.fn (Fin.addCases a (fun _ => y + 1)) ⟨0, Nat.zero_lt_one⟩ =
              f.fn (Fin.addCases a (fun _ =>
                h'.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩))
                ⟨0, Nat.zero_lt_one⟩) →
          h'.fn = h.fn) := by
  obtain ⟨Cf, df, hf⟩ := hfb
  obtain ⟨Cg, dg, hg⟩ := g.polyBound
  let hfn : (Fin (m + 1) → Nat) → (Fin 1 → Nat) := fun v _ =>
    recF g f (fun i : Fin m => v (Fin.castAdd 1 i)) (v (Fin.natAdd m 0))
  have hev : ∀ (a : Fin m → Nat) (y : Nat), hfn (Fin.addCases a (fun _ => y)) 0 = recF g f a y := by
    intro a y
    simp [hfn]
  let h : PolyHom (m + 1) 1 :=
    { fn := hfn
      polyBound := by
        refine ⟨Cg + Cf, dg + df + 1, fun v => ?_⟩
        rw [vecSum_one, vecSum_succ v]
        set a := fun i : Fin m => v (Fin.castAdd 1 i)
        set y := v (Fin.natAdd m 0)
        have e1 : hfn v 0 = recF g f a y := rfl
        rw [e1]
        have b1 := recF_bound g f Cf df hf a y
        have b2 := hg a
        rw [vecSum_one] at b2
        set S := vecSum a
        have p1 : (S + 1) ^ dg ≤ (S + y + 1) ^ (dg + df + 1) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have p2 : y * (S + 1) ^ df ≤ (S + y + 1) ^ (dg + df + 1) := by
          calc y * (S + 1) ^ df ≤ (S + y + 1) * (S + y + 1) ^ df :=
                Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
            _ = (S + y + 1) ^ (df + 1) := by ring
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
        calc recF g f a y ≤ g.fn a 0 + y * (Cf * (S + 1) ^ df) := b1
          _ ≤ Cg * (S + 1) ^ dg + Cf * (y * (S + 1) ^ df) := by
                have : y * (Cf * (S + 1) ^ df) = Cf * (y * (S + 1) ^ df) := by ring
                omega
          _ ≤ Cg * (S + y + 1) ^ (dg + df + 1) + Cf * (S + y + 1) ^ (dg + df + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ p1) (Nat.mul_le_mul_left _ p2)
          _ = _ := by ring }
  refine ⟨h, fun a => hev a 0, fun a y => ?_, fun h' h0 hs => ?_⟩
  · show hfn _ 0 = f.fn (Fin.addCases a (fun _ => hfn _ 0)) 0
    rw [hev, hev]
    rfl
  · funext v j
    rw [Subsingleton.elim j 0, ← addCases_eta v]
    show _ = hfn _ 0
    rw [hev]
    generalize v (Fin.natAdd m 0) = y
    induction y with
    | zero => exact h0 _
    | succ y ih =>
      refine (hs _ y).trans ?_
      have ih' : h'.fn (Fin.addCases (fun i => v (Fin.castAdd 1 i)) (fun _ => y))
          ⟨0, Nat.zero_lt_one⟩ = recF g f (fun i => v (Fin.castAdd 1 i)) y := ih
      rw [ih']
      rfl

end OMA.X113w2B

theorem OMA.solution : type_of% @OMA.S_mo_71386.main :=
  ⟨OMA.X113w2B.part1, OMA.X113w2B.part2, OMA.X113w2B.part3,
    ⟨OMA.X113w2B.finFP, (2 : Nat), OMA.X113w2B.zz, OMA.X113w2B.ss, OMA.X113w2B.arith,
      fun h => absurd (congrFun h (0 : Fin 1)) (by decide), OMA.X113w2B.noExp, OMA.X113w2B.noPNNO⟩,
    OMA.X113w2B.part5⟩
