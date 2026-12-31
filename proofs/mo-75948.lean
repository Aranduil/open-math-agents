import OMAStatements.S_mo_75948
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
-- Proof (proverW67): `CRing` is turned into a Mathlib `CommRing`, so every part is a `ring` /
-- `grind` identity after unfolding; the Hecke relation `T_l f = a_l f` is used
-- pointwise (`f (l n) + c_l (V_l f) n = a_l f n`), and the Euler factor identity peels the last
-- three terms off the Cauchy product.

namespace OMA.MO75948W67
open OMA.S_mo_75948

theorem mul_zero' (C : CRing) (a : C.R) : C.mul a C.zero = C.zero := by
  have h := congrArg (C.add (C.neg (C.mul a C.zero))) (C.left_distrib a C.zero C.zero)
  rwa [C.zero_add, ← C.add_assoc, C.add_left_neg, C.zero_add, eq_comm] at h

instance (C : CRing) : Zero C.R := ⟨C.zero⟩
instance (C : CRing) : Add C.R := ⟨C.add⟩
instance (C : CRing) : Neg C.R := ⟨C.neg⟩

instance (C : CRing) : CommRing C.R where
  one := C.one
  mul := C.mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero a := (C.add_comm _ _).trans (C.zero_add a)
  add_comm := C.add_comm
  neg_add_cancel := C.add_left_neg
  mul_assoc := C.mul_assoc
  one_mul := C.one_mul
  mul_one a := (C.mul_comm _ _).trans (C.one_mul a)
  left_distrib := C.left_distrib
  right_distrib a b c := (C.mul_comm _ _).trans <| (C.left_distrib c a b).trans <|
    congrArg₂ C.add (C.mul_comm c a) (C.mul_comm c b)
  zero_mul a := (C.mul_comm _ _).trans (mul_zero' C a)
  mul_zero := mul_zero' C
  mul_comm := C.mul_comm

section
variable {C : CRing}

@[simp] theorem add_def (a b : C.R) : C.add a b = a + b := rfl
@[simp] theorem mul_def (a b : C.R) : C.mul a b = a * b := rfl
@[simp] theorem neg_def (a : C.R) : C.neg a = -a := rfl
@[simp] theorem zero_def : C.zero = (0 : C.R) := rfl
@[simp] theorem one_def : C.one = (1 : C.R) := rfl

theorem opV_mul {l : ℕ} (hl : 0 < l) (g : QExp C) (n : ℕ) : opV C l g (l * n) = g n := by
  simp [opV, hl]

theorem VV (a b : ℕ) (f : QExp C) : opV C a (opV C b f) = opV C (a * b) f := by
  funext n
  by_cases h : a ∣ n
  · simp [opV, h, Nat.dvd_div_iff_mul_dvd h, Nat.div_div_eq_div_mul]
  · simp [opV, h, mt (dvd_trans (dvd_mul_right a b)) h]

theorem TV (p l : ℕ) (cp : C.R) (f : QExp C) (hpl : Nat.gcd p l = 1) :
    opT C p cp (opV C l f) = opV C l (opT C p cp f) := by
  funext n
  have h : l ∣ p * n ↔ l ∣ n :=
    ⟨Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hpl), (Dvd.dvd.mul_left · p)⟩
  show opV C l f (p * n) + cp * opV C p (opV C l f) n = opV C l (opT C p cp f) n
  rw [VV, mul_comm p l, ← VV]
  simp [opV, opT, opU, qAdd, qSmul, h]
  split_ifs <;> simp [*, Nat.mul_div_assoc]

theorem go_eq (F G : QExp C) (n : ℕ) :
    ∀ k, fpsMul.go C F G n k = ∑ i ∈ Finset.range (k + 1), F i * G (n - i)
  | 0 => (Finset.sum_range_one fun i => F i * G (n - i)).symm
  | k + 1 => by
    rw [Finset.sum_range_succ, ← go_eq F G n k]
    rfl

end

end OMA.MO75948W67

open OMA.S_mo_75948 OMA.MO75948W67 in
theorem OMA.solution : type_of% @OMA.S_mo_75948.main := by
  intro C
  refine ⟨fun l f hl => funext (opV_mul hl f), fun p l cp f _ _ => TV p l cp f,
    fun l al cl f hl h1 hT => ⟨fun c1 c2 hc => ?_, fun p ap cp _ hpl hTp c1 c2 => funext fun n => ?_,
      fun c1 c2 => funext fun n => ?_, fun c1 c2 => funext fun n => ?_⟩,
    fun l al cl a b f hl hT hs hp => ⟨funext fun n => ?_, funext fun n => ?_⟩,
    fun l al cl f hl h1 hT => ?_, fun al cl => ⟨?_, ?_, fun X => ?_, fun T => ?_, fun _ _ _ _ => ?_,
      fun P htr hdet => ⟨fun X => ?_, fun T => ?_, fun v => ⟨?_, fun s hs => ?_⟩⟩⟩⟩
  · have e1 := congrFun hc 1
    have e2 := congrFun hc l
    simp [oldformComb, qAdd, qSmul, qZero, opV, h1, show l ≠ 1 by omega, show 0 < l by omega]
      at e1 e2 ⊢
    grind
  · have e1 := congrFun hTp n
    have e2 := congrFun (TV p l cp f hpl) n
    rw [hTp] at e2
    simp [opT, opU, opV, oldformComb, qAdd, qSmul] at e1 e2 ⊢
    grind
  iterate 4
    have h0 : 0 < l := by omega
    have e := congrFun hT n
    have e' := congrFun hT (l * n)
    simp [opT, opU, opV_mul h0, oldformComb, qAdd, qSmul, qZero, matVec, heckeMat] at *
    grind
  · have hrec : ∀ m, f (l ^ (m + 2)) = al * f (l ^ (m + 1)) - cl * f (l ^ m) := fun m => by
      have h := congrFun hT (l ^ (m + 1))
      simp [pow_succ', opV_mul (show 0 < l by omega), opT, opU, qAdd, qSmul] at h ⊢
      grind
    have hf1 : f l = al := by
      simpa [opT, opU, opV, qAdd, qSmul, h1, show l ≠ 1 by omega] using congrFun hT 1
    refine ⟨h1, by simpa using hf1, hrec, funext fun n => (go_eq _ _ n n).trans ?_⟩
    match n with
    | 0 | 1 => simp [Finset.sum_range_succ, localLSeries, eulerFactor, fpsOne, h1, hf1]
    | m + 2 =>
      simp only [Finset.sum_range_succ]
      rw [Finset.sum_eq_zero fun i hi => ?_]
      · simp [localLSeries, eulerFactor, fpsOne, hrec]
        ring
      · simp at hi
        unfold eulerFactor
        split <;> first | omega | simp
  all_goals simp [matTr, matDet, matAdd, matSmul, matOne, matMul, matZero, matVec, matAdj,
    cyclicMat, heckeMat, charPoly, recipCharPoly, crSub] at *
  all_goals grind
