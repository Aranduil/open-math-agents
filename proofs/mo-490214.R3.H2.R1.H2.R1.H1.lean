import OMAReductions.R_mo_490214_R3_H2_R1_H2_R1
import Mathlib

open Polynomial
open OMA.S_mo_490214 (faulhaber)

namespace OMA.R_mo_490214_R3_H2_R1_Sol

private noncomputable def U : ℚ[X] := X * (X + 1)

private lemma formula (n : ℕ) (p : ℚ[X]) (h : p.eval 0 = 0)
    (d : ∀ x : ℚ, p.eval (x + 1) = p.eval x + (x + 1)^n) :
    faulhaber n = p := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨i, rfl⟩
  change (faulhaber n).eval (i : ℚ) = p.eval (i : ℚ)
  induction i with
  | zero => simp [faulhaber, eval_comp, h]
  | succ i ih =>
    rw [Nat.cast_succ, d, ← ih]
    simp only [faulhaber, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    rw [add_comm ((i : ℚ) + 1) 1, bernoulli_eval_one_add, Nat.add_sub_cancel]
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring

private lemma two : faulhaber 2 = C (1/6) * (2*X+1) * U := by
  apply formula
  · norm_num [U]
  · intro x
    norm_num [U]; ring

/-! ## Computable Rabin irreducibility over ZMod p and Gauss lift -/

private noncomputable def toPolyR {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: as => C a + X * toPolyR as

private lemma toPolyR_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (l : List R) :
    (toPolyR l).map φ = toPolyR (l.map φ) := by
  induction l with
  | nil => simp [toPolyR]
  | cons a as ih =>
    simp only [toPolyR, List.map_cons, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, ih]

private lemma coeff_toPolyR {R : Type*} [Semiring R] (l : List R) (i : ℕ) :
    (toPolyR l).coeff i = if h : i < l.length then l[i] else 0 := by
  induction l generalizing i with
  | nil => simp [toPolyR]
  | cons a as ih =>
    cases i with
    | zero => simp [toPolyR]
    | succ i => simp [toPolyR, ih]

private lemma dvd_toPolyZ_coeffs {r : ℤ} {l : List ℤ} (h : C r ∣ toPolyR l) :
    ∀ x ∈ l, r ∣ x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨q, hq⟩ := h
  have hc := congrArg (fun p : ℤ[X] => p.coeff i) hq
  rw [coeff_toPolyR, dif_pos hi, coeff_C_mul] at hc
  exact ⟨q.coeff i, hc⟩

private def gcdList : List ℤ → ℤ
  | [] => 0
  | x :: xs => (Int.gcd x (gcdList xs) : ℤ)

private lemma dvd_gcdList (r : ℤ) (l : List ℤ) (h : ∀ x ∈ l, r ∣ x) : r ∣ gcdList l := by
  induction l with
  | nil => simp [gcdList]
  | cons a as ih =>
    simp only [gcdList]
    exact Int.dvd_coe_gcd (h a (List.mem_cons_self)) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma natDegree_toPolyR {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (l : List R) (hne : l ≠ []) (hlast : l.getLast hne ≠ 0) :
    toPolyR l ≠ 0 ∧ (toPolyR l).natDegree = l.length - 1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp [toPolyR, hlast]
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hlast' : (b :: bs).getLast hne' ≠ 0 := by
        simpa [List.getLast_cons hne'] using hlast
      obtain ⟨hnz, hdeg⟩ := ih hne' hlast'
      have hx : X * toPolyR (b :: bs) ≠ 0 := mul_ne_zero X_ne_zero hnz
      have hdx : (X * toPolyR (b :: bs)).natDegree = (toPolyR (b :: bs)).natDegree + 1 :=
        natDegree_X_mul hnz
      have hlt : (C a : R[X]).natDegree < (X * toPolyR (b :: bs)).natDegree := by
        rw [natDegree_C, hdx]; omega
      have hsum_nz : C a + X * toPolyR (b :: bs) ≠ 0 := by
        intro heq
        have := congrArg natDegree heq
        rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_zero, hdx] at this
        omega
      refine ⟨hsum_nz, ?_⟩
      change (C a + X * toPolyR (b :: bs)).natDegree = _
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, hdx, hdeg]
      simp

private def pLast {p : ℕ} : List (ZMod p) → ZMod p
  | [] => 0
  | [x] => x
  | _ :: x :: xs => pLast (x :: xs)

private lemma pLast_eq_getLast {p : ℕ} (l : List (ZMod p)) (hl : l ≠ []) :
    pLast l = l.getLast hl := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => simp [pLast]
    | cons b bs => simpa [pLast, List.getLast_cons (List.cons_ne_nil b bs)] using ih (List.cons_ne_nil b bs)

private def pTrim {p : ℕ} : List (ZMod p) → List (ZMod p)
  | [] => []
  | a :: as =>
    let r := pTrim as
    if r.isEmpty && a == 0 then [] else a :: r

private lemma toPolyR_pTrim {p : ℕ} (l : List (ZMod p)) :
    toPolyR (pTrim l) = toPolyR l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [pTrim]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih
      simp [toPolyR, ← ih, h.2]
    · simp [toPolyR, ih]

private def pAdd {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], gs => gs
  | fs, [] => fs
  | f :: fs, g :: gs => (f + g) :: pAdd fs gs

private lemma toPolyR_pAdd {p : ℕ} (f g : List (ZMod p)) :
    toPolyR (pAdd f g) = toPolyR f + toPolyR g := by
  induction f generalizing g with
  | nil => cases g <;> simp [pAdd, toPolyR]
  | cons a as ih =>
    cases g with
    | nil => simp [pAdd, toPolyR]
    | cons b bs =>
      simp only [pAdd, toPolyR, ih, map_add]
      ring

private def pNeg {p : ℕ} (l : List (ZMod p)) : List (ZMod p) := l.map (- ·)

private lemma toPolyR_pNeg {p : ℕ} (l : List (ZMod p)) :
    toPolyR (pNeg l) = -toPolyR l := by
  induction l with
  | nil => simp [pNeg, toPolyR]
  | cons a as ih =>
    simp only [pNeg, List.map_cons, toPolyR, map_neg] at ih ⊢
    rw [ih]
    ring

private def pSub {p : ℕ} (f g : List (ZMod p)) : List (ZMod p) := pAdd f (pNeg g)

private lemma toPolyR_pSub {p : ℕ} (f g : List (ZMod p)) :
    toPolyR (pSub f g) = toPolyR f - toPolyR g := by
  simp only [pSub, toPolyR_pAdd, toPolyR_pNeg, sub_eq_add_neg]

private def pScale {p : ℕ} (a : ZMod p) (l : List (ZMod p)) : List (ZMod p) :=
  l.map (a * ·)

private lemma toPolyR_pScale {p : ℕ} (a : ZMod p) (l : List (ZMod p)) :
    toPolyR (pScale a l) = C a * toPolyR l := by
  induction l with
  | nil => simp [pScale, toPolyR]
  | cons b bs ih =>
    simp only [pScale, List.map_cons, toPolyR, map_mul] at ih ⊢
    rw [ih]
    ring

private def pShift {p : ℕ} (k : ℕ) (l : List (ZMod p)) : List (ZMod p) :=
  List.replicate k 0 ++ l

private lemma toPolyR_pShift {p : ℕ} (k : ℕ) (l : List (ZMod p)) :
    toPolyR (pShift k l) = X ^ k * toPolyR l := by
  induction k with
  | zero => simp [pShift]
  | succ k ih =>
    simp only [pShift, List.replicate_succ, List.cons_append, toPolyR, map_zero, zero_add] at ih ⊢
    rw [ih, pow_succ', mul_assoc]

private def pMul {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], _ => []
  | a :: as, g => pAdd (pScale a g) (0 :: pMul as g)

private lemma toPolyR_pMul {p : ℕ} (f g : List (ZMod p)) :
    toPolyR (pMul f g) = toPolyR f * toPolyR g := by
  induction f with
  | nil => simp [pMul, toPolyR]
  | cons a as ih =>
    simp only [pMul, toPolyR_pAdd, toPolyR_pScale, toPolyR, map_zero, zero_add, ih]
    ring

private def pMonicModStep {p : ℕ} (m f : List (ZMod p)) : List (ZMod p) :=
  let f' := pTrim f
  if f'.length < m.length then f'
  else
    let shift := f'.length - m.length
    let c := pLast f'
    pTrim (pSub f' (pShift shift (pScale c m)))

private lemma toPolyR_pMonicModStep {p : ℕ} (m f : List (ZMod p)) :
    ∃ q : (ZMod p)[X], toPolyR f = q * toPolyR m + toPolyR (pMonicModStep m f) := by
  simp only [pMonicModStep]
  split_ifs with h
  · exact ⟨0, by rw [toPolyR_pTrim, zero_mul, zero_add]⟩
  · refine ⟨X ^ ((pTrim f).length - m.length) * C (pLast (pTrim f)), ?_⟩
    rw [toPolyR_pTrim, toPolyR_pSub, toPolyR_pShift, toPolyR_pScale, toPolyR_pTrim]
    ring

private def pMonicModAux {p : ℕ} (m f : List (ZMod p)) : ℕ → List (ZMod p)
  | 0 => f
  | fuel + 1 =>
    let f' := pTrim f
    if f'.length < m.length then f'
    else pMonicModAux m (pMonicModStep m f') fuel

private lemma toPolyR_pMonicModAux {p : ℕ} (m f : List (ZMod p)) (fuel : ℕ) :
    ∃ q : (ZMod p)[X], toPolyR f = q * toPolyR m + toPolyR (pMonicModAux m f fuel) := by
  induction fuel generalizing f with
  | zero => exact ⟨0, by simp [pMonicModAux]⟩
  | succ fuel ih =>
    simp only [pMonicModAux]
    split_ifs with h
    · exact ⟨0, by rw [toPolyR_pTrim, zero_mul, zero_add]⟩
    · obtain ⟨q1, hq1⟩ := toPolyR_pMonicModStep m (pTrim f)
      obtain ⟨q2, hq2⟩ := ih (pMonicModStep m (pTrim f))
      refine ⟨q1 + q2, ?_⟩
      rw [toPolyR_pTrim] at hq1
      rw [hq1, hq2]
      ring

private def pPowMod {p : ℕ} (m base : List (ZMod p)) (e : ℕ) : ℕ → List (ZMod p)
  | 0 => [1]
  | fuel + 1 =>
    if e == 0 then pMonicModAux m [1] 2
    else
      let half := pPowMod m base (e / 2) fuel
      let sq := pMonicModAux m (pMul half half) (2 * m.length + 5)
      if e % 2 == 0 then sq
      else pMonicModAux m (pMul sq base) (2 * m.length + 5)

private lemma toPolyR_pPowMod {p : ℕ} (m base : List (ZMod p)) (e fuel : ℕ) (he : e < 2 ^ fuel) :
    ∃ q : (ZMod p)[X], (toPolyR base) ^ e = q * toPolyR m + toPolyR (pPowMod m base e fuel) := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    exact ⟨0, by simp [pPowMod, toPolyR]⟩
  | succ fuel ih =>
    simp only [pPowMod]
    by_cases h0 : e = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      simpa [toPolyR] using toPolyR_pMonicModAux m [1] 2
    · have h0b : (e == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      obtain ⟨qh, hqh⟩ := ih (e / 2) hhalf_lt
      let half := pPowMod m base (e / 2) fuel
      obtain ⟨qsq, hqsq⟩ := toPolyR_pMonicModAux m (pMul half half) (2 * m.length + 5)
      have hsq_eq : (toPolyR base) ^ (2 * (e / 2)) =
          (qh * qh * toPolyR m + 2 * qh * toPolyR half + qsq) * toPolyR m +
          toPolyR (pMonicModAux m (pMul half half) (2 * m.length + 5)) := by
        rw [two_mul, pow_add, hqh]
        rw [toPolyR_pMul] at hqsq
        linear_combination hqsq
      by_cases heven : e % 2 = 0
      · have hmod : (e % 2 == 0) = true := beq_iff_eq.mpr heven
        simp only [hmod, ↓reduceIte]
        have hdiv : 2 * (e / 2) / 2 = e / 2 := by omega
        rw [show e = 2 * (e / 2) by omega, hdiv]
        exact ⟨_, hsq_eq⟩
      · have hmod : (e % 2 == 0) = false := beq_false_of_ne heven
        simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        let sq := pMonicModAux m (pMul half half) (2 * m.length + 5)
        obtain ⟨qodd, hqodd⟩ := toPolyR_pMonicModAux m (pMul sq base) (2 * m.length + 5)
        rw [toPolyR_pMul] at hqodd
        refine ⟨(qh * qh * toPolyR m + 2 * qh * toPolyR half + qsq) * toPolyR base + qodd, ?_⟩
        have hdiv : (2 * (e / 2) + 1) / 2 = e / 2 := by omega
        rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, hsq_eq, hdiv]
        dsimp only [sq, half] at hqodd ⊢
        linear_combination hqodd

private def pPseudoModStep {p : ℕ} (m f : List (ZMod p)) : List (ZMod p) :=
  let f' := pTrim f
  if f'.length < m.length then f'
  else
    let shift := f'.length - m.length
    let c := pLast f'
    let d := pLast m
    pTrim (pSub (pScale d f') (pShift shift (pScale c m)))

private lemma dvd_pPseudoModStep {p : ℕ} (m f : List (ZMod p)) (d : (ZMod p)[X])
    (hdf : d ∣ toPolyR f) (hdm : d ∣ toPolyR m) : d ∣ toPolyR (pPseudoModStep m f) := by
  simp only [pPseudoModStep]
  split_ifs with h
  · rwa [toPolyR_pTrim]
  · rw [toPolyR_pTrim, toPolyR_pSub, toPolyR_pShift, toPolyR_pScale, toPolyR_pScale, toPolyR_pTrim]
    exact dvd_sub (dvd_mul_of_dvd_right hdf _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdm _) _)

private def pPseudoModAux {p : ℕ} (m f : List (ZMod p)) : ℕ → List (ZMod p)
  | 0 => f
  | fuel + 1 =>
    let f' := pTrim f
    if f'.length < m.length then f'
    else pPseudoModAux m (pPseudoModStep m f') fuel

private lemma dvd_pPseudoModAux {p : ℕ} (m f : List (ZMod p)) (fuel : ℕ) (d : (ZMod p)[X])
    (hdf : d ∣ toPolyR f) (hdm : d ∣ toPolyR m) : d ∣ toPolyR (pPseudoModAux m f fuel) := by
  induction fuel generalizing f with
  | zero => exact hdf
  | succ fuel ih =>
    simp only [pPseudoModAux]
    split_ifs with h
    · rwa [toPolyR_pTrim]
    · apply ih
      apply dvd_pPseudoModStep
      · rwa [toPolyR_pTrim]
      · exact hdm

private def pGcdAux {p : ℕ} : List (ZMod p) → List (ZMod p) → ℕ → List (ZMod p)
  | f, _, 0 => pTrim f
  | f, g, fuel + 1 =>
    let g' := pTrim g
    if g'.isEmpty then pTrim f
    else pGcdAux g' (pPseudoModAux g' f (f.length + 1)) fuel

private lemma dvd_pGcdAux {p : ℕ} (f g : List (ZMod p)) (fuel : ℕ) (d : (ZMod p)[X])
    (hdf : d ∣ toPolyR f) (hdg : d ∣ toPolyR g) : d ∣ toPolyR (pGcdAux f g fuel) := by
  induction fuel generalizing f g with
  | zero => rwa [pGcdAux, toPolyR_pTrim]
  | succ fuel ih =>
    simp only [pGcdAux]
    split_ifs with h
    · rwa [toPolyR_pTrim]
    · apply ih
      · rwa [toPolyR_pTrim]
      · apply dvd_pPseudoModAux
        · exact hdf
        · rwa [toPolyR_pTrim]

private lemma irred_of_rabin {p : ℕ} (hp : p.Prime) (m : List (ZMod p))
    (hm_ne : m ≠ []) (hm_last : pLast m = 1) (hd2 : 2 ≤ m.length - 1)
    (hcheck : (List.range ((m.length - 1) / 2)).all (fun i =>
      let r := pSub (pPowMod m [0, 1] (p ^ (i + 1)) 30) [0, 1]
      let g := pGcdAux m r 200
      g.length == 1 && g.head! != 0) = true)
    (hpow_lt : ∀ i ∈ List.range ((m.length - 1) / 2), p ^ (i + 1) < 2 ^ 30) :
    Irreducible (toPolyR m) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm_gl : m.getLast hm_ne ≠ 0 := by
    rw [← pLast_eq_getLast m hm_ne, hm_last]
    exact one_ne_zero
  obtain ⟨hm_nz, hm_deg⟩ := natDegree_toPolyR m hm_ne hm_gl
  have hm_not_unit : ¬ IsUnit (toPolyR m) := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine (irreducible_iff).mpr ⟨hm_not_unit, fun A B hAB => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hAnu, hBnu⟩ := hboth
  have hAnz : A ≠ 0 := fun h => by simp [h] at hAB; exact hm_nz hAB
  have hBnz : B ≠ 0 := fun h => by simp [h] at hAB; exact hm_nz hAB
  have hAdeg : 0 < A.natDegree := by
    by_contra h0
    have ha0 : A.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at hAnu hAnz
    apply hAnu
    refine isUnit_C.mpr (Ne.isUnit ?_)
    intro h; apply hAnz; simp [h]
  have hBdeg : 0 < B.natDegree := by
    by_contra h0
    have hb0 : B.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hBnu hBnz
    apply hBnu
    refine isUnit_C.mpr (Ne.isUnit ?_)
    intro h; apply hBnz; simp [h]
  have hdeg_sum : A.natDegree + B.natDegree = (toPolyR m).natDegree := by
    rw [hAB, natDegree_mul hAnz hBnz]
  have hex : ∃ F : (ZMod p)[X], F ∣ toPolyR m ∧ 0 < F.natDegree ∧ F.natDegree ≤ (m.length - 1) / 2 := by
    rcases le_total A.natDegree B.natDegree with hle | hle
    · exact ⟨A, ⟨B, hAB⟩, hAdeg, by omega⟩
    · exact ⟨B, ⟨A, by rw [mul_comm, hAB]⟩, hBdeg, by omega⟩
  obtain ⟨F, hFm, hFpos, hFdeg⟩ := hex
  have hFnu : ¬ IsUnit F := fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hFnz : F ≠ 0 := fun h => by simp [h] at hFm; exact hm_nz hFm
  obtain ⟨Q, hQirred, hQF⟩ := WfDvdMonoid.exists_irreducible_factor hFnu hFnz
  have hQm : Q ∣ toPolyR m := hQF.trans hFm
  have hQdeg_le : Q.natDegree ≤ (m.length - 1) / 2 :=
    (Polynomial.natDegree_le_of_dvd hQF hFnz).trans hFdeg
  have hQpos : 0 < Q.natDegree := by
    by_contra h0
    have hq0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq0] at hQirred
    exact hQirred.not_isUnit (isUnit_C.mpr (Ne.isUnit fun h => hQirred.ne_zero (by simp [h])))
  set k := Q.natDegree
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hQpos
  have hk_mem : k - 1 ∈ List.range ((m.length - 1) / 2) := List.mem_range.mpr (by omega)
  have hchk := List.all_eq_true.mp hcheck (k - 1) hk_mem
  rw [hk_eq] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hchk
  let : Fact (Irreducible Q) := ⟨hQirred⟩
  have hfin : Module.Finite (ZMod p) (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQirred.ne_zero).finite
  have hfin_set : Finite (AdjoinRoot Q) := Module.finite_of_finite (ZMod p)
  let : Fintype (AdjoinRoot Q) := Fintype.ofFinite (AdjoinRoot Q)
  have hcard : Fintype.card (AdjoinRoot Q) = p ^ k := by
    rw [@Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
      (AdjoinRoot.powerBasis hQirred.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hpow := FiniteField.pow_card (AdjoinRoot.root Q)
  rw [hcard] at hpow
  have hmk : AdjoinRoot.mk Q (X ^ (p ^ k) - X) = 0 := by
    rw [map_sub, map_pow, AdjoinRoot.mk_X, hpow, sub_self]
  have hQdvdX : Q ∣ X ^ (p ^ k) - X := AdjoinRoot.mk_eq_zero.mp hmk
  have hXeq : (X : (ZMod p)[X]) = toPolyR [0, 1] := by simp [toPolyR]
  have hpow_lt_k : p ^ k < 2 ^ 30 := hk_eq ▸ hpow_lt (k - 1) hk_mem
  obtain ⟨qq, hqq⟩ := toPolyR_pPowMod m [0, 1] (p ^ k) 30 hpow_lt_k
  rw [← hXeq] at hqq
  have hQrem : Q ∣ toPolyR (pSub (pPowMod m [0, 1] (p ^ k) 30) [0, 1]) := by
    rw [toPolyR_pSub, ← hXeq]
    have h1 : toPolyR (pPowMod m [0, 1] (p ^ k) 30) - X =
        (X ^ (p ^ k) - X) - qq * toPolyR m := by
      linear_combination -hqq
    rw [h1]
    exact dvd_sub hQdvdX (dvd_mul_of_dvd_right hQm _)
  let g := pGcdAux m (pSub (pPowMod m [0, 1] (p ^ k) 30) [0, 1]) 200
  have hQg : Q ∣ toPolyR g := dvd_pGcdAux m _ 200 Q hQm hQrem
  rcases hgl : g with _ | ⟨c, gs⟩
  · simp [g, hgl] at hchk
  · cases gs with
    | nil =>
      have hc0 : c ≠ 0 := by simpa [g, hgl] using hchk.2
      have hto : toPolyR g = C c := by simp [hgl, toPolyR]
      rw [hto] at hQg
      exact hQirred.not_isUnit (isUnit_of_dvd_unit hQg (isUnit_C.mpr hc0.isUnit))
    | cons _ _ => simp [g, hgl] at hchk

private lemma irredQ_of_mod {p : ℕ} (hp : p.Prime) (l : List ℤ) (m : List (ZMod p))
    (hl_ne : l ≠ []) (hl_last : l.getLast hl_ne ≠ 0)
    (hm_ne : m ≠ []) (hm_last : pLast m = 1) (hd2 : 2 ≤ m.length - 1)
    (c_inv : ZMod p) (hc_inv : c_inv ≠ 0)
    (hm_eq : m = pScale c_inv (l.map Int.cast))
    (hgcd1 : gcdList l = 1 ∨ gcdList l = -1)
    (hirred_m : Irreducible (toPolyR m)) :
    Irreducible (toPolyR (l.map (Int.cast : ℤ → ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm_gl : m.getLast hm_ne ≠ 0 := by
    rw [← pLast_eq_getLast m hm_ne, hm_last]
    exact one_ne_zero
  obtain ⟨hm_nz, hm_deg⟩ := natDegree_toPolyR m hm_ne hm_gl
  have hm_len : m.length = l.length := by rw [hm_eq, pScale, List.length_map, List.length_map]
  have hto_m : toPolyR m = C c_inv * (toPolyR l).map (Int.castRingHom (ZMod p)) := by
    rw [hm_eq, toPolyR_pScale, toPolyR_map]
    rfl
  have huc : IsUnit (C c_inv : (ZMod p)[X]) := isUnit_C.mpr hc_inv.isUnit
  have hirred_f : Irreducible ((toPolyR l).map (Int.castRingHom (ZMod p))) := by
    rw [hto_m] at hirred_m
    exact (associated_unit_mul_left _ _ huc).irreducible_iff.mp hirred_m
  obtain ⟨hZ_nz, hZ_deg⟩ := natDegree_toPolyR l hl_ne hl_last
  have hf_deg : ((toPolyR l).map (Int.castRingHom (ZMod p))).natDegree = l.length - 1 := by
    have hdeg_eq : (toPolyR m).natDegree = ((toPolyR l).map (Int.castRingHom (ZMod p))).natDegree := by
      rw [hto_m, Polynomial.natDegree_C_mul hc_inv]
    omega
  have hprim : (toPolyR l : ℤ[X]).IsPrimitive := by
    intro r hr
    have hdvd := dvd_gcdList r l (dvd_toPolyZ_coeffs hr)
    rcases hgcd1 with h | h <;> rw [h] at hdvd
    · exact isUnit_of_dvd_one hdvd
    · exact isUnit_of_dvd_one (dvd_neg.mp hdvd)
  have hirredZ : Irreducible (toPolyR l : ℤ[X]) := by
    have hZ_nu : ¬ IsUnit (toPolyR l : ℤ[X]) := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    refine (irreducible_iff).mpr ⟨hZ_nu, fun A B hAB => ?_⟩
    have hAnz : A ≠ 0 := fun h => by simp [h] at hAB; exact hZ_nz hAB
    have hBnz : B ≠ 0 := fun h => by simp [h] at hAB; exact hZ_nz hAB
    have hABf := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hAB
    rw [Polynomial.map_mul] at hABf
    have hAm_nz : A.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h => by
      simp [h] at hABf; exact hirred_f.ne_zero hABf
    have hBm_nz : B.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h => by
      simp [h] at hABf; exact hirred_f.ne_zero hABf
    have hsum_deg : A.natDegree + B.natDegree =
        (A.map (Int.castRingHom (ZMod p))).natDegree +
        (B.map (Int.castRingHom (ZMod p))).natDegree := by
      rw [← natDegree_mul hAnz hBnz, ← hAB, ← natDegree_mul hAm_nz hBm_nz, ← hABf]
      omega
    have hAle := Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := A)
    have hBle := Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := B)
    rcases hirred_f.isUnit_or_isUnit hABf with hAu | hBu
    · left
      have hA0 : (A.map (Int.castRingHom (ZMod p))).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hAu
      have hAd0 : A.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hAd0] at hAB ⊢
      exact isUnit_C.mpr (hprim (A.coeff 0) ⟨B, hAB⟩)
    · right
      have hB0 : (B.map (Int.castRingHom (ZMod p))).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hBu
      have hBd0 : B.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hBd0] at hAB ⊢
      exact isUnit_C.mpr (hprim (B.coeff 0) ⟨A, by rw [mul_comm, hAB]⟩)
  have hirredQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirredZ
  rwa [toPolyR_map] at hirredQ

-- Analytic machinery from R_mo_490214_R3_H2_R1
private lemma increment {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ f b - f a = g x * (b-a) := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => h y)
  exact ⟨x,hx.1,hx.2,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp e).symm⟩

private lemma chord {f g j : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (d : ∀ x, HasDerivAt g (j x) x)
    (s : ∀ x, 0 ≤ x → x ≤ 1/2 → j x ≤ 0)
    (l : f 0 = 0) (r : f (1/2) = 0) {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2) :
    0 ≤ f x := by
  rcases a.eq_or_lt with e|a
  · rw [← e,l]
  rcases b.eq_or_lt with e|b
  · rw [e,r]
  by_contra! hn
  obtain ⟨u,hu,ux,eu⟩ := increment h a
  obtain ⟨v,xv,hv,ev⟩ := increment h b
  have gu : g u < 0 := by
    by_contra! t
    linarith [mul_nonneg t (sub_nonneg.mpr a.le)]
  have gv : 0 < g v := by
    by_contra! t
    linarith [mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr b.le)]
  obtain ⟨w,uw,wv,ew⟩ := increment d (ux.trans xv)
  linarith [mul_nonpos_of_nonpos_of_nonneg (s w (by linarith) (by linarith))
    (sub_nonneg.mpr (ux.trans xv).le)]

private lemma vanish (k : ℕ) (hk : 0 < k) :
    (Polynomial.bernoulli (2*k+1)).eval 1 = 0 := by
  rw [bernoulli_eval_one, bernoulli'_eq_zero_of_odd (Nat.odd_iff.mpr (by omega)) (by omega)]

private lemma reflect (k : ℕ) :
    (Polynomial.bernoulli (2*k+1)).comp (1-X) = -Polynomial.bernoulli (2*k+1) := by
  rw [bernoulli_comp_one_sub_X, (show Odd (2*k+1) from Nat.odd_iff.mpr (by omega)).neg_one_pow,
    neg_one_mul]

private noncomputable def H (k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^(k+1) * aeval z (Polynomial.bernoulli (2*k+1)) / ((2*k+1 : ℕ) : ℂ)

private noncomputable def V (k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^(k+1) * aeval z (Polynomial.bernoulli (2*k))

private noncomputable def M (k : ℕ) : ℝ := (2*(k : ℝ)+2)*(2*k+1)

private lemma mp (k : ℕ) : 0 < M k := by unfold M; positivity

private lemma dh (k : ℕ) (z : ℂ) : HasDerivAt (H k) (V k z) z := by
  refine (((Polynomial.hasDerivAt_aeval (Polynomial.bernoulli (2*k+1)) z).const_mul
    ((-1 : ℂ)^(k+1))).div_const ((2*k+1 : ℕ) : ℂ)).congr_deriv ?_
  rw [derivative_bernoulli, Nat.add_sub_cancel, map_mul, map_natCast]
  unfold V
  have hn : ((2*k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  field_simp

private lemma dv (k : ℕ) (z : ℂ) :
    HasDerivAt (V (k+1)) (-(M k : ℂ) * H k z) z := by
  refine ((Polynomial.hasDerivAt_aeval (Polynomial.bernoulli (2*(k+1))) z).const_mul
    ((-1 : ℂ)^(k+1+1))).congr_deriv ?_
  rw [derivative_bernoulli, show 2*(k+1)-1 = 2*k+1 by omega, map_mul, map_natCast,
    pow_succ (-1 : ℂ) (k+1)]
  unfold H M
  push_cast
  have hn : 2*(k : ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  field_simp

private lemma flip (k : ℕ) (z : ℂ) : H k (1-z) = -H k z := by
  have e := congrArg (aeval z) (reflect k)
  rw [aeval_comp, map_sub, map_one, aeval_X, map_neg] at e
  unfold H
  rw [e,mul_neg,neg_div]

private lemma ends (k : ℕ) (hk : 0 < k) : H k 0 = 0 ∧ H k (1/2) = 0 := by
  have t : H k 1 = 0 := by
    simp only [H, aeval_def, eval₂_at_one, vanish k hk, map_zero, mul_zero, zero_div]
  constructor
  · have e := flip k 0
    rw [sub_zero,t] at e
    exact neg_eq_zero.mp e.symm
  · have e := flip k (1/2)
    rw [show (1-1/2 : ℂ) = 1/2 by norm_num] at e
    linear_combination e / 2

private lemma shift (k : ℕ) (hk : 0 < k) (z : ℂ) :
    aeval z (faulhaber (2*k)) = (-1 : ℂ)^(k+1) * H k z + z^(2*k) := by
  have s := bernoulli_comp_one_add_X (2*k+1)
  rw [Nat.add_sub_cancel, nsmul_eq_mul] at s
  have hn : ((2*k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  rw [faulhaber, vanish k hk, map_zero, sub_zero, add_comm X 1, s, map_mul, aeval_C,
    map_inv₀, map_natCast, map_add, map_mul, map_natCast, map_pow, aeval_X, H,
    ← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  field_simp

private lemma base (z : ℂ) : H 1 z = z*(1/2-z)*(1-z)/3 := by
  have s := shift 1 (by decide) z
  simp only [mul_one, two, U, map_mul, map_add, aeval_X, aeval_C, map_div₀, map_one, map_ofNat] at s
  norm_num at s
  linear_combination -s

private noncomputable def q (x : ℝ) := x*(1/2-x)
private noncomputable def w (x : ℝ) := q x * (1/4 + q x) / 12
private noncomputable def dw (x : ℝ) := (1/2-2*x)*(1/4+2*q x)/12

private lemma dq (x : ℝ) : HasDerivAt q (1/2-2*x) x := by
  refine ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (1/2))).congr_deriv ?_
  ring

private lemma wD (x : ℝ) : HasDerivAt w (dw x) x := by
  refine (((dq x).mul ((dq x).const_add (1/4))).div_const 12).congr_deriv ?_
  unfold dw
  ring

private lemma wDD (x : ℝ) : HasDerivAt dw (-q x) x := by
  refine (((((hasDerivAt_id' x).const_mul 2).const_sub (1/2)).mul
    (((dq x).const_mul 2).const_add (1/4))).div_const 12).congr_deriv ?_
  unfold q
  ring

private noncomputable def c : ℕ → ℝ
  | 0 => 1
  | 1 => 1/6
  | k+2 => M (k+1) * c (k+1) / 48

private lemma stepC (k : ℕ) (hk : 0 < k) : c (k+1) = M k * c k / 48 := by
  cases k with
  | zero => omega
  | succ k => rfl

private lemma cp (k : ℕ) (hk : 0 < k) : 0 < c k := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [c]
  | succ k hk ih => rw [stepC k hk]; exact div_pos (mul_pos (mp k) ih) (by norm_num)

private lemma qpos {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2) : 0 ≤ q x :=
  mul_nonneg a (sub_nonneg.mpr b)

private lemma axis (k : ℕ) (hk : 0 < k) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → c k * q x ≤ (H k x).re := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x a b
    have e : (H 1 (x : ℂ)).re = q x * (1 - x) / 3 := by
      rw [base]
      norm_num [q, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [e, show c 1 = 1/6 by norm_num [c]]
    nlinarith [mul_nonneg (qpos a b) (sub_nonneg.mpr b)]
  | succ k hk ih =>
    let A := M k * c k
    let f := fun x : ℝ => (H (k+1) x).re - A * w x
    let g := fun x : ℝ => (V (k+1) x).re - A * dw x
    let j := fun x : ℝ => -(M k * (H k x).re) - A * (-q x)
    have df : ∀ x, HasDerivAt f (g x) x := fun x =>
      (dh (k+1) (x : ℂ)).real_of_complex.sub ((wD x).const_mul A)
    have dg' : ∀ x, HasDerivAt g (j x) x := by
      intro x
      refine ((dv k (x : ℂ)).real_of_complex.sub ((wDD x).const_mul A)).congr_deriv ?_
      simp only [j, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    have sj : ∀ x, 0 ≤ x → x ≤ 1/2 → j x ≤ 0 := by
      intro x a b
      dsimp only [j,A]
      linarith only [mul_le_mul_of_nonneg_left (ih x a b) (mp k).le]
    obtain ⟨l,r⟩ := ends (k+1) (by omega)
    have fl : f 0 = 0 := by simp [f,l,w,q]
    have fr : f (1/2) = 0 := by norm_num [f,r,w,q]
    intro x a b
    have t := chord df dg' sj fl fr a b
    have ha : 0 < A := mul_pos (mp k) (cp k hk)
    rw [stepC k hk]
    change A / 48 * q x ≤ _
    dsimp only [f,w] at t
    linarith only [t,mul_nonneg ha.le (sq_nonneg (q x))]

private lemma persist {K : ℕ} {L R D : ℝ} (hK : 3 ≤ K)
    (d : 0 ≤ D) (u : D ≤ 1) (e : D^(2*K) < c K * (L*(1/2-R)))
    (k : ℕ) (hk : K ≤ k) : D^(2*k) < c k * (L*(1/2-R)) := by
  induction k, hk using Nat.le_induction with
  | base => exact e
  | succ k hk ih =>
    have t : (3 : ℝ) ≤ k := by exact_mod_cast hK.trans hk
    have m : D^2 ≤ M k / 48 := by
      unfold M
      nlinarith [mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ (k : ℝ) by positivity)]
    rw [stepC k (by omega), Nat.mul_succ, pow_add]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (pow_nonneg d _))
    have s := mul_lt_mul_of_pos_right ih (div_pos (mp k) (show (0 : ℝ) < 48 by norm_num))
    linarith only [s]

private lemma rightPoint {K k : ℕ} {lo hi : ℝ}
    (hK : 3 ≤ K) (hk : K ≤ k)
    (hlo : 1/2 < lo) (hhi : hi < 1) (hle : lo ≤ hi)
    (e : hi^(2*K) < c K * ((1 - hi)*(1/2 - (1 - lo))))
    {x : ℝ} (ax : lo ≤ x) (bx : x ≤ hi) :
    aeval (x : ℂ) (faulhaber (2*k)) ≠ 0 := by
  have he : H k ((1-x : ℝ) : ℂ) = -H k x := by push_cast; exact flip k x
  have v := axis k (by omega) (1-x) (by linarith) (by linarith)
  rw [he, Complex.neg_re] at v
  have hv : c k * q (1 - x) ≤ |(H k (x : ℂ)).re| := v.trans (neg_le_abs _)
  have t : ‖(x : ℂ)^(2*k)‖ < ‖H k (x : ℂ)‖ := by
    rw [norm_pow, Complex.norm_of_nonneg (by linarith)]
    have hD : x ^ (2 * k) ≤ hi ^ (2 * k) := pow_le_pow_left₀ (by linarith) bx _
    have hpers := persist hK (by linarith : 0 ≤ hi) (by linarith : hi ≤ 1) e k hk
    have hq : (1 - hi) * (1 / 2 - (1 - lo)) ≤ q (1 - x) := by
      unfold q
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc x ^ (2 * k) ≤ hi ^ (2 * k) := hD
      _ < c k * ((1 - hi) * (1 / 2 - (1 - lo))) := hpers
      _ ≤ c k * q (1 - x) := mul_le_mul_of_nonneg_left hq (cp k (by omega)).le
      _ ≤ |(H k (x : ℂ)).re| := hv
      _ ≤ ‖H k (x : ℂ)‖ := Complex.abs_re_le_norm _
  rw [shift k (by omega)]
  intro h
  have s := congrArg (fun w : ℂ => ‖w‖) (eq_neg_of_add_eq_zero_left h)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_neg] at s
  exact t.ne s.symm

private lemma recover_P (a : ℕ) {P Pa : ℚ[X]}
    (h1 : faulhaber (2*a) = faulhaber 2 * P.comp U)
    (h2 : faulhaber (2*a) = faulhaber 2 * Pa.comp U) : P = Pa := by
  have hn : faulhaber 2 ≠ 0 := by
    intro e
    have t := congrArg (Polynomial.eval (1 : ℚ)) e
    norm_num [two, U] at t
  have hcomp : (P - Pa).comp U = 0 := by
    have hs := mul_left_cancel₀ hn (h1.symm.trans h2)
    rw [sub_comp, hs, sub_self]
  rcases Polynomial.comp_eq_zero_iff.mp hcomp with h0 | ⟨_, hU⟩
  · exact sub_eq_zero.mp h0
  · exfalso
    have hd : U.natDegree = 2 := by unfold U; compute_degree!
    have hc : (C (U.coeff 0)).natDegree = 0 := natDegree_C _
    rw [hU, hc] at hd
    omega


private lemma continuousOn_eval_U (p : ℚ[X]) (a b : ℝ) :
    ContinuousOn (fun x : ℝ => (p.map (Rat.castHom ℝ)).eval (x * (x + 1))) (Set.Icc a b) :=
  ((Polynomial.continuous (p.map (Rat.castHom ℝ))).comp
    (continuous_id.mul (continuous_id.add continuous_const))).continuousOn

private lemma aeval_complex_of_real_eval (p : ℚ[X]) (y : ℝ)
    (h : (p.map (Rat.castHom ℝ)).eval y = 0) : aeval (y : ℂ) p = 0 := by
  have heq : p.map (algebraMap ℚ ℂ) = (p.map (Rat.castHom ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, heq]
  change Polynomial.eval (algebraMap ℝ ℂ y) ((p.map (Rat.castHom ℝ)).map (algebraMap ℝ ℂ)) = 0
  rw [Polynomial.eval_map, Polynomial.eval₂_hom, h, map_zero]

private lemma witness {k : ℕ} {P Q : ℚ[X]}
    (hq : faulhaber (2*k) = faulhaber 2 * Q.comp U)
    (hp : Irreducible P) (z : ℂ) (root : aeval (z*(z+1)) P = 0)
    (hn : aeval z (faulhaber (2*k)) ≠ 0) : IsCoprime P Q := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨S,rfl⟩
  apply hn
  simp only [hq,aeval_comp,U,map_mul,map_add,aeval_X,map_one,root,zero_mul,mul_zero]



section Case7

private def listZ_7 : List ℤ := [105, -315, 359, -220, 84, -21, 3]
private def listM_7 : List (ZMod 2) := [(1 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)]
private noncomputable def p_7 : ℚ[X] := toPolyR (listZ_7.map (Int.cast : ℤ → ℚ))

private lemma irr_7 : Irreducible p_7 := by
  have hirr_m : Irreducible (toPolyR listM_7) := by
    refine irred_of_rabin (by decide : Nat.Prime 2) listM_7 (by decide) (by decide) (by decide) ?_ (by decide)
    decide +kernel
  exact irredQ_of_mod (by decide : Nat.Prime 2) listZ_7 listM_7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (1 : ZMod 2) (by decide) (by decide) (by decide) hirr_m

set_option maxHeartbeats 2000000 in
private lemma row_7 : faulhaber (2 * 7) = faulhaber 2 * (C ((1 : ℚ) / 15) * p_7).comp U := by
  rw [two]
  apply formula
  · simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_7, listZ_7, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
  · intro x
    simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_7, listZ_7, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
    ring

private lemma cop_7 {b : ℕ} {P Q : ℚ[X]} (hb : 7 < b)
    (hp : faulhaber (2 * 7) = faulhaber 2 * P.comp U)
    (hq : faulhaber (2 * b) = faulhaber 2 * Q.comp U) : IsCoprime P Q := by
  have hPeq : P = C ((1 : ℚ) / 15) * p_7 := recover_P 7 hp row_7
  subst hPeq
  have hc0 : ((1 : ℚ) / 15) ≠ 0 := by norm_num
  refine (isCoprime_mul_unit_left_left (isUnit_C.mpr hc0.isUnit) _ _).mpr ?_
  let F : ℝ → ℝ := fun x => (p_7.map (Rat.castHom ℝ)).eval (x * (x + 1))
  have hFcont : ContinuousOn F (Set.Icc ((5000523 : ℝ) / 10000000) ((1250131 : ℝ) / 2500000)) :=
    continuousOn_eval_U p_7 ((5000523 : ℝ) / 10000000) ((1250131 : ℝ) / 2500000)
  have hle : ((5000523 : ℝ) / 10000000) ≤ ((1250131 : ℝ) / 2500000) := by norm_num
  have hlo_val : 0 ≤ F ((5000523 : ℝ) / 10000000) := by
    dsimp only [F, p_7, listZ_7]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  have hhi_val : F ((1250131 : ℝ) / 2500000) ≤ 0 := by
    dsimp only [F, p_7, listZ_7]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  obtain ⟨x, ⟨hxlo, hxhi⟩, hFx⟩ := intermediate_value_Icc' hle hFcont (show (0 : ℝ) ∈ Set.Icc (F ((1250131 : ℝ) / 2500000)) (F ((5000523 : ℝ) / 10000000)) from ⟨hhi_val, hlo_val⟩)
  refine witness hq irr_7 (x : ℂ) ?_ ?_
  · exact_mod_cast aeval_complex_of_real_eval p_7 (x * (x + 1)) hFx
  · refine rightPoint (K := 8) (k := b) (lo := ((5000523 : ℝ) / 10000000)) (hi := ((1250131 : ℝ) / 2500000))
      (by decide) (by omega) (by norm_num) (by norm_num) hle ?_ hxlo hxhi
    norm_num [c, M]

end Case7


section Case9

private def listZ_9 : List ℤ := [219335, -658005, 750167, -460810, 178227, -47418, 9114, -1260, 105]
private def listM_9 : List (ZMod 47) := [(3 : ZMod 47), (38 : ZMod 47), (0 : ZMod 47), (45 : ZMod 47), (43 : ZMod 47), (9 : ZMod 47), (21 : ZMod 47), (35 : ZMod 47), (1 : ZMod 47)]
private noncomputable def p_9 : ℚ[X] := toPolyR (listZ_9.map (Int.cast : ℤ → ℚ))

private lemma irr_9 : Irreducible p_9 := by
  have hirr_m : Irreducible (toPolyR listM_9) := by
    refine irred_of_rabin (by decide : Nat.Prime 47) listM_9 (by decide) (by decide) (by decide) ?_ (by decide)
    decide +kernel
  exact irredQ_of_mod (by decide : Nat.Prime 47) listZ_9 listM_9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (30 : ZMod 47) (by decide) (by decide) (by decide) hirr_m

set_option maxHeartbeats 2000000 in
private lemma row_9 : faulhaber (2 * 9) = faulhaber 2 * (C ((1 : ℚ) / 665) * p_9).comp U := by
  rw [two]
  apply formula
  · simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_9, listZ_9, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
  · intro x
    simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_9, listZ_9, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
    ring

private lemma cop_9 {b : ℕ} {P Q : ℚ[X]} (hb : 9 < b)
    (hp : faulhaber (2 * 9) = faulhaber 2 * P.comp U)
    (hq : faulhaber (2 * b) = faulhaber 2 * Q.comp U) : IsCoprime P Q := by
  have hPeq : P = C ((1 : ℚ) / 665) * p_9 := recover_P 9 hp row_9
  subst hPeq
  have hc0 : ((1 : ℚ) / 665) ≠ 0 := by norm_num
  refine (isCoprime_mul_unit_left_left (isUnit_C.mpr hc0.isUnit) _ _).mpr ?_
  let F : ℝ → ℝ := fun x => (p_9.map (Rat.castHom ℝ)).eval (x * (x + 1))
  have hFcont : ContinuousOn F (Set.Icc ((5000000693 : ℝ) / 10000000000) ((2500000347 : ℝ) / 5000000000)) :=
    continuousOn_eval_U p_9 ((5000000693 : ℝ) / 10000000000) ((2500000347 : ℝ) / 5000000000)
  have hle : ((5000000693 : ℝ) / 10000000000) ≤ ((2500000347 : ℝ) / 5000000000) := by norm_num
  have hlo_val : 0 ≤ F ((5000000693 : ℝ) / 10000000000) := by
    dsimp only [F, p_9, listZ_9]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  have hhi_val : F ((2500000347 : ℝ) / 5000000000) ≤ 0 := by
    dsimp only [F, p_9, listZ_9]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  obtain ⟨x, ⟨hxlo, hxhi⟩, hFx⟩ := intermediate_value_Icc' hle hFcont (show (0 : ℝ) ∈ Set.Icc (F ((2500000347 : ℝ) / 5000000000)) (F ((5000000693 : ℝ) / 10000000000)) from ⟨hhi_val, hlo_val⟩)
  refine witness hq irr_9 (x : ℂ) ?_ ?_
  · exact_mod_cast aeval_complex_of_real_eval p_9 (x * (x + 1)) hFx
  · refine rightPoint (K := 10) (k := b) (lo := ((5000000693 : ℝ) / 10000000000)) (hi := ((2500000347 : ℝ) / 5000000000))
      (by decide) (by omega) (by norm_num) (by norm_num) hle ?_ hxlo hxhi
    norm_num [c, M]

end Case9


section Case11

private def listZ_11 : List ℤ := [4272565, -12817695, 14613279, -8977920, 3475154, -928151, 181533, -27060, 3135, -275, 15]
private def listM_11 : List (ZMod 17) := [(14 : ZMod 17), (9 : ZMod 17), (3 : ZMod 17), (8 : ZMod 17), (10 : ZMod 17), (1 : ZMod 17), (5 : ZMod 17), (15 : ZMod 17), (5 : ZMod 17), (10 : ZMod 17), (1 : ZMod 17)]
private noncomputable def p_11 : ℚ[X] := toPolyR (listZ_11.map (Int.cast : ℤ → ℚ))

private lemma irr_11 : Irreducible p_11 := by
  have hirr_m : Irreducible (toPolyR listM_11) := by
    refine irred_of_rabin (by decide : Nat.Prime 17) listM_11 (by decide) (by decide) (by decide) ?_ (by decide)
    decide +kernel
  exact irredQ_of_mod (by decide : Nat.Prime 17) listZ_11 listM_11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (8 : ZMod 17) (by decide) (by decide) (by decide) hirr_m

set_option maxHeartbeats 2000000 in
private lemma row_11 : faulhaber (2 * 11) = faulhaber 2 * (C ((1 : ℚ) / 115) * p_11).comp U := by
  rw [two]
  apply formula
  · simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_11, listZ_11, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
  · intro x
    simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_11, listZ_11, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
    ring

private lemma cop_11 {b : ℕ} {P Q : ℚ[X]} (hb : 11 < b)
    (hp : faulhaber (2 * 11) = faulhaber 2 * P.comp U)
    (hq : faulhaber (2 * b) = faulhaber 2 * Q.comp U) : IsCoprime P Q := by
  have hPeq : P = C ((1 : ℚ) / 115) * p_11 := recover_P 11 hp row_11
  subst hPeq
  have hc0 : ((1 : ℚ) / 115) ≠ 0 := by norm_num
  refine (isCoprime_mul_unit_left_left (isUnit_C.mpr hc0.isUnit) _ _).mpr ?_
  let F : ℝ → ℝ := fun x => (p_11.map (Rat.castHom ℝ)).eval (x * (x + 1))
  have hFcont : ContinuousOn F (Set.Icc ((1000000000077 : ℝ) / 2000000000000) ((2500000000193 : ℝ) / 5000000000000)) :=
    continuousOn_eval_U p_11 ((1000000000077 : ℝ) / 2000000000000) ((2500000000193 : ℝ) / 5000000000000)
  have hle : ((1000000000077 : ℝ) / 2000000000000) ≤ ((2500000000193 : ℝ) / 5000000000000) := by norm_num
  have hlo_val : 0 ≤ F ((1000000000077 : ℝ) / 2000000000000) := by
    dsimp only [F, p_11, listZ_11]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  have hhi_val : F ((2500000000193 : ℝ) / 5000000000000) ≤ 0 := by
    dsimp only [F, p_11, listZ_11]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  obtain ⟨x, ⟨hxlo, hxhi⟩, hFx⟩ := intermediate_value_Icc' hle hFcont (show (0 : ℝ) ∈ Set.Icc (F ((2500000000193 : ℝ) / 5000000000000)) (F ((1000000000077 : ℝ) / 2000000000000)) from ⟨hhi_val, hlo_val⟩)
  refine witness hq irr_11 (x : ℂ) ?_ ?_
  · exact_mod_cast aeval_complex_of_real_eval p_11 (x * (x + 1)) hFx
  · refine rightPoint (K := 12) (k := b) (lo := ((1000000000077 : ℝ) / 2000000000000)) (hi := ((2500000000193 : ℝ) / 5000000000000))
      (by decide) (by omega) (by norm_num) (by norm_num) hle ?_ hxlo hxhi
    norm_num [c, M]

end Case11


section Case13

private def listZ_13 : List ℤ := [538845489, -1616536467, 1842993525, -1132285290, 438304419, -117091548, 22926780, -3434184, 406120, -38753, 3003, -182, 7]
private def listM_13 : List (ZMod 17) := [(6 : ZMod 17), (16 : ZMod 17), (2 : ZMod 17), (12 : ZMod 17), (7 : ZMod 17), (7 : ZMod 17), (10 : ZMod 17), (15 : ZMod 17), (1 : ZMod 17), (1 : ZMod 17), (4 : ZMod 17), (8 : ZMod 17), (1 : ZMod 17)]
private noncomputable def p_13 : ℚ[X] := toPolyR (listZ_13.map (Int.cast : ℤ → ℚ))

private lemma irr_13 : Irreducible p_13 := by
  have hirr_m : Irreducible (toPolyR listM_13) := by
    refine irred_of_rabin (by decide : Nat.Prime 17) listM_13 (by decide) (by decide) (by decide) ?_ (by decide)
    decide +kernel
  exact irredQ_of_mod (by decide : Nat.Prime 17) listZ_13 listM_13 (by decide) (by decide) (by decide) (by decide) (by decide)
    (5 : ZMod 17) (by decide) (by decide) (by decide) hirr_m

set_option maxHeartbeats 2000000 in
private lemma row_13 : faulhaber (2 * 13) = faulhaber 2 * (C ((1 : ℚ) / 63) * p_13).comp U := by
  rw [two]
  apply formula
  · simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_13, listZ_13, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
  · intro x
    simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_13, listZ_13, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
    ring

private lemma cop_13 {b : ℕ} {P Q : ℚ[X]} (hb : 13 < b)
    (hp : faulhaber (2 * 13) = faulhaber 2 * P.comp U)
    (hq : faulhaber (2 * b) = faulhaber 2 * Q.comp U) : IsCoprime P Q := by
  have hPeq : P = C ((1 : ℚ) / 63) * p_13 := recover_P 13 hp row_13
  subst hPeq
  have hc0 : ((1 : ℚ) / 63) ≠ 0 := by norm_num
  refine (isCoprime_mul_unit_left_left (isUnit_C.mpr hc0.isUnit) _ _).mpr ?_
  let F : ℝ → ℝ := fun x => (p_13.map (Rat.castHom ℝ)).eval (x * (x + 1))
  have hFcont : ContinuousOn F (Set.Icc ((625000000000013 : ℝ) / 1250000000000000) ((1000000000000021 : ℝ) / 2000000000000000)) :=
    continuousOn_eval_U p_13 ((625000000000013 : ℝ) / 1250000000000000) ((1000000000000021 : ℝ) / 2000000000000000)
  have hle : ((625000000000013 : ℝ) / 1250000000000000) ≤ ((1000000000000021 : ℝ) / 2000000000000000) := by norm_num
  have hlo_val : 0 ≤ F ((625000000000013 : ℝ) / 1250000000000000) := by
    dsimp only [F, p_13, listZ_13]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  have hhi_val : F ((1000000000000021 : ℝ) / 2000000000000000) ≤ 0 := by
    dsimp only [F, p_13, listZ_13]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  obtain ⟨x, ⟨hxlo, hxhi⟩, hFx⟩ := intermediate_value_Icc' hle hFcont (show (0 : ℝ) ∈ Set.Icc (F ((1000000000000021 : ℝ) / 2000000000000000)) (F ((625000000000013 : ℝ) / 1250000000000000)) from ⟨hhi_val, hlo_val⟩)
  refine witness hq irr_13 (x : ℂ) ?_ ?_
  · exact_mod_cast aeval_complex_of_real_eval p_13 (x * (x + 1)) hFx
  · refine rightPoint (K := 14) (k := b) (lo := ((625000000000013 : ℝ) / 1250000000000000)) (hi := ((1000000000000021 : ℝ) / 2000000000000000))
      (by decide) (by omega) (by norm_num) (by norm_num) hle ?_ hxlo hxhi
    norm_num [c, M]

end Case13


section Case15

private def listZ_15 : List ℤ := [8615841276005, -25847523828015, 29468449283827, -18104627279060, 7008271631088, -1872264497565, 366618940611, -54932452344, 6504825250, -624177554, 49483434, -3283280, 182182, -8085, 231]
private def listM_15 : List (ZMod 2) := [(1 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)]
private noncomputable def p_15 : ℚ[X] := toPolyR (listZ_15.map (Int.cast : ℤ → ℚ))

private lemma irr_15 : Irreducible p_15 := by
  have hirr_m : Irreducible (toPolyR listM_15) := by
    refine irred_of_rabin (by decide : Nat.Prime 2) listM_15 (by decide) (by decide) (by decide) ?_ (by decide)
    decide +kernel
  exact irredQ_of_mod (by decide : Nat.Prime 2) listZ_15 listM_15 (by decide) (by decide) (by decide) (by decide) (by decide)
    (1 : ZMod 2) (by decide) (by decide) (by decide) hirr_m

set_option maxHeartbeats 2000000 in
private lemma row_15 : faulhaber (2 * 15) = faulhaber 2 * (C ((1 : ℚ) / 2387) * p_15).comp U := by
  rw [two]
  apply formula
  · simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_15, listZ_15, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
  · intro x
    simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_zero, p_15, listZ_15, List.map_cons, List.map_nil, toPolyR, map_intCast, U]; norm_num
    ring

private lemma cop_15 {b : ℕ} {P Q : ℚ[X]} (hb : 15 < b)
    (hp : faulhaber (2 * 15) = faulhaber 2 * P.comp U)
    (hq : faulhaber (2 * b) = faulhaber 2 * Q.comp U) : IsCoprime P Q := by
  have hPeq : P = C ((1 : ℚ) / 2387) * p_15 := recover_P 15 hp row_15
  subst hPeq
  have hc0 : ((1 : ℚ) / 2387) ≠ 0 := by norm_num
  refine (isCoprime_mul_unit_left_left (isUnit_C.mpr hc0.isUnit) _ _).mpr ?_
  let F : ℝ → ℝ := fun x => (p_15.map (Rat.castHom ℝ)).eval (x * (x + 1))
  have hFcont : ContinuousOn F (Set.Icc ((25000000000000000077 : ℝ) / 50000000000000000000) ((10000000000000000031 : ℝ) / 20000000000000000000)) :=
    continuousOn_eval_U p_15 ((25000000000000000077 : ℝ) / 50000000000000000000) ((10000000000000000031 : ℝ) / 20000000000000000000)
  have hle : ((25000000000000000077 : ℝ) / 50000000000000000000) ≤ ((10000000000000000031 : ℝ) / 20000000000000000000) := by norm_num
  have hlo_val : 0 ≤ F ((25000000000000000077 : ℝ) / 50000000000000000000) := by
    dsimp only [F, p_15, listZ_15]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  have hhi_val : F ((10000000000000000031 : ℝ) / 20000000000000000000) ≤ 0 := by
    dsimp only [F, p_15, listZ_15]
    simp only [List.map_cons, List.map_nil, toPolyR, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, map_intCast, eval_add, eval_mul, eval_X]
    norm_num
  obtain ⟨x, ⟨hxlo, hxhi⟩, hFx⟩ := intermediate_value_Icc' hle hFcont (show (0 : ℝ) ∈ Set.Icc (F ((10000000000000000031 : ℝ) / 20000000000000000000)) (F ((25000000000000000077 : ℝ) / 50000000000000000000)) from ⟨hhi_val, hlo_val⟩)
  refine witness hq irr_15 (x : ℂ) ?_ ?_
  · exact_mod_cast aeval_complex_of_real_eval p_15 (x * (x + 1)) hFx
  · refine rightPoint (K := 16) (k := b) (lo := ((25000000000000000077 : ℝ) / 50000000000000000000)) (hi := ((10000000000000000031 : ℝ) / 20000000000000000000))
      (by decide) (by omega) (by norm_num) (by norm_num) hle ?_ hxlo hxhi
    norm_num [c, M]

end Case15


theorem main_sol : OMA.R_mo_490214_R3_H2_R1_H2_R1.H1 := by
  intro a b hlo hhi hb haodd P Q hp hq
  have ha_cases : a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl
  · exact cop_7 hb hp hq
  · exact cop_9 hb hp hq
  · exact cop_11 hb hp hq
  · exact cop_13 hb hp hq
  · exact cop_15 hb hp hq

end OMA.R_mo_490214_R3_H2_R1_Sol

theorem OMA.solution : OMA.R_mo_490214_R3_H2_R1_H2_R1.H1 :=
  OMA.R_mo_490214_R3_H2_R1_Sol.main_sol
