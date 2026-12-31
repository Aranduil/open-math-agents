import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1

/-! SubA2 Tier 1: split by csz c (c T0) = 1 vs 2 <= csz c (c T0), plus fast first-order Farkas/graph core. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.conflict QuadCore.endpoints
  QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

/- === SubA2FarkasCore === -/

/- Pure-Nat integer Farkas certificate verifier for SubA2 LP refutations.
    All kernel `decide` evaluation uses `Nat.add`, `Nat.mul`, `Nat.ble`, `Nat.blt`
    on split `(pos, neg)` accumulators with pre-dispatched per-group row closures. -/

namespace SubA2Farkas

/-- Compact tuple for W012 vertex (c0=1). -/
private structure V0Rec where
  r : Nat
  ac : Nat
  td : Nat
  qd : Nat
  uc0 : Nat
  deriving DecidableEq, Repr

/-- Compact tuple for W34 vertex (c0=1). -/
private structure V1Rec where
  r : Nat
  ac : Nat
  td : Nat
  qd : Nat
  uF : Nat
  deriving DecidableEq, Repr

/-- Compact tuple for Y vertex (c0=1). -/
private structure V2Rec where
  r : Nat
  uO : Nat
  td : Nat
  qd : Nat
  uc0 : Nat
  deriving DecidableEq, Repr

/-- Compact tuple for F color (c0=1). -/
private structure V3Rec where
  b : Nat
  Lf : Nat
  qf : Nat
  wT : Nat
  w34t : Nat
  qW012 : Nat
  qW34 : Nat
  pWW : Nat
  cw012 : Nat
  cwCr : Nat
  k6wt : Nat
  ewy012 : Nat
  ewy34 : Nat
  py1 : Nat
  py3 : Nat
  cw012t : Nat
  cwCrt : Nat
  cyt : Nat
  deriving DecidableEq, Repr

/-- Compact tuple for O color (c0=1). -/
private structure V4Rec where
  k : Nat
  q : Nat
  wT : Nat
  qW012 : Nat
  qW34 : Nat
  wA : Nat
  yA : Nat
  cw012 : Nat
  cwCr : Nat
  w34t : Nat
  wA34 : Nat
  ewy012 : Nat
  ewy34 : Nat
  k6wt : Nat
  cw012t : Nat
  cwCrt : Nat
  cy : Nat
  deriving DecidableEq, Repr

/-- Compact tuple for c0 color (c0=1: k=0, q=0, wT=0, w34t=0, wA34=0). -/
private structure V5Rec where
  wA : Nat
  yA : Nat
  cw012 : Nat
  cwCr : Nat
  ewy012 : Nat
  cy : Nat
  deriving DecidableEq, Repr

private def c2n (n : Nat) : Nat := n * (n - 1) / 2

private def V0Rec.uO (s : V0Rec) : Nat := s.ac + s.td - 3
private def V0Rec.acFcap (s : V0Rec) : Nat := min (s.ac - 1 - s.uc0) 3
private def V0Rec.isHi (s : V0Rec) : Bool :=
  Nat.ble 5 s.r && !(s.r == 5 && s.ac == 4 && s.td == 0) && Nat.ble 1 s.acFcap
private def V0Rec.pyw (Nc0 : Nat) (s : V0Rec) : Nat :=
  if s.isHi then
    if s.r == 5 && s.uc0 == 0 then min s.acFcap (Nc0 - 5) else s.acFcap
  else 0
private def V0Rec.cap012 (s : V0Rec) : Nat := min 6 (s.r + 1)
private def V0Rec.pcPos (s : V0Rec) : Nat :=
  let d := s.r + s.ac + s.td
  if Nat.ble 7 d then (s.r + s.ac - 1) * (d - 7) else 0
private def V0Rec.pcNeg (s : V0Rec) : Nat :=
  let d := s.r + s.ac + s.td
  if Nat.ble 7 d then 0 else (s.r + s.ac - 1) * (7 - d)
private def V0Rec.ecPos (s : V0Rec) : Nat :=
  let d := s.r + s.ac
  if Nat.ble 3 d then (s.r + s.ac - 1) * (d - 3) else 0
private def V0Rec.ecNeg (s : V0Rec) : Nat :=
  let d := s.r + s.ac
  if Nat.ble 3 d then 0 else (s.r + s.ac - 1) * (3 - d)
private def V0Rec.tc (s : V0Rec) : Nat := s.td * (s.r + s.ac + s.td)
private def V0Rec.isW52c0 (s : V0Rec) : Bool := s.r == 5 && s.uO == 2 && s.isHi && s.uc0 == 0
private def V0Rec.isW52c1 (s : V0Rec) : Bool := s.r == 5 && s.uO == 2 && s.isHi && s.uc0 == 1
private def V0Rec.isW52 (s : V0Rec) : Bool := s.isW52c0 || s.isW52c1
private def V0Rec.isW51 (s : V0Rec) : Bool := s.r == 5 && s.uO == 1 && s.isHi
private def V0Rec.isW6 (s : V0Rec) : Bool := s.r == 6 && s.isHi
private def V0Rec.isM2 (s : V0Rec) : Bool := s.isW51 || s.isW6 || s.isW52c1

private def V1Rec.uO (s : V1Rec) : Nat := s.ac + s.td - s.uF
private def V1Rec.pcPos (s : V1Rec) : Nat :=
  let d := s.r + s.ac + s.td
  if Nat.ble 7 d then (s.r + s.ac) * (d - 7) else 0
private def V1Rec.pcNeg (s : V1Rec) : Nat :=
  let d := s.r + s.ac + s.td
  if Nat.ble 7 d then 0 else (s.r + s.ac) * (7 - d)
private def V1Rec.ecPos (s : V1Rec) : Nat :=
  let d := s.r + s.ac
  if Nat.ble 3 d then (s.r + s.ac) * (d - 3) else 0
private def V1Rec.ecNeg (s : V1Rec) : Nat :=
  let d := s.r + s.ac
  if Nat.ble 3 d then 0 else (s.r + s.ac) * (3 - d)
private def V1Rec.tc (s : V1Rec) : Nat := (s.td - 1) * (s.r + s.ac + s.td)

private def V2Rec.ac (s : V2Rec) : Nat := 3 + s.uO - s.td
private def V2Rec.isHi (s : V2Rec) : Bool := Nat.ble 5 s.r
private def V2Rec.isY52 (s : V2Rec) : Bool := s.r == 5 && s.uO == 2 && Nat.ble 1 s.td
private def V2Rec.isY52c0 (s : V2Rec) : Bool := s.isY52 && s.uc0 == 0
private def V2Rec.isY52c1 (s : V2Rec) : Bool := s.isY52 && s.uc0 == 1
private def V2Rec.isY6 (s : V2Rec) : Bool := s.r == 6
private def V2Rec.ru (s : V2Rec) : Nat := (s.r - 1) * s.uO
private def V2Rec.fcap (s : V2Rec) : Nat := min (s.ac - s.uc0) 3
private def V2Rec.pyy55cap (Nc0 : Nat) (s : V2Rec) : Nat :=
  if s.isY52 then
    if s.uc0 == 0 then min s.fcap (Nc0 - 4) else s.fcap
  else 0
private def V2Rec.pyy66cap (s : V2Rec) : Nat := if s.isY6 then s.fcap else 0
private def V2Rec.pcPos (s : V2Rec) : Nat :=
  let d := s.r + s.ac + s.td
  if Nat.ble 7 d then (s.r + s.ac - 1) * (d - 7) else 0
private def V2Rec.pcNeg (s : V2Rec) : Nat :=
  let d := s.r + s.ac + s.td
  if Nat.ble 7 d then 0 else (s.r + s.ac - 1) * (7 - d)
private def V2Rec.ecPos (s : V2Rec) : Nat :=
  let d := s.r + s.ac
  if Nat.ble 3 d then (s.r + s.ac - 1) * (d - 3) else 0
private def V2Rec.ecNeg (s : V2Rec) : Nat :=
  let d := s.r + s.ac
  if Nat.ble 3 d then 0 else (s.r + s.ac - 1) * (3 - d)
private def V2Rec.tc (s : V2Rec) : Nat := s.td * (s.r + s.ac + s.td)

private def V3Rec.w012t (s : V3Rec) : Nat := s.wT - s.w34t
private def V3Rec.yT (s : V3Rec) : Nat := 3 * s.Lf + s.qf - s.wT
private def V3Rec.yP (s : V3Rec) : Nat := 6 - s.yT

private def V4Rec.w012t (s : V4Rec) : Nat := s.wT - s.w34t
private def V4Rec.w012u (s : V4Rec) : Nat := (s.wT - s.w34t) + (s.wA - s.wA34)
private def V4Rec.w34u (s : V4Rec) : Nat := s.w34t + s.wA34
private def V4Rec.yT (s : V4Rec) : Nat := 3 * s.k + s.q - s.wT
private def V4Rec.yO (s : V4Rec) : Nat := 3 * s.k + s.q - s.wT + s.yA
private def V4Rec.covO (s : V4Rec) : Nat := 1 + s.wT + s.wA + s.yO
private def V4Rec.w012tnc (s : V4Rec) : Nat := (s.wT - s.w34t) - s.cwCrt
private def V4Rec.yMissPos (s : V4Rec) : Nat := if Nat.ble s.w012u 1 then s.yO else 0
private def V4Rec.cMissPos (s : V4Rec) : Nat := if Nat.ble s.w012u 1 then s.covO else 0

/-- Signed weight representation: `(r, isNeg, w)` represents `(if isNeg then -w else w) : Int`. -/
private abbrev CertEntry (R : Type*) := R × Bool × Nat

private def signedWt (isNeg : Bool) (w : Nat) : Int :=
  if isNeg then -(w : Int) else (w : Int)

private def pnVal (pn : Nat × Nat) : Int := (pn.1 : Int) - (pn.2 : Int)

/-- Pure-Nat split dot product over pre-dispatched closures `fs : List (Bool × Nat × (α → Nat × Nat))`. -/
private def dotSplitAux {α : Type*} (x : α) : List (Bool × Nat × (α → Nat × Nat)) → Nat → Nat → Nat × Nat
  | [], p, n => (p, n)
  | (isNeg, w, f) :: tl, p, n =>
    let pn := f x
    if isNeg then dotSplitAux x tl (p + w * pn.2) (n + w * pn.1)
    else dotSplitAux x tl (p + w * pn.1) (n + w * pn.2)

private def dotSplitNonneg {α : Type*} (fs : List (Bool × Nat × (α → Nat × Nat))) (x : α) : Bool :=
  let (p, n) := dotSplitAux x fs 0 0
  Nat.ble n p

/-- Pure-Nat split dot product for RHS (no `x` argument). -/
private def dotRhsAux {R : Type*} (rhs : R → Nat × Nat) : List (CertEntry R) → Nat → Nat → Nat × Nat
  | [], p, n => (p, n)
  | (r, isNeg, w) :: tl, p, n =>
    let pn := rhs r
    if isNeg then dotRhsAux rhs tl (p + w * pn.2) (n + w * pn.1)
    else dotRhsAux rhs tl (p + w * pn.1) (n + w * pn.2)

private def dotRhsNeg {R : Type*} (rhs : R → Nat × Nat) (cert : List (CertEntry R)) : Bool :=
  let (p, n) := dotRhsAux rhs cert 0 0
  Nat.blt p n

private def dispatchGroup {R α : Type*} (eval : R → Option (α → Nat × Nat))
    (cert : List (CertEntry R)) : List (Bool × Nat × (α → Nat × Nat)) :=
  cert.filterMap fun (r, isNeg, w) =>
    match eval r with
    | none => none
    | some f => some (isNeg, w, f)

private def evalOrZero {R α : Type*} (eval : R → Option (α → Nat × Nat)) (r : R) (x : α) : Int :=
  match eval r with
  | none => 0
  | some f => pnVal (f x)

private lemma dotSplitAux_spec {α : Type*} (x : α)
    (fs : List (Bool × Nat × (α → Nat × Nat))) (p n : Nat) :
    let res := dotSplitAux x fs p n
    (res.1 : Int) - (res.2 : Int) =
    ((p : Int) - (n : Int)) +
    (fs.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum := by
  induction fs generalizing p n with
  | nil => simp [dotSplitAux]
  | cons hd tl ih =>
    rcases hd with ⟨isNeg, w, f⟩
    cases isNeg
    · simp only [dotSplitAux, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
                 signedWt, pnVal, ih]
      push_cast; ring
    · simp only [dotSplitAux, ↓reduceIte, List.map_cons, List.sum_cons,
                 signedWt, pnVal, ih]
      push_cast; ring

private lemma dispatchGroup_sum {R α : Type*} (eval : R → Option (α → Nat × Nat))
    (cert : List (CertEntry R)) (x : α) :
    ((dispatchGroup eval cert).map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * evalOrZero eval rw.1 x).sum := by
  induction cert with
  | nil => simp [dispatchGroup]
  | cons hd tl ih =>
    rcases hd with ⟨r, isNeg, w⟩
    have hstep : dispatchGroup eval ((r, isNeg, w) :: tl) =
        match eval r with | none => dispatchGroup eval tl | some f => (isNeg, w, f) :: dispatchGroup eval tl := by
      unfold dispatchGroup; simp only [List.filterMap_cons]; cases eval r <;> rfl
    rw [hstep, List.map_cons, List.sum_cons]
    cases he : eval r with
    | none =>
      have hez : evalOrZero eval r x = 0 := by simp [evalOrZero, he]
      rw [hez, mul_zero, zero_add]; exact ih
    | some f =>
      have hez : evalOrZero eval r x = pnVal (f x) := by simp [evalOrZero, he]
      simp only [List.map_cons, List.sum_cons]; rw [hez, ih]

private lemma dotSplitNonneg_sound {R α : Type*} (eval : R → Option (α → Nat × Nat))
    (cert : List (CertEntry R)) (x : α)
    (h : dotSplitNonneg (dispatchGroup eval cert) x = true) :
    0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * evalOrZero eval rw.1 x).sum := by
  unfold dotSplitNonneg at h
  have hle : (dotSplitAux x (dispatchGroup eval cert) 0 0).2 ≤
             (dotSplitAux x (dispatchGroup eval cert) 0 0).1 := Nat.le_of_ble_eq_true h
  have hspec := dotSplitAux_spec x (dispatchGroup eval cert) 0 0
  rw [dispatchGroup_sum] at hspec
  omega

private lemma dotRhsAux_spec {R : Type*} (rhs : R → Nat × Nat)
    (cert : List (CertEntry R)) (p n : Nat) :
    let res := dotRhsAux rhs cert p n
    (res.1 : Int) - (res.2 : Int) =
    ((p : Int) - (n : Int)) +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * pnVal (rhs rw.1)).sum := by
  induction cert generalizing p n with
  | nil => simp [dotRhsAux]
  | cons hd tl ih =>
    rcases hd with ⟨r, isNeg, w⟩
    cases isNeg
    · simp only [dotRhsAux, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
                 signedWt, pnVal, ih]
      push_cast; ring
    · simp only [dotRhsAux, ↓reduceIte, List.map_cons, List.sum_cons,
                 signedWt, pnVal, ih]
      push_cast; ring

private lemma dotRhsNeg_sound {R : Type*} (rhs : R → Nat × Nat) (cert : List (CertEntry R))
    (h : dotRhsNeg rhs cert = true) :
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * pnVal (rhs rw.1)).sum < 0 := by
  unfold dotRhsNeg at h
  have hlt : (dotRhsAux rhs cert 0 0).1 < (dotRhsAux rhs cert 0 0).2 := Nat.blt_eq.mp h
  have hspec := dotRhsAux_spec rhs cert 0 0
  omega

private lemma list_sum_fin_swap {R : Type*} {n : Nat}
    (cert : List (CertEntry R)) (f : R → Fin n → Int) :
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ i : Fin n, f rw.1 i).sum =
    ∑ i : Fin n, (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f rw.1 i).sum := by
  induction cert with
  | nil => simp
  | cons rw tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma list_sum_add {R : Type*} (cert : List (CertEntry R)) (f g : R → Int) :
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * (f rw.1 + g rw.1)).sum =
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f rw.1).sum +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * g rw.1).sum := by
  induction cert with
  | nil => simp
  | cons rw tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; ring

private lemma list_sum_add7 {R : Type*} (cert : List (CertEntry R))
    (f0 f1 f2 f3 f4 f5 f6 : R → Int) :
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 *
      (f0 rw.1 + f1 rw.1 + f2 rw.1 + f3 rw.1 + f4 rw.1 + f5 rw.1 + f6 rw.1)).sum =
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f0 rw.1).sum +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f1 rw.1).sum +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f2 rw.1).sum +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f3 rw.1).sum +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f4 rw.1).sum +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f5 rw.1).sum +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f6 rw.1).sum := by
  induction cert with
  | nil => simp
  | cons rw tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; ring

private lemma list_sum_mul_const {R : Type*} (cert : List (CertEntry R)) (c : Int) (f : R → Int) :
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * (c * f rw.1)).sum =
    c * (cert.map fun rw => signedWt rw.2.1 rw.2.2 * f rw.1).sum := by
  induction cert with
  | nil => simp
  | cons rw tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; ring

private lemma list_sum_le_of_valid {R : Type*} (cert : List (CertEntry R))
    (rowLhs rhs : R → Int) (isUb : R → Bool)
    (hvalid : ∀ rw ∈ cert, if isUb rw.1 then rowLhs rw.1 ≤ rhs rw.1 else rowLhs rw.1 = rhs rw.1)
    (hsign : ∀ rw ∈ cert, isUb rw.1 = true → rw.2.1 = false) :
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * rowLhs rw.1).sum ≤
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * rhs rw.1).sum := by
  induction cert with
  | nil => simp
  | cons rw tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hhd : signedWt rw.2.1 rw.2.2 * rowLhs rw.1 ≤ signedWt rw.2.1 rw.2.2 * rhs rw.1 := by
      have hv := hvalid rw (List.mem_cons_self ..)
      by_cases hu : isUb rw.1 = true
      · rw [if_pos hu] at hv
        have hn := hsign rw (List.mem_cons_self ..) hu
        rw [hn]; simp only [signedWt, Bool.false_eq_true, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg _)
      · rw [if_neg hu] at hv
        exact le_of_eq (congrArg (signedWt rw.2.1 rw.2.2 * ·) hv)
    have htl := ih (fun a ha => hvalid a (List.mem_cons_of_mem _ ha))
                   (fun a ha => hsign a (List.mem_cons_of_mem _ ha))
    omega

/-- Ultra-fast pure-Nat Farkas certificate checker with pre-dispatched per-group closures. -/
private def checkCertNat {R : Type*}
    (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec)
    (e0 : R → Option (V0Rec → Nat × Nat))
    (e1 : R → Option (V1Rec → Nat × Nat))
    (e2 : R → Option (V2Rec → Nat × Nat))
    (e3 : R → Option (V3Rec → Nat × Nat))
    (e4 : R → Option (V4Rec → Nat × Nat))
    (e5 : R → Option (V5Rec → Nat × Nat))
    (eS : R → Option (Fin 21 → Nat × Nat))
    (rhs : R → Nat × Nat) (isUb : R → Bool)
    (allowed : R → Bool)
    (cert : List (CertEntry R)) : Bool :=
  cert.all (fun rw => allowed rw.1 && (!isUb rw.1 || !rw.2.1)) &&
  dotRhsNeg rhs cert &&
  (let f0 := dispatchGroup e0 cert; L0.all (dotSplitNonneg f0)) &&
  (let f1 := dispatchGroup e1 cert; L1.all (dotSplitNonneg f1)) &&
  (let f2 := dispatchGroup e2 cert; L2.all (dotSplitNonneg f2)) &&
  (let f3 := dispatchGroup e3 cert; L3.all (dotSplitNonneg f3)) &&
  (let f4 := dispatchGroup e4 cert; L4.all (dotSplitNonneg f4)) &&
  (let f5 := dispatchGroup e5 cert; L5.all (dotSplitNonneg f5)) &&
  (let fS := dispatchGroup eS cert; (List.finRange 21).all (dotSplitNonneg fS))

/-- Soundness bridge from pure-Nat `checkCertNat = true` to `False`. -/
private theorem farkas_contra_of_nat
    {R : Type*}
    {n0 n1 n2 n3 n4 n5 : Nat}
    (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec)
    (e0 : R → Option (V0Rec → Nat × Nat))
    (e1 : R → Option (V1Rec → Nat × Nat))
    (e2 : R → Option (V2Rec → Nat × Nat))
    (e3 : R → Option (V3Rec → Nat × Nat))
    (e4 : R → Option (V4Rec → Nat × Nat))
    (e5 : R → Option (V5Rec → Nat × Nat))
    (eS : R → Option (Fin 21 → Nat × Nat))
    (rhs : R → Nat × Nat) (isUb : R → Bool)
    (allowed : R → Bool)
    (g0 : Fin n0 → V0Rec) (g1 : Fin n1 → V1Rec) (g2 : Fin n2 → V2Rec)
    (g3 : Fin n3 → V3Rec) (g4 : Fin n4 → V4Rec) (g5 : Fin n5 → V5Rec)
    (sc : Fin 21 → Nat)
    (hg0 : ∀ i, g0 i ∈ L0) (hg1 : ∀ i, g1 i ∈ L1) (hg2 : ∀ i, g2 i ∈ L2)
    (hg3 : ∀ i, g3 i ∈ L3) (hg4 : ∀ i, g4 i ∈ L4) (hg5 : ∀ i, g5 i ∈ L5)
    (cert : List (CertEntry R))
    (hvalid : ∀ r, allowed r = true →
      let lhs :=
        (∑ i : Fin n0, evalOrZero e0 r (g0 i)) + (∑ i : Fin n1, evalOrZero e1 r (g1 i)) +
        (∑ i : Fin n2, evalOrZero e2 r (g2 i)) + (∑ i : Fin n3, evalOrZero e3 r (g3 i)) +
        (∑ i : Fin n4, evalOrZero e4 r (g4 i)) + (∑ i : Fin n5, evalOrZero e5 r (g5 i)) +
        (∑ s : Fin 21, (sc s : Int) * evalOrZero eS r s)
      if isUb r then lhs ≤ pnVal (rhs r) else lhs = pnVal (rhs r))
    (hchk : checkCertNat L0 L1 L2 L3 L4 L5 e0 e1 e2 e3 e4 e5 eS rhs isUb allowed cert = true) :
    False := by
  unfold checkCertNat at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hmeta, hRhsB⟩, hL0B⟩, hL1B⟩, hL2B⟩, hL3B⟩, hL4B⟩, hL5B⟩, hScB⟩
  let rowLhs : R → Int := fun r =>
    (∑ i : Fin n0, evalOrZero e0 r (g0 i)) + (∑ i : Fin n1, evalOrZero e1 r (g1 i)) +
    (∑ i : Fin n2, evalOrZero e2 r (g2 i)) + (∑ i : Fin n3, evalOrZero e3 r (g3 i)) +
    (∑ i : Fin n4, evalOrZero e4 r (g4 i)) + (∑ i : Fin n5, evalOrZero e5 r (g5 i)) +
    (∑ s : Fin 21, (sc s : Int) * evalOrZero eS r s)
  have hle : (cert.map fun rw => signedWt rw.2.1 rw.2.2 * rowLhs rw.1).sum ≤
             (cert.map fun rw => signedWt rw.2.1 rw.2.2 * pnVal (rhs rw.1)).sum :=
    list_sum_le_of_valid cert rowLhs (fun r => pnVal (rhs r)) isUb
      (fun rw hrw => hvalid rw.1 (hmeta rw hrw).1)
      (fun rw hrw hu => by
        rcases (hmeta rw hrw).2 with hf | hneg
        · rw [hu] at hf; cases hf
        · exact hneg)
  have hRhs := dotRhsNeg_sound rhs cert hRhsB
  have hge : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * rowLhs rw.1).sum := by
    dsimp only [rowLhs]
    rw [list_sum_add7 cert
      (fun r => ∑ i : Fin n0, evalOrZero e0 r (g0 i))
      (fun r => ∑ i : Fin n1, evalOrZero e1 r (g1 i))
      (fun r => ∑ i : Fin n2, evalOrZero e2 r (g2 i))
      (fun r => ∑ i : Fin n3, evalOrZero e3 r (g3 i))
      (fun r => ∑ i : Fin n4, evalOrZero e4 r (g4 i))
      (fun r => ∑ i : Fin n5, evalOrZero e5 r (g5 i))
      (fun r => ∑ s : Fin 21, (sc s : Int) * evalOrZero eS r s)]
    have s0 : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ i : Fin n0, evalOrZero e0 rw.1 (g0 i)).sum := by
      rw [list_sum_fin_swap cert (fun r i => evalOrZero e0 r (g0 i))]
      exact Finset.sum_nonneg fun i _ => dotSplitNonneg_sound e0 cert (g0 i) (hL0B _ (hg0 i))
    have s1 : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ i : Fin n1, evalOrZero e1 rw.1 (g1 i)).sum := by
      rw [list_sum_fin_swap cert (fun r i => evalOrZero e1 r (g1 i))]
      exact Finset.sum_nonneg fun i _ => dotSplitNonneg_sound e1 cert (g1 i) (hL1B _ (hg1 i))
    have s2 : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ i : Fin n2, evalOrZero e2 rw.1 (g2 i)).sum := by
      rw [list_sum_fin_swap cert (fun r i => evalOrZero e2 r (g2 i))]
      exact Finset.sum_nonneg fun i _ => dotSplitNonneg_sound e2 cert (g2 i) (hL2B _ (hg2 i))
    have s3 : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ i : Fin n3, evalOrZero e3 rw.1 (g3 i)).sum := by
      rw [list_sum_fin_swap cert (fun r i => evalOrZero e3 r (g3 i))]
      exact Finset.sum_nonneg fun i _ => dotSplitNonneg_sound e3 cert (g3 i) (hL3B _ (hg3 i))
    have s4 : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ i : Fin n4, evalOrZero e4 rw.1 (g4 i)).sum := by
      rw [list_sum_fin_swap cert (fun r i => evalOrZero e4 r (g4 i))]
      exact Finset.sum_nonneg fun i _ => dotSplitNonneg_sound e4 cert (g4 i) (hL4B _ (hg4 i))
    have s5 : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ i : Fin n5, evalOrZero e5 rw.1 (g5 i)).sum := by
      rw [list_sum_fin_swap cert (fun r i => evalOrZero e5 r (g5 i))]
      exact Finset.sum_nonneg fun i _ => dotSplitNonneg_sound e5 cert (g5 i) (hL5B _ (hg5 i))
    have sS : 0 ≤ (cert.map fun rw => signedWt rw.2.1 rw.2.2 * ∑ s : Fin 21, (sc s : Int) * evalOrZero eS rw.1 s).sum := by
      rw [list_sum_fin_swap cert (fun r s => (sc s : Int) * evalOrZero eS r s)]
      refine Finset.sum_nonneg fun s _ => ?_
      rw [list_sum_mul_const cert (sc s : Int) (fun r => evalOrZero eS r s)]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (dotSplitNonneg_sound eS cert s (hScB s (List.mem_finRange s)))
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg s0 s1) s2) s3) s4) s5) sS
  exact absurd (lt_of_le_of_lt (hge.trans hle) hRhs) (lt_irrefl 0)

/-- Exact generator for W012 vertex tuples (c0=1, unified N_c0-independent isHi). -/
private def genV0Raw (qM Nc0 : Nat) : List V0Rec :=
  (List.range 7).flatMap fun r =>
  (List.range 6).flatMap fun td =>
  (List.range (8 - td)).flatMap fun ac =>
  if Nat.ble 1 ac && Nat.ble (r + ac) 9 && Nat.ble (r + ac + 2 * td) 11 &&
     !(r == 6 && ac == 3 && td == 0) &&
     Nat.ble 4 (ac + td) && Nat.ble (ac + td) 7 && (r == 0 || Nat.ble 4 (r + ac + td)) then
    let qdHi := min td (min qM (11 - r - ac - 2 * td))
    (List.range (qdHi + 1)).flatMap fun qd =>
    [0, 1].filterMap fun uc0 =>
      if (!(uc0 == 1) || (Nat.ble 5 (ac + td) && Nat.ble 2 ac)) &&
         (!(uc0 == 0) || (!(ac + td == 7) && Nat.ble r Nc0)) then
        some ⟨r, ac, td, qd, uc0⟩
      else none
  else []

/-- Exact generator for W34 vertex tuples (c0=1). -/
private def genV1Raw (qM : Nat) : List V1Rec :=
  (List.range 7).flatMap fun r =>
  [3, 4, 5].flatMap fun td =>
  (List.range (8 - td)).flatMap fun ac =>
  if Nat.ble (r + ac) 9 && Nat.ble (r + ac + 2 * td) 11 &&
     !(r == 6 && ac == 3 && td == 0) &&
     (r == 0 || Nat.ble 4 (r + ac + td)) then
    let qdHi := min (td - 1) (min qM (11 - r - ac - 2 * td))
    (List.range (qdHi + 1)).flatMap fun qd =>
    (List.range 4).filterMap fun uF =>
      if Nat.ble (ac + td) (uF + 4) && Nat.ble (uF + 1) (ac + td) then
        some ⟨r, ac, td, qd, uF⟩
      else none
  else []

/-- Exact generator for Y vertex tuples (c0=1). -/
private def genV2Raw (qM Nc0 : Nat) : List V2Rec :=
  [1, 2, 3, 4, 5, 6].flatMap fun r =>
  (List.range 5).flatMap fun uO =>
  if Nat.ble (r + uO) 7 then
    let tdHi := min (3 + uO) (8 - r - uO)
    (List.range (tdHi + 1)).flatMap fun td =>
    let ac := 3 + uO - td
    if Nat.ble (r + ac) 9 && !(r == 6 && ac == 3 && td == 0) then
      let qdHi := min td (min qM (8 - r - uO - td))
      (List.range (qdHi + 1)).flatMap fun qd =>
      [0, 1].filterMap fun uc0 =>
        if (!(uc0 == 1) || (Nat.ble 1 uO && Nat.ble 1 ac)) &&
           (!(uc0 == 0) || (!(uO == 4) && Nat.ble (r - 1) Nc0)) then
          some ⟨r, uO, td, qd, uc0⟩
        else none
    else []
  else []

private lemma mem_genV0Raw {qM Nc0 : Nat} (s : V0Rec)
    (hr : s.r ≤ 6) (htd : s.td ≤ 5) (hac1 : 1 ≤ s.ac) (hac : s.ac + s.td ≤ 7)
    (h1 : s.r + s.ac ≤ 9) (h2 : s.r + s.ac + 2 * s.td ≤ 11)
    (h630 : ¬(s.r = 6 ∧ s.ac = 3 ∧ s.td = 0))
    (huO1 : 4 ≤ s.ac + s.td)
    (hd4 : s.r = 0 ∨ s.r + s.ac + s.td ≥ 4)
    (hqd : s.qd ≤ min s.td (min qM (11 - s.r - s.ac - 2 * s.td)))
    (huc0 : s.uc0 = 0 ∨ s.uc0 = 1)
    (hc1 : s.uc0 = 1 → s.ac + s.td ≥ 5 ∧ s.ac ≥ 2)
    (hc0 : s.uc0 = 0 → s.ac + s.td ≠ 7 ∧ s.r ≤ Nc0) :
    s ∈ genV0Raw qM Nc0 := by
  unfold genV0Raw
  rw [List.mem_flatMap]; refine ⟨s.r, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨s.td, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨s.ac, List.mem_range.mpr (by omega), ?_⟩
  have hcond1 : (Nat.ble 1 s.ac && Nat.ble (s.r + s.ac) 9 && Nat.ble (s.r + s.ac + 2 * s.td) 11 &&
     !(s.r == 6 && s.ac == 3 && s.td == 0) &&
     Nat.ble 4 (s.ac + s.td) && Nat.ble (s.ac + s.td) 7 && (s.r == 0 || Nat.ble 4 (s.r + s.ac + s.td))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨hac1, h1⟩, h2⟩, ?_⟩, huO1⟩, hac⟩, hd4⟩
    cases h6 : (s.r == 6 && s.ac == 3 && s.td == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h6; exact absurd ⟨h6.1.1, h6.1.2, h6.2⟩ h630
  rw [if_pos hcond1]
  rw [List.mem_flatMap]; refine ⟨s.qd, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_filterMap]; refine ⟨s.uc0, by simp [huc0], ?_⟩
  have hcond2 : ((!(s.uc0 == 1) || (Nat.ble 5 (s.ac + s.td) && Nat.ble 2 s.ac)) &&
         (!(s.uc0 == 0) || (!(s.ac + s.td == 7) && Nat.ble s.r Nc0))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_eq_false_iff_ne]
    rcases huc0 with h0 | h1'
    · refine ⟨Or.inl (by omega), Or.inr ⟨(hc0 h0).1, (hc0 h0).2⟩⟩
    · refine ⟨Or.inr (hc1 h1'), Or.inl (by omega)⟩
  rw [if_pos hcond2]

private lemma mem_genV1Raw {qM : Nat} (s : V1Rec)
    (hr : s.r ≤ 6) (htd3 : 3 ≤ s.td) (htd5 : s.td ≤ 5) (hac : s.ac + s.td ≤ 7)
    (h1 : s.r + s.ac ≤ 9) (h2 : s.r + s.ac + 2 * s.td ≤ 11)
    (h630 : ¬(s.r = 6 ∧ s.ac = 3 ∧ s.td = 0))
    (hd4 : s.r = 0 ∨ s.r + s.ac + s.td ≥ 4)
    (hqd : s.qd ≤ min (s.td - 1) (min qM (11 - s.r - s.ac - 2 * s.td)))
    (huF : s.uF ≤ 3) (huO1 : s.uF + 1 ≤ s.ac + s.td) (huO4 : s.ac + s.td ≤ s.uF + 4) :
    s ∈ genV1Raw qM := by
  unfold genV1Raw
  rw [List.mem_flatMap]; refine ⟨s.r, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨s.td, by simp; omega, ?_⟩
  rw [List.mem_flatMap]; refine ⟨s.ac, List.mem_range.mpr (by omega), ?_⟩
  have hcond1 : (Nat.ble (s.r + s.ac) 9 && Nat.ble (s.r + s.ac + 2 * s.td) 11 &&
     !(s.r == 6 && s.ac == 3 && s.td == 0) &&
     (s.r == 0 || Nat.ble 4 (s.r + s.ac + s.td))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq]
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, hd4⟩
    cases h6 : (s.r == 6 && s.ac == 3 && s.td == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h6; exact absurd ⟨h6.1.1, h6.1.2, h6.2⟩ h630
  rw [if_pos hcond1]
  rw [List.mem_flatMap]; refine ⟨s.qd, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_filterMap]; refine ⟨s.uF, List.mem_range.mpr (by omega), ?_⟩
  have hcond2 : (Nat.ble (s.ac + s.td) (s.uF + 4) && Nat.ble (s.uF + 1) (s.ac + s.td)) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨huO4, huO1⟩
  rw [if_pos hcond2]

private lemma mem_genV2Raw {qM Nc0 : Nat} (s : V2Rec)
    (hr1 : 1 ≤ s.r) (hr6 : s.r ≤ 6) (huO : s.uO ≤ 4) (hru : s.r + s.uO ≤ 7)
    (htd : s.td ≤ min (3 + s.uO) (8 - s.r - s.uO))
    (h1 : s.r + (3 + s.uO - s.td) ≤ 9)
    (h630 : ¬(s.r = 6 ∧ 3 + s.uO - s.td = 3 ∧ s.td = 0))
    (hqd : s.qd ≤ min s.td (min qM (8 - s.r - s.uO - s.td)))
    (huc0 : s.uc0 = 0 ∨ s.uc0 = 1)
    (hc1 : s.uc0 = 1 → s.uO ≥ 1 ∧ 3 + s.uO - s.td ≥ 1)
    (hc0 : s.uc0 = 0 → s.uO ≠ 4 ∧ s.r - 1 ≤ Nc0) :
    s ∈ genV2Raw qM Nc0 := by
  unfold genV2Raw
  rw [List.mem_flatMap]; refine ⟨s.r, by simp; omega, ?_⟩
  rw [List.mem_flatMap]; refine ⟨s.uO, List.mem_range.mpr (by omega), ?_⟩
  rw [if_pos (Nat.ble_eq.mpr hru)]
  rw [List.mem_flatMap]; refine ⟨s.td, List.mem_range.mpr (by omega), ?_⟩
  have hcond1 : (Nat.ble (s.r + (3 + s.uO - s.td)) 9 && !(s.r == 6 && 3 + s.uO - s.td == 3 && s.td == 0)) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
    refine ⟨h1, ?_⟩
    cases h6 : (s.r == 6 && 3 + s.uO - s.td == 3 && s.td == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h6; exact absurd ⟨h6.1.1, h6.1.2, h6.2⟩ h630
  rw [if_pos hcond1]
  rw [List.mem_flatMap]; refine ⟨s.qd, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_filterMap]; refine ⟨s.uc0, by simp [huc0], ?_⟩
  have hcond2 : ((!(s.uc0 == 1) || (Nat.ble 1 s.uO && Nat.ble 1 (3 + s.uO - s.td))) &&
         (!(s.uc0 == 0) || (!(s.uO == 4) && Nat.ble (s.r - 1) Nc0))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_eq_false_iff_ne]
    rcases huc0 with h0 | h1'
    · refine ⟨Or.inl (by omega), Or.inr ⟨(hc0 h0).1, (hc0 h0).2⟩⟩
    · refine ⟨Or.inr (hc1 h1'), Or.inl (by omega)⟩
  rw [if_pos hcond2]


private def v0Full : List V0Rec := [⟨0,4,0,0,0⟩,⟨0,5,0,0,0⟩,⟨0,5,0,0,1⟩,⟨0,6,0,0,0⟩,⟨0,6,0,0,1⟩,⟨0,7,0,0,1⟩,⟨0,3,1,0,0⟩,⟨0,3,1,1,0⟩,⟨0,4,1,0,0⟩,⟨0,4,1,0,1⟩,⟨0,4,1,1,0⟩,⟨0,4,1,1,1⟩,⟨0,5,1,0,0⟩,⟨0,5,1,0,1⟩,⟨0,5,1,1,0⟩,⟨0,5,1,1,1⟩,⟨0,6,1,0,1⟩,⟨0,6,1,1,1⟩,⟨0,2,2,0,0⟩,⟨0,2,2,1,0⟩,⟨0,2,2,2,0⟩,⟨0,3,2,0,0⟩,⟨0,3,2,0,1⟩,⟨0,3,2,1,0⟩,⟨0,3,2,1,1⟩,⟨0,3,2,2,0⟩,⟨0,3,2,2,1⟩,⟨0,4,2,0,0⟩,⟨0,4,2,0,1⟩,⟨0,4,2,1,0⟩,⟨0,4,2,1,1⟩,⟨0,4,2,2,0⟩,⟨0,4,2,2,1⟩,⟨0,5,2,0,1⟩,⟨0,5,2,1,1⟩,⟨0,5,2,2,1⟩,⟨0,1,3,0,0⟩,⟨0,1,3,1,0⟩,⟨0,1,3,2,0⟩,⟨0,1,3,3,0⟩,⟨0,2,3,0,0⟩,⟨0,2,3,0,1⟩,⟨0,2,3,1,0⟩,⟨0,2,3,1,1⟩,⟨0,2,3,2,0⟩,⟨0,2,3,2,1⟩,⟨0,2,3,3,0⟩,⟨0,2,3,3,1⟩,⟨0,3,3,0,0⟩,⟨0,3,3,0,1⟩,⟨0,3,3,1,0⟩,⟨0,3,3,1,1⟩,⟨0,3,3,2,0⟩,⟨0,3,3,2,1⟩,⟨0,4,3,0,1⟩,⟨0,4,3,1,1⟩,⟨0,1,4,0,0⟩,⟨0,1,4,1,0⟩,⟨0,1,4,2,0⟩,⟨0,2,4,0,0⟩,⟨0,2,4,0,1⟩,⟨0,2,4,1,0⟩,⟨0,2,4,1,1⟩,⟨0,3,4,0,1⟩,⟨0,1,5,0,0⟩,⟨1,4,0,0,0⟩,⟨1,5,0,0,0⟩,⟨1,5,0,0,1⟩,⟨1,6,0,0,0⟩,⟨1,6,0,0,1⟩,⟨1,7,0,0,1⟩,⟨1,3,1,0,0⟩,⟨1,3,1,1,0⟩,⟨1,4,1,0,0⟩,⟨1,4,1,0,1⟩,⟨1,4,1,1,0⟩,⟨1,4,1,1,1⟩,⟨1,5,1,0,0⟩,⟨1,5,1,0,1⟩,⟨1,5,1,1,0⟩,⟨1,5,1,1,1⟩,⟨1,6,1,0,1⟩,⟨1,6,1,1,1⟩,⟨1,2,2,0,0⟩,⟨1,2,2,1,0⟩,⟨1,2,2,2,0⟩,⟨1,3,2,0,0⟩,⟨1,3,2,0,1⟩,⟨1,3,2,1,0⟩,⟨1,3,2,1,1⟩,⟨1,3,2,2,0⟩,⟨1,3,2,2,1⟩,⟨1,4,2,0,0⟩,⟨1,4,2,0,1⟩,⟨1,4,2,1,0⟩,⟨1,4,2,1,1⟩,⟨1,4,2,2,0⟩,⟨1,4,2,2,1⟩,⟨1,5,2,0,1⟩,⟨1,5,2,1,1⟩,⟨1,1,3,0,0⟩,⟨1,1,3,1,0⟩,⟨1,1,3,2,0⟩,⟨1,1,3,3,0⟩,⟨1,2,3,0,0⟩,⟨1,2,3,0,1⟩,⟨1,2,3,1,0⟩,⟨1,2,3,1,1⟩,⟨1,2,3,2,0⟩,⟨1,2,3,2,1⟩,⟨1,3,3,0,0⟩,⟨1,3,3,0,1⟩,⟨1,3,3,1,0⟩,⟨1,3,3,1,1⟩,⟨1,4,3,0,1⟩,⟨1,1,4,0,0⟩,⟨1,1,4,1,0⟩,⟨1,2,4,0,0⟩,⟨1,2,4,0,1⟩,⟨2,4,0,0,0⟩,⟨2,5,0,0,0⟩,⟨2,5,0,0,1⟩,⟨2,6,0,0,0⟩,⟨2,6,0,0,1⟩,⟨2,7,0,0,1⟩,⟨2,3,1,0,0⟩,⟨2,3,1,1,0⟩,⟨2,4,1,0,0⟩,⟨2,4,1,0,1⟩,⟨2,4,1,1,0⟩,⟨2,4,1,1,1⟩,⟨2,5,1,0,0⟩,⟨2,5,1,0,1⟩,⟨2,5,1,1,0⟩,⟨2,5,1,1,1⟩,⟨2,6,1,0,1⟩,⟨2,6,1,1,1⟩,⟨2,2,2,0,0⟩,⟨2,2,2,1,0⟩,⟨2,2,2,2,0⟩,⟨2,3,2,0,0⟩,⟨2,3,2,0,1⟩,⟨2,3,2,1,0⟩,⟨2,3,2,1,1⟩,⟨2,3,2,2,0⟩,⟨2,3,2,2,1⟩,⟨2,4,2,0,0⟩,⟨2,4,2,0,1⟩,⟨2,4,2,1,0⟩,⟨2,4,2,1,1⟩,⟨2,5,2,0,1⟩,⟨2,1,3,0,0⟩,⟨2,1,3,1,0⟩,⟨2,1,3,2,0⟩,⟨2,2,3,0,0⟩,⟨2,2,3,0,1⟩,⟨2,2,3,1,0⟩,⟨2,2,3,1,1⟩,⟨2,3,3,0,0⟩,⟨2,3,3,0,1⟩,⟨2,1,4,0,0⟩,⟨3,4,0,0,0⟩,⟨3,5,0,0,0⟩,⟨3,5,0,0,1⟩,⟨3,6,0,0,0⟩,⟨3,6,0,0,1⟩,⟨3,3,1,0,0⟩,⟨3,3,1,1,0⟩,⟨3,4,1,0,0⟩,⟨3,4,1,0,1⟩,⟨3,4,1,1,0⟩,⟨3,4,1,1,1⟩,⟨3,5,1,0,0⟩,⟨3,5,1,0,1⟩,⟨3,5,1,1,0⟩,⟨3,5,1,1,1⟩,⟨3,6,1,0,1⟩,⟨3,2,2,0,0⟩,⟨3,2,2,1,0⟩,⟨3,2,2,2,0⟩,⟨3,3,2,0,0⟩,⟨3,3,2,0,1⟩,⟨3,3,2,1,0⟩,⟨3,3,2,1,1⟩,⟨3,4,2,0,0⟩,⟨3,4,2,0,1⟩,⟨3,1,3,0,0⟩,⟨3,1,3,1,0⟩,⟨3,2,3,0,0⟩,⟨3,2,3,0,1⟩,⟨4,4,0,0,0⟩,⟨4,5,0,0,0⟩,⟨4,5,0,0,1⟩,⟨4,3,1,0,0⟩,⟨4,3,1,1,0⟩,⟨4,4,1,0,0⟩,⟨4,4,1,0,1⟩,⟨4,4,1,1,0⟩,⟨4,4,1,1,1⟩,⟨4,5,1,0,0⟩,⟨4,5,1,0,1⟩,⟨4,2,2,0,0⟩,⟨4,2,2,1,0⟩,⟨4,3,2,0,0⟩,⟨4,3,2,0,1⟩,⟨4,1,3,0,0⟩,⟨5,4,0,0,0⟩,⟨5,3,1,0,0⟩,⟨5,3,1,1,0⟩,⟨5,4,1,0,0⟩,⟨5,4,1,0,1⟩,⟨5,2,2,0,0⟩,⟨6,3,1,0,0⟩]
private def v1Full : List V1Rec := [⟨0,0,3,0,0⟩,⟨0,0,3,0,1⟩,⟨0,0,3,0,2⟩,⟨0,0,3,1,0⟩,⟨0,0,3,1,1⟩,⟨0,0,3,1,2⟩,⟨0,0,3,2,0⟩,⟨0,0,3,2,1⟩,⟨0,0,3,2,2⟩,⟨0,1,3,0,0⟩,⟨0,1,3,0,1⟩,⟨0,1,3,0,2⟩,⟨0,1,3,0,3⟩,⟨0,1,3,1,0⟩,⟨0,1,3,1,1⟩,⟨0,1,3,1,2⟩,⟨0,1,3,1,3⟩,⟨0,1,3,2,0⟩,⟨0,1,3,2,1⟩,⟨0,1,3,2,2⟩,⟨0,1,3,2,3⟩,⟨0,2,3,0,1⟩,⟨0,2,3,0,2⟩,⟨0,2,3,0,3⟩,⟨0,2,3,1,1⟩,⟨0,2,3,1,2⟩,⟨0,2,3,1,3⟩,⟨0,2,3,2,1⟩,⟨0,2,3,2,2⟩,⟨0,2,3,2,3⟩,⟨0,3,3,0,2⟩,⟨0,3,3,0,3⟩,⟨0,3,3,1,2⟩,⟨0,3,3,1,3⟩,⟨0,3,3,2,2⟩,⟨0,3,3,2,3⟩,⟨0,4,3,0,3⟩,⟨0,4,3,1,3⟩,⟨0,0,4,0,0⟩,⟨0,0,4,0,1⟩,⟨0,0,4,0,2⟩,⟨0,0,4,0,3⟩,⟨0,0,4,1,0⟩,⟨0,0,4,1,1⟩,⟨0,0,4,1,2⟩,⟨0,0,4,1,3⟩,⟨0,0,4,2,0⟩,⟨0,0,4,2,1⟩,⟨0,0,4,2,2⟩,⟨0,0,4,2,3⟩,⟨0,0,4,3,0⟩,⟨0,0,4,3,1⟩,⟨0,0,4,3,2⟩,⟨0,0,4,3,3⟩,⟨0,1,4,0,1⟩,⟨0,1,4,0,2⟩,⟨0,1,4,0,3⟩,⟨0,1,4,1,1⟩,⟨0,1,4,1,2⟩,⟨0,1,4,1,3⟩,⟨0,1,4,2,1⟩,⟨0,1,4,2,2⟩,⟨0,1,4,2,3⟩,⟨0,2,4,0,2⟩,⟨0,2,4,0,3⟩,⟨0,2,4,1,2⟩,⟨0,2,4,1,3⟩,⟨0,3,4,0,3⟩,⟨0,0,5,0,1⟩,⟨0,0,5,0,2⟩,⟨0,0,5,0,3⟩,⟨0,0,5,1,1⟩,⟨0,0,5,1,2⟩,⟨0,0,5,1,3⟩,⟨0,1,5,0,2⟩,⟨0,1,5,0,3⟩,⟨1,0,3,0,0⟩,⟨1,0,3,0,1⟩,⟨1,0,3,0,2⟩,⟨1,0,3,1,0⟩,⟨1,0,3,1,1⟩,⟨1,0,3,1,2⟩,⟨1,0,3,2,0⟩,⟨1,0,3,2,1⟩,⟨1,0,3,2,2⟩,⟨1,1,3,0,0⟩,⟨1,1,3,0,1⟩,⟨1,1,3,0,2⟩,⟨1,1,3,0,3⟩,⟨1,1,3,1,0⟩,⟨1,1,3,1,1⟩,⟨1,1,3,1,2⟩,⟨1,1,3,1,3⟩,⟨1,1,3,2,0⟩,⟨1,1,3,2,1⟩,⟨1,1,3,2,2⟩,⟨1,1,3,2,3⟩,⟨1,2,3,0,1⟩,⟨1,2,3,0,2⟩,⟨1,2,3,0,3⟩,⟨1,2,3,1,1⟩,⟨1,2,3,1,2⟩,⟨1,2,3,1,3⟩,⟨1,2,3,2,1⟩,⟨1,2,3,2,2⟩,⟨1,2,3,2,3⟩,⟨1,3,3,0,2⟩,⟨1,3,3,0,3⟩,⟨1,3,3,1,2⟩,⟨1,3,3,1,3⟩,⟨1,4,3,0,3⟩,⟨1,0,4,0,0⟩,⟨1,0,4,0,1⟩,⟨1,0,4,0,2⟩,⟨1,0,4,0,3⟩,⟨1,0,4,1,0⟩,⟨1,0,4,1,1⟩,⟨1,0,4,1,2⟩,⟨1,0,4,1,3⟩,⟨1,0,4,2,0⟩,⟨1,0,4,2,1⟩,⟨1,0,4,2,2⟩,⟨1,0,4,2,3⟩,⟨1,1,4,0,1⟩,⟨1,1,4,0,2⟩,⟨1,1,4,0,3⟩,⟨1,1,4,1,1⟩,⟨1,1,4,1,2⟩,⟨1,1,4,1,3⟩,⟨1,2,4,0,2⟩,⟨1,2,4,0,3⟩,⟨1,0,5,0,1⟩,⟨1,0,5,0,2⟩,⟨1,0,5,0,3⟩,⟨2,0,3,0,0⟩,⟨2,0,3,0,1⟩,⟨2,0,3,0,2⟩,⟨2,0,3,1,0⟩,⟨2,0,3,1,1⟩,⟨2,0,3,1,2⟩,⟨2,0,3,2,0⟩,⟨2,0,3,2,1⟩,⟨2,0,3,2,2⟩,⟨2,1,3,0,0⟩,⟨2,1,3,0,1⟩,⟨2,1,3,0,2⟩,⟨2,1,3,0,3⟩,⟨2,1,3,1,0⟩,⟨2,1,3,1,1⟩,⟨2,1,3,1,2⟩,⟨2,1,3,1,3⟩,⟨2,1,3,2,0⟩,⟨2,1,3,2,1⟩,⟨2,1,3,2,2⟩,⟨2,1,3,2,3⟩,⟨2,2,3,0,1⟩,⟨2,2,3,0,2⟩,⟨2,2,3,0,3⟩,⟨2,2,3,1,1⟩,⟨2,2,3,1,2⟩,⟨2,2,3,1,3⟩,⟨2,3,3,0,2⟩,⟨2,3,3,0,3⟩,⟨2,0,4,0,0⟩,⟨2,0,4,0,1⟩,⟨2,0,4,0,2⟩,⟨2,0,4,0,3⟩,⟨2,0,4,1,0⟩,⟨2,0,4,1,1⟩,⟨2,0,4,1,2⟩,⟨2,0,4,1,3⟩,⟨2,1,4,0,1⟩,⟨2,1,4,0,2⟩,⟨2,1,4,0,3⟩,⟨3,0,3,0,0⟩,⟨3,0,3,0,1⟩,⟨3,0,3,0,2⟩,⟨3,0,3,1,0⟩,⟨3,0,3,1,1⟩,⟨3,0,3,1,2⟩,⟨3,0,3,2,0⟩,⟨3,0,3,2,1⟩,⟨3,0,3,2,2⟩,⟨3,1,3,0,0⟩,⟨3,1,3,0,1⟩,⟨3,1,3,0,2⟩,⟨3,1,3,0,3⟩,⟨3,1,3,1,0⟩,⟨3,1,3,1,1⟩,⟨3,1,3,1,2⟩,⟨3,1,3,1,3⟩,⟨3,2,3,0,1⟩,⟨3,2,3,0,2⟩,⟨3,2,3,0,3⟩,⟨3,0,4,0,0⟩,⟨3,0,4,0,1⟩,⟨3,0,4,0,2⟩,⟨3,0,4,0,3⟩,⟨4,0,3,0,0⟩,⟨4,0,3,0,1⟩,⟨4,0,3,0,2⟩,⟨4,0,3,1,0⟩,⟨4,0,3,1,1⟩,⟨4,0,3,1,2⟩,⟨4,1,3,0,0⟩,⟨4,1,3,0,1⟩,⟨4,1,3,0,2⟩,⟨4,1,3,0,3⟩,⟨5,0,3,0,0⟩,⟨5,0,3,0,1⟩,⟨5,0,3,0,2⟩]
private def v2Full : List V2Rec := [⟨1,0,0,0,0⟩,⟨1,0,1,0,0⟩,⟨1,0,1,1,0⟩,⟨1,0,2,0,0⟩,⟨1,0,2,1,0⟩,⟨1,0,2,2,0⟩,⟨1,0,3,0,0⟩,⟨1,0,3,1,0⟩,⟨1,0,3,2,0⟩,⟨1,0,3,3,0⟩,⟨1,1,0,0,0⟩,⟨1,1,0,0,1⟩,⟨1,1,1,0,0⟩,⟨1,1,1,0,1⟩,⟨1,1,1,1,0⟩,⟨1,1,1,1,1⟩,⟨1,1,2,0,0⟩,⟨1,1,2,0,1⟩,⟨1,1,2,1,0⟩,⟨1,1,2,1,1⟩,⟨1,1,2,2,0⟩,⟨1,1,2,2,1⟩,⟨1,1,3,0,0⟩,⟨1,1,3,0,1⟩,⟨1,1,3,1,0⟩,⟨1,1,3,1,1⟩,⟨1,1,3,2,0⟩,⟨1,1,3,2,1⟩,⟨1,1,3,3,0⟩,⟨1,1,3,3,1⟩,⟨1,1,4,0,0⟩,⟨1,1,4,1,0⟩,⟨1,1,4,2,0⟩,⟨1,2,0,0,0⟩,⟨1,2,0,0,1⟩,⟨1,2,1,0,0⟩,⟨1,2,1,0,1⟩,⟨1,2,1,1,0⟩,⟨1,2,1,1,1⟩,⟨1,2,2,0,0⟩,⟨1,2,2,0,1⟩,⟨1,2,2,1,0⟩,⟨1,2,2,1,1⟩,⟨1,2,2,2,0⟩,⟨1,2,2,2,1⟩,⟨1,2,3,0,0⟩,⟨1,2,3,0,1⟩,⟨1,2,3,1,0⟩,⟨1,2,3,1,1⟩,⟨1,2,3,2,0⟩,⟨1,2,3,2,1⟩,⟨1,2,4,0,0⟩,⟨1,2,4,0,1⟩,⟨1,2,4,1,0⟩,⟨1,2,4,1,1⟩,⟨1,2,5,0,0⟩,⟨1,3,0,0,0⟩,⟨1,3,0,0,1⟩,⟨1,3,1,0,0⟩,⟨1,3,1,0,1⟩,⟨1,3,1,1,0⟩,⟨1,3,1,1,1⟩,⟨1,3,2,0,0⟩,⟨1,3,2,0,1⟩,⟨1,3,2,1,0⟩,⟨1,3,2,1,1⟩,⟨1,3,2,2,0⟩,⟨1,3,2,2,1⟩,⟨1,3,3,0,0⟩,⟨1,3,3,0,1⟩,⟨1,3,3,1,0⟩,⟨1,3,3,1,1⟩,⟨1,3,4,0,0⟩,⟨1,3,4,0,1⟩,⟨1,4,0,0,1⟩,⟨1,4,1,0,1⟩,⟨1,4,1,1,1⟩,⟨1,4,2,0,1⟩,⟨1,4,2,1,1⟩,⟨1,4,3,0,1⟩,⟨2,0,0,0,0⟩,⟨2,0,1,0,0⟩,⟨2,0,1,1,0⟩,⟨2,0,2,0,0⟩,⟨2,0,2,1,0⟩,⟨2,0,2,2,0⟩,⟨2,0,3,0,0⟩,⟨2,0,3,1,0⟩,⟨2,0,3,2,0⟩,⟨2,0,3,3,0⟩,⟨2,1,0,0,0⟩,⟨2,1,0,0,1⟩,⟨2,1,1,0,0⟩,⟨2,1,1,0,1⟩,⟨2,1,1,1,0⟩,⟨2,1,1,1,1⟩,⟨2,1,2,0,0⟩,⟨2,1,2,0,1⟩,⟨2,1,2,1,0⟩,⟨2,1,2,1,1⟩,⟨2,1,2,2,0⟩,⟨2,1,2,2,1⟩,⟨2,1,3,0,0⟩,⟨2,1,3,0,1⟩,⟨2,1,3,1,0⟩,⟨2,1,3,1,1⟩,⟨2,1,3,2,0⟩,⟨2,1,3,2,1⟩,⟨2,1,4,0,0⟩,⟨2,1,4,1,0⟩,⟨2,2,0,0,0⟩,⟨2,2,0,0,1⟩,⟨2,2,1,0,0⟩,⟨2,2,1,0,1⟩,⟨2,2,1,1,0⟩,⟨2,2,1,1,1⟩,⟨2,2,2,0,0⟩,⟨2,2,2,0,1⟩,⟨2,2,2,1,0⟩,⟨2,2,2,1,1⟩,⟨2,2,2,2,0⟩,⟨2,2,2,2,1⟩,⟨2,2,3,0,0⟩,⟨2,2,3,0,1⟩,⟨2,2,3,1,0⟩,⟨2,2,3,1,1⟩,⟨2,2,4,0,0⟩,⟨2,2,4,0,1⟩,⟨2,3,0,0,0⟩,⟨2,3,0,0,1⟩,⟨2,3,1,0,0⟩,⟨2,3,1,0,1⟩,⟨2,3,1,1,0⟩,⟨2,3,1,1,1⟩,⟨2,3,2,0,0⟩,⟨2,3,2,0,1⟩,⟨2,3,2,1,0⟩,⟨2,3,2,1,1⟩,⟨2,3,3,0,0⟩,⟨2,3,3,0,1⟩,⟨2,4,0,0,1⟩,⟨2,4,1,0,1⟩,⟨2,4,1,1,1⟩,⟨2,4,2,0,1⟩,⟨3,0,0,0,0⟩,⟨3,0,1,0,0⟩,⟨3,0,1,1,0⟩,⟨3,0,2,0,0⟩,⟨3,0,2,1,0⟩,⟨3,0,2,2,0⟩,⟨3,0,3,0,0⟩,⟨3,0,3,1,0⟩,⟨3,0,3,2,0⟩,⟨3,1,0,0,0⟩,⟨3,1,0,0,1⟩,⟨3,1,1,0,0⟩,⟨3,1,1,0,1⟩,⟨3,1,1,1,0⟩,⟨3,1,1,1,1⟩,⟨3,1,2,0,0⟩,⟨3,1,2,0,1⟩,⟨3,1,2,1,0⟩,⟨3,1,2,1,1⟩,⟨3,1,2,2,0⟩,⟨3,1,2,2,1⟩,⟨3,1,3,0,0⟩,⟨3,1,3,0,1⟩,⟨3,1,3,1,0⟩,⟨3,1,3,1,1⟩,⟨3,1,4,0,0⟩,⟨3,2,0,0,0⟩,⟨3,2,0,0,1⟩,⟨3,2,1,0,0⟩,⟨3,2,1,0,1⟩,⟨3,2,1,1,0⟩,⟨3,2,1,1,1⟩,⟨3,2,2,0,0⟩,⟨3,2,2,0,1⟩,⟨3,2,2,1,0⟩,⟨3,2,2,1,1⟩,⟨3,2,3,0,0⟩,⟨3,2,3,0,1⟩,⟨3,3,0,0,0⟩,⟨3,3,0,0,1⟩,⟨3,3,1,0,0⟩,⟨3,3,1,0,1⟩,⟨3,3,1,1,0⟩,⟨3,3,1,1,1⟩,⟨3,3,2,0,0⟩,⟨3,3,2,0,1⟩,⟨3,4,1,0,1⟩,⟨4,0,0,0,0⟩,⟨4,0,1,0,0⟩,⟨4,0,1,1,0⟩,⟨4,0,2,0,0⟩,⟨4,0,2,1,0⟩,⟨4,0,2,2,0⟩,⟨4,0,3,0,0⟩,⟨4,0,3,1,0⟩,⟨4,1,0,0,0⟩,⟨4,1,0,0,1⟩,⟨4,1,1,0,0⟩,⟨4,1,1,0,1⟩,⟨4,1,1,1,0⟩,⟨4,1,1,1,1⟩,⟨4,1,2,0,0⟩,⟨4,1,2,0,1⟩,⟨4,1,2,1,0⟩,⟨4,1,2,1,1⟩,⟨4,1,3,0,0⟩,⟨4,1,3,0,1⟩,⟨4,2,0,0,0⟩,⟨4,2,0,0,1⟩,⟨4,2,1,0,0⟩,⟨4,2,1,0,1⟩,⟨4,2,1,1,0⟩,⟨4,2,1,1,1⟩,⟨4,2,2,0,0⟩,⟨4,2,2,0,1⟩,⟨4,3,1,0,0⟩,⟨4,3,1,0,1⟩,⟨5,0,0,0,0⟩,⟨5,0,1,0,0⟩,⟨5,0,1,1,0⟩,⟨5,0,2,0,0⟩,⟨5,0,2,1,0⟩,⟨5,0,3,0,0⟩,⟨5,1,0,0,0⟩,⟨5,1,0,0,1⟩,⟨5,1,1,0,0⟩,⟨5,1,1,0,1⟩,⟨5,1,1,1,0⟩,⟨5,1,1,1,1⟩,⟨5,1,2,0,0⟩,⟨5,1,2,0,1⟩,⟨5,2,1,0,0⟩,⟨5,2,1,0,1⟩,⟨6,0,1,0,0⟩,⟨6,0,1,1,0⟩,⟨6,0,2,0,0⟩,⟨6,1,1,0,0⟩,⟨6,1,1,0,1⟩]

private lemma v0Full_eq : genV0Raw 4 11 = v0Full := by decide +kernel
private lemma v1Full_eq : genV1Raw 4 = v1Full := by decide +kernel
private lemma v2Full_eq : genV2Raw 4 11 = v2Full := by decide +kernel

private def genV0 (qM Nc0 : Nat) : List V0Rec :=
  v0Full.filter (fun s => Nat.ble s.qd qM && (s.uc0 == 1 || Nat.ble s.r Nc0))

private def genV1 (qM : Nat) : List V1Rec :=
  v1Full.filter (fun s => Nat.ble s.qd qM)

private def genV2 (qM Nc0 : Nat) : List V2Rec :=
  v2Full.filter (fun s => Nat.ble s.qd qM && (s.uc0 == 1 || Nat.ble (s.r - 1) Nc0))

private lemma mem_genV0 {qM Nc0 : Nat} (s : V0Rec)
    (hr : s.r ≤ 6) (htd : s.td ≤ 5) (hac1 : 1 ≤ s.ac) (hac : s.ac + s.td ≤ 7)
    (h1 : s.r + s.ac ≤ 9) (h2 : s.r + s.ac + 2 * s.td ≤ 11)
    (h630 : ¬(s.r = 6 ∧ s.ac = 3 ∧ s.td = 0))
    (huO1 : 4 ≤ s.ac + s.td)
    (hd4 : s.r = 0 ∨ s.r + s.ac + s.td ≥ 4)
    (hqd : s.qd ≤ min s.td (min qM (11 - s.r - s.ac - 2 * s.td)))
    (huc0 : s.uc0 = 0 ∨ s.uc0 = 1)
    (hc1 : s.uc0 = 1 → s.ac + s.td ≥ 5 ∧ s.ac ≥ 2)
    (hc0 : s.uc0 = 0 → s.ac + s.td ≠ 7 ∧ s.r ≤ Nc0) :
    s ∈ genV0 qM Nc0 := by
  have hfull : s ∈ v0Full := by
    rw [← v0Full_eq]
    exact mem_genV0Raw s hr htd hac1 hac h1 h2 h630 huO1 hd4 (by omega) huc0 hc1 (fun h0 => ⟨(hc0 h0).1, by omega⟩)
  rw [genV0, List.mem_filter]
  refine ⟨hfull, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq]
  exact ⟨by omega, huc0.elim (fun h0 => Or.inr (hc0 h0).2) Or.inl⟩

private lemma mem_genV1 {qM : Nat} (s : V1Rec)
    (hr : s.r ≤ 6) (htd3 : 3 ≤ s.td) (htd5 : s.td ≤ 5) (hac : s.ac + s.td ≤ 7)
    (h1 : s.r + s.ac ≤ 9) (h2 : s.r + s.ac + 2 * s.td ≤ 11)
    (h630 : ¬(s.r = 6 ∧ s.ac = 3 ∧ s.td = 0))
    (hd4 : s.r = 0 ∨ s.r + s.ac + s.td ≥ 4)
    (hqd : s.qd ≤ min (s.td - 1) (min qM (11 - s.r - s.ac - 2 * s.td)))
    (huF : s.uF ≤ 3) (huO1 : s.uF + 1 ≤ s.ac + s.td) (huO4 : s.ac + s.td ≤ s.uF + 4) :
    s ∈ genV1 qM := by
  have hfull : s ∈ v1Full := by
    rw [← v1Full_eq]
    exact mem_genV1Raw s hr htd3 htd5 hac h1 h2 h630 hd4 (by omega) huF huO1 huO4
  rw [genV1, List.mem_filter]
  exact ⟨hfull, Nat.ble_eq.mpr (by omega)⟩

private lemma mem_genV2 {qM Nc0 : Nat} (s : V2Rec)
    (hr1 : 1 ≤ s.r) (hr6 : s.r ≤ 6) (huO : s.uO ≤ 4) (hru : s.r + s.uO ≤ 7)
    (htd : s.td ≤ min (3 + s.uO) (8 - s.r - s.uO))
    (h1 : s.r + (3 + s.uO - s.td) ≤ 9)
    (h630 : ¬(s.r = 6 ∧ 3 + s.uO - s.td = 3 ∧ s.td = 0))
    (hqd : s.qd ≤ min s.td (min qM (8 - s.r - s.uO - s.td)))
    (huc0 : s.uc0 = 0 ∨ s.uc0 = 1)
    (hc1 : s.uc0 = 1 → s.uO ≥ 1 ∧ 3 + s.uO - s.td ≥ 1)
    (hc0 : s.uc0 = 0 → s.uO ≠ 4 ∧ s.r - 1 ≤ Nc0) :
    s ∈ genV2 qM Nc0 := by
  have hfull : s ∈ v2Full := by
    rw [← v2Full_eq]
    exact mem_genV2Raw s hr1 hr6 huO hru htd h1 h630 (by omega) huc0 hc1 (fun h0 => ⟨(hc0 h0).1, by omega⟩)
  rw [genV2, List.mem_filter]
  refine ⟨hfull, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq]
  exact ⟨by omega, huc0.elim (fun h0 => Or.inr (hc0 h0).2) Or.inl⟩

end SubA2Farkas

/- === SubA2ColorLists === -/

/- Exact static color tables vFAll (53), vOAll (200), vC0All (19) for SubA2 c0=1. -/

namespace SubA2Farkas

private def vFAll : List V3Rec := [
  ⟨1, 2, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 2, 1, 0, 0, 0, 4⟩,
  ⟨1, 2, 0, 2, 1, 0, 0, 0, 0, 1, 1, 3, 1, 2, 0, 0, 1, 3⟩,
  ⟨1, 2, 0, 2, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 3⟩,
  ⟨1, 2, 0, 3, 1, 0, 0, 0, 1, 2, 1, 1, 0, 1, 0, 1, 2, 3⟩,
  ⟨1, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 4, 2, 2, 0, 0, 0, 2⟩,
  ⟨1, 2, 0, 2, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 2⟩,
  ⟨1, 2, 0, 3, 1, 0, 0, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1⟩,
  ⟨1, 2, 0, 4, 1, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 3, 0, 1⟩,
  ⟨1, 2, 0, 3, 1, 0, 0, 0, 0, 1, 0, 4, 1, 1, 0, 0, 1, 1⟩,
  ⟨1, 2, 0, 4, 1, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 1, 2, 1⟩,
  ⟨1, 2, 0, 4, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0, 0, 1, 1, 0⟩,
  ⟨1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 3, 3, 3, 0, 0, 0, 3⟩,
  ⟨1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 3, 1, 0, 0, 0, 3⟩,
  ⟨1, 1, 1, 2, 1, 1, 1, 0, 0, 1, 0, 4, 2, 2, 0, 0, 1, 1⟩,
  ⟨1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0, 2, 2, 0, 0, 0, 1, 1⟩,
  ⟨1, 1, 1, 3, 1, 2, 1, 0, 1, 2, 0, 3, 1, 1, 0, 1, 2, 0⟩,
  ⟨1, 1, 1, 4, 1, 3, 1, 0, 3, 3, 0, 0, 0, 0, 0, 3, 3, 0⟩,
  ⟨1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 2, 0, 0, 0, 1, 7⟩,
  ⟨1, 2, 2, 3, 1, 2, 1, 0, 1, 2, 3, 3, 1, 1, 0, 1, 2, 6⟩,
  ⟨1, 2, 2, 4, 1, 3, 1, 0, 3, 3, 3, 0, 0, 0, 0, 3, 3, 6⟩,
  ⟨1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 4, 3, 3, 0, 0, 0, 0, 6⟩,
  ⟨1, 2, 2, 3, 1, 2, 1, 0, 1, 0, 1, 5, 3, 1, 0, 1, 0, 4⟩,
  ⟨1, 2, 2, 4, 1, 3, 1, 0, 3, 0, 1, 3, 3, 0, 0, 3, 0, 3⟩,
  ⟨1, 2, 2, 3, 1, 2, 1, 0, 0, 1, 1, 6, 2, 1, 0, 0, 1, 4⟩,
  ⟨1, 2, 2, 4, 1, 3, 1, 0, 1, 2, 1, 5, 1, 0, 0, 1, 2, 3⟩,
  ⟨1, 2, 2, 4, 1, 3, 1, 0, 1, 1, 0, 6, 2, 0, 0, 1, 1, 2⟩,
  ⟨2, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 2, 2, 0, 0, 0, 1⟩,
  ⟨2, 1, 0, 1, 1, 0, 0, 2, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1⟩,
  ⟨2, 1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0, 1, 0⟩,
  ⟨2, 1, 0, 3, 1, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0, 1, 2, 0⟩,
  ⟨2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 3, 0, 2, 0, 0, 0, 0, 7⟩,
  ⟨2, 2, 1, 2, 1, 0, 0, 1, 0, 2, 3, 2, 1, 1, 0, 0, 1, 6⟩,
  ⟨2, 2, 1, 3, 1, 0, 0, 1, 1, 3, 3, 0, 0, 0, 0, 1, 2, 6⟩,
  ⟨2, 2, 1, 1, 1, 0, 1, 2, 1, 1, 4, 0, 3, 0, 0, 0, 0, 6⟩,
  ⟨2, 2, 1, 2, 2, 0, 1, 1, 1, 0, 1, 1, 5, 1, 0, 0, 0, 4⟩,
  ⟨2, 2, 1, 2, 1, 0, 1, 1, 0, 1, 1, 3, 3, 1, 0, 0, 0, 4⟩,
  ⟨2, 2, 1, 3, 2, 0, 1, 0, 0, 1, 1, 3, 4, 2, 0, 0, 1, 3⟩,
  ⟨2, 2, 1, 3, 2, 0, 1, 1, 1, 1, 1, 1, 4, 0, 0, 0, 1, 3⟩,
  ⟨2, 2, 1, 3, 1, 0, 1, 1, 1, 1, 1, 2, 3, 0, 0, 1, 0, 3⟩,
  ⟨2, 2, 1, 4, 2, 0, 1, 0, 1, 2, 1, 1, 3, 1, 0, 1, 2, 3⟩,
  ⟨2, 2, 1, 2, 1, 1, 0, 1, 0, 1, 1, 4, 2, 1, 0, 0, 0, 4⟩,
  ⟨2, 2, 1, 3, 1, 1, 0, 1, 0, 2, 1, 4, 1, 0, 0, 0, 1, 3⟩,
  ⟨2, 2, 1, 2, 1, 1, 1, 1, 0, 2, 1, 3, 2, 1, 0, 0, 1, 4⟩,
  ⟨2, 2, 1, 3, 2, 1, 1, 0, 0, 1, 0, 4, 4, 2, 0, 0, 1, 2⟩,
  ⟨2, 2, 1, 3, 2, 1, 1, 1, 1, 1, 0, 2, 4, 0, 0, 0, 1, 2⟩,
  ⟨2, 2, 1, 3, 1, 1, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 1, 2⟩,
  ⟨2, 2, 1, 4, 2, 1, 1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 2, 1⟩,
  ⟨2, 2, 1, 5, 2, 1, 1, 0, 1, 3, 0, 2, 2, 0, 0, 1, 3, 1⟩,
  ⟨2, 2, 1, 3, 1, 2, 0, 1, 1, 1, 0, 4, 2, 0, 0, 1, 0, 2⟩,
  ⟨2, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 2, 1, 0, 0, 1, 2, 3⟩,
  ⟨2, 2, 1, 4, 2, 2, 1, 0, 1, 2, 0, 3, 3, 1, 0, 1, 2, 1⟩,
  ⟨2, 2, 1, 5, 2, 2, 1, 0, 1, 3, 0, 3, 2, 0, 0, 1, 3, 0⟩,
  ⟨2, 2, 1, 5, 2, 3, 1, 0, 3, 3, 0, 0, 2, 0, 0, 3, 3, 1⟩
]

private def vOAll : List V4Rec := [
  ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 0, 4, 0, 0, 1, 0, 0, 2, 0, 0, 0, 3⟩,
  ⟨1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 3, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 1, 3, 0, 0, 1, 1, 0, 3, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 2, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 1, 3, 0, 0, 1, 0, 1, 2, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 2, 0, 0, 1, 1, 1, 0, 2, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 1, 1, 3, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 2, 2, 0, 1, 1, 1, 0, 2, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 2, 4, 0, 0, 1, 1, 1, 3, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 2, 4, 0, 1, 1, 1, 0, 2, 0, 0, 0, 3⟩,
  ⟨1, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 2, 2, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 2, 2, 1, 0, 1, 0, 0, 2, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 2, 4, 0, 0, 1, 0, 2, 2, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 2, 4, 1, 0, 1, 0, 0, 2, 0, 0, 0, 3⟩,
  ⟨1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 1, 1, 2, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 3, 1, 1, 0, 1, 1, 0, 3, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 3, 3, 0, 0, 1, 1, 2, 3, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 0, 3, 3, 0, 1, 1, 1, 1, 2, 0, 0, 0, 2⟩,
  ⟨1, 0, 1, 0, 0, 3, 3, 1, 0, 1, 1, 0, 3, 0, 0, 0, 2⟩,
  ⟨1, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0⟩,
  ⟨1, 0, 2, 0, 0, 0, 2, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1⟩,
  ⟨1, 0, 2, 0, 0, 0, 4, 0, 1, 1, 0, 1, 1, 0, 0, 1, 2⟩,
  ⟨1, 0, 2, 0, 0, 1, 1, 0, 1, 1, 1, 1, 2, 0, 0, 1, 0⟩,
  ⟨1, 0, 2, 0, 0, 1, 3, 0, 1, 1, 1, 1, 2, 0, 0, 1, 1⟩,
  ⟨1, 0, 2, 0, 0, 1, 5, 0, 1, 1, 1, 1, 2, 0, 0, 1, 2⟩,
  ⟨1, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 0, 1, 0⟩,
  ⟨1, 0, 2, 0, 0, 1, 3, 0, 1, 1, 0, 2, 1, 0, 0, 1, 1⟩,
  ⟨1, 0, 2, 0, 0, 1, 5, 0, 1, 1, 0, 2, 1, 0, 0, 1, 2⟩,
  ⟨1, 0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 0⟩,
  ⟨1, 0, 2, 0, 0, 2, 2, 0, 1, 1, 1, 2, 2, 0, 0, 1, 0⟩,
  ⟨1, 0, 2, 0, 0, 2, 2, 0, 2, 1, 1, 1, 1, 0, 0, 1, 1⟩,
  ⟨1, 0, 2, 0, 0, 2, 4, 0, 1, 1, 1, 2, 2, 0, 0, 1, 1⟩,
  ⟨1, 0, 2, 0, 0, 2, 4, 0, 2, 1, 1, 1, 1, 0, 0, 1, 2⟩,
  ⟨1, 0, 3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 2, 0⟩,
  ⟨1, 0, 3, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 0, 1, 2, 1⟩,
  ⟨1, 0, 3, 0, 0, 0, 4, 1, 2, 1, 0, 0, 0, 0, 1, 2, 2⟩,
  ⟨1, 0, 3, 0, 0, 0, 6, 1, 2, 1, 0, 0, 0, 0, 1, 2, 3⟩,
  ⟨1, 0, 3, 0, 0, 1, 1, 1, 2, 1, 1, 0, 1, 0, 1, 2, 0⟩,
  ⟨1, 0, 3, 0, 0, 1, 3, 1, 2, 1, 1, 0, 1, 0, 1, 2, 1⟩,
  ⟨1, 0, 3, 0, 0, 1, 5, 1, 2, 1, 1, 0, 1, 0, 1, 2, 2⟩,
  ⟨1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 0, 2, 0, 0, 1, 0, 0, 3, 1, 0, 0, 4⟩,
  ⟨1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 4, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 1, 3, 0, 0, 1, 1, 0, 4, 1, 0, 0, 4⟩,
  ⟨1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 3, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 1, 3, 0, 0, 1, 0, 1, 3, 1, 0, 0, 4⟩,
  ⟨1, 1, 1, 0, 1, 2, 0, 0, 1, 1, 1, 0, 3, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 2, 2, 0, 0, 1, 1, 1, 4, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 2, 2, 0, 1, 1, 1, 0, 3, 1, 0, 0, 4⟩,
  ⟨1, 1, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 2, 2, 0, 0, 1, 0, 2, 3, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 2, 2, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4⟩,
  ⟨1, 1, 1, 0, 1, 3, 1, 0, 1, 1, 1, 1, 3, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 3, 1, 1, 0, 1, 1, 0, 4, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 3, 3, 0, 0, 1, 1, 2, 4, 1, 0, 0, 3⟩,
  ⟨1, 1, 1, 0, 1, 3, 3, 0, 1, 1, 1, 1, 3, 1, 0, 0, 4⟩,
  ⟨1, 1, 1, 0, 1, 3, 3, 1, 0, 1, 1, 0, 4, 1, 0, 0, 4⟩,
  ⟨1, 1, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 2, 0, 0, 1, 1⟩,
  ⟨1, 1, 2, 1, 1, 0, 2, 0, 1, 1, 0, 2, 2, 0, 0, 1, 2⟩,
  ⟨1, 1, 2, 1, 1, 0, 4, 0, 1, 1, 0, 2, 2, 0, 0, 1, 3⟩,
  ⟨1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 2, 3, 0, 0, 1, 1⟩,
  ⟨1, 1, 2, 1, 1, 1, 3, 0, 1, 1, 1, 2, 3, 0, 0, 1, 2⟩,
  ⟨1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 3, 2, 0, 0, 1, 1⟩,
  ⟨1, 1, 2, 1, 1, 1, 3, 0, 1, 1, 0, 3, 2, 0, 0, 1, 2⟩,
  ⟨1, 1, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 2, 0, 0, 1, 1⟩,
  ⟨1, 1, 2, 1, 1, 2, 2, 0, 1, 1, 1, 3, 3, 0, 0, 1, 1⟩,
  ⟨1, 1, 2, 1, 1, 2, 2, 0, 2, 1, 1, 2, 2, 0, 0, 1, 2⟩,
  ⟨1, 1, 2, 1, 1, 2, 4, 0, 1, 1, 1, 3, 3, 0, 0, 1, 2⟩,
  ⟨1, 1, 2, 1, 1, 2, 4, 0, 2, 1, 1, 2, 2, 0, 0, 1, 3⟩,
  ⟨1, 1, 3, 2, 1, 0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 0⟩,
  ⟨1, 1, 3, 2, 1, 0, 2, 1, 2, 1, 0, 2, 1, 0, 1, 2, 1⟩,
  ⟨1, 1, 3, 2, 1, 0, 4, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2⟩,
  ⟨1, 1, 3, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 0, 1, 2, 0⟩,
  ⟨1, 1, 3, 2, 1, 1, 3, 1, 2, 1, 1, 2, 2, 0, 1, 2, 1⟩,
  ⟨1, 1, 3, 2, 1, 1, 5, 1, 2, 1, 1, 2, 2, 0, 1, 2, 2⟩,
  ⟨2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 4⟩,
  ⟨2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 3, 1, 0, 0, 4⟩,
  ⟨2, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 4⟩,
  ⟨2, 0, 1, 0, 0, 2, 0, 0, 1, 1, 1, 0, 2, 1, 0, 0, 4⟩,
  ⟨2, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 0, 0, 4⟩,
  ⟨2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 1, 1, 2, 1, 0, 0, 4⟩,
  ⟨2, 0, 1, 0, 0, 3, 1, 1, 0, 1, 1, 0, 3, 1, 0, 0, 4⟩,
  ⟨2, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 3⟩,
  ⟨2, 0, 2, 0, 0, 0, 2, 0, 1, 1, 0, 1, 1, 1, 0, 1, 4⟩,
  ⟨2, 0, 2, 0, 0, 1, 1, 0, 1, 1, 1, 1, 2, 1, 0, 1, 3⟩,
  ⟨2, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 2, 1, 1, 0, 1, 3⟩,
  ⟨2, 0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 1, 1, 1, 0, 1, 3⟩,
  ⟨2, 0, 2, 0, 0, 2, 2, 0, 1, 1, 1, 2, 2, 1, 0, 1, 3⟩,
  ⟨2, 0, 2, 0, 0, 2, 2, 0, 2, 1, 1, 1, 1, 1, 0, 1, 4⟩,
  ⟨2, 0, 3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 1, 1, 2, 3⟩,
  ⟨2, 0, 3, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 1, 1, 2, 4⟩,
  ⟨2, 0, 3, 0, 0, 1, 1, 1, 2, 1, 1, 0, 1, 1, 1, 2, 3⟩,
  ⟨2, 0, 3, 0, 0, 1, 3, 1, 2, 1, 1, 0, 1, 1, 1, 2, 4⟩,
  ⟨2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 4, 0, 0, 0, 3⟩,
  ⟨2, 0, 2, 0, 0, 1, 1, 0, 0, 2, 0, 1, 4, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 4, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 2, 4, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 2, 2, 1, 0, 2, 0, 0, 4, 0, 0, 0, 3⟩,
  ⟨2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 2, 2, 0, 0, 0, 3⟩,
  ⟨2, 0, 2, 0, 0, 1, 1, 0, 0, 1, 1, 2, 3, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 3, 2, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 2, 0, 0, 1, 1, 1, 2, 2, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 2, 2, 0, 0, 1, 1, 3, 3, 0, 0, 0, 2⟩,
  ⟨2, 0, 2, 0, 0, 2, 2, 0, 1, 1, 1, 2, 2, 0, 0, 0, 3⟩,
  ⟨2, 0, 3, 0, 0, 0, 0, 0, 1, 2, 0, 1, 3, 0, 0, 1, 1⟩,
  ⟨2, 0, 3, 0, 0, 0, 2, 0, 1, 2, 0, 1, 3, 0, 0, 1, 2⟩,
  ⟨2, 0, 3, 0, 0, 1, 1, 0, 1, 2, 0, 2, 3, 0, 0, 1, 1⟩,
  ⟨2, 0, 3, 0, 0, 1, 3, 0, 1, 2, 0, 2, 3, 0, 0, 1, 2⟩,
  ⟨2, 0, 3, 0, 0, 0, 0, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1⟩,
  ⟨2, 0, 3, 0, 0, 0, 2, 1, 0, 1, 0, 2, 2, 0, 1, 0, 2⟩,
  ⟨2, 0, 3, 0, 0, 1, 1, 1, 0, 1, 1, 2, 3, 0, 1, 0, 1⟩,
  ⟨2, 0, 3, 0, 0, 1, 3, 1, 0, 1, 1, 2, 3, 0, 1, 0, 2⟩,
  ⟨2, 0, 4, 0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 1, 2, 1⟩,
  ⟨2, 0, 4, 0, 0, 0, 2, 1, 2, 2, 0, 0, 2, 0, 1, 2, 2⟩,
  ⟨2, 0, 4, 0, 0, 0, 4, 1, 2, 2, 0, 0, 2, 0, 1, 2, 3⟩,
  ⟨2, 0, 3, 0, 0, 0, 0, 0, 1, 1, 0, 3, 1, 0, 0, 1, 1⟩,
  ⟨2, 0, 3, 0, 0, 0, 2, 0, 1, 1, 0, 3, 1, 0, 0, 1, 2⟩,
  ⟨2, 0, 3, 0, 0, 1, 1, 0, 1, 1, 1, 3, 2, 0, 0, 1, 1⟩,
  ⟨2, 0, 3, 0, 0, 1, 3, 0, 1, 1, 1, 3, 2, 0, 0, 1, 2⟩,
  ⟨2, 0, 4, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 0⟩,
  ⟨2, 0, 4, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 1⟩,
  ⟨2, 0, 4, 0, 0, 0, 4, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2⟩,
  ⟨2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 7⟩,
  ⟨2, 1, 1, 0, 0, 2, 0, 0, 1, 1, 1, 0, 2, 3, 0, 0, 7⟩,
  ⟨2, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 3, 0, 0, 7⟩,
  ⟨2, 1, 2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 3, 0, 1, 6⟩,
  ⟨2, 1, 2, 0, 0, 1, 1, 0, 1, 1, 1, 1, 2, 3, 0, 1, 6⟩,
  ⟨2, 1, 2, 0, 0, 1, 1, 0, 1, 1, 0, 2, 1, 3, 0, 1, 6⟩,
  ⟨2, 1, 2, 0, 0, 2, 0, 0, 2, 1, 1, 1, 1, 3, 0, 1, 6⟩,
  ⟨2, 1, 3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 3, 1, 2, 6⟩,
  ⟨2, 1, 3, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 3, 1, 2, 7⟩,
  ⟨2, 1, 3, 0, 0, 1, 1, 1, 2, 1, 1, 0, 1, 3, 1, 2, 6⟩,
  ⟨2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 3, 4, 0, 0, 6⟩,
  ⟨2, 1, 1, 0, 1, 2, 0, 0, 1, 1, 1, 0, 3, 4, 0, 0, 6⟩,
  ⟨2, 1, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 3, 4, 0, 0, 6⟩,
  ⟨2, 1, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 5, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 0, 1, 1, 1, 0, 0, 2, 0, 1, 5, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 0, 1, 2, 0, 1, 0, 2, 0, 0, 5, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 0, 1, 0, 0, 0, 0, 1, 0, 2, 3, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 2, 4, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 0, 1, 1, 1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 0, 1, 2, 0, 0, 1, 1, 1, 2, 3, 1, 0, 0, 4⟩,
  ⟨2, 1, 3, 0, 1, 0, 0, 0, 1, 2, 0, 1, 4, 1, 0, 1, 3⟩,
  ⟨2, 1, 3, 0, 1, 0, 2, 0, 1, 2, 0, 1, 4, 1, 0, 1, 4⟩,
  ⟨2, 1, 3, 0, 1, 1, 1, 0, 1, 2, 0, 2, 4, 1, 0, 1, 3⟩,
  ⟨2, 1, 3, 0, 1, 0, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0, 3⟩,
  ⟨2, 1, 3, 0, 1, 0, 2, 1, 0, 1, 0, 2, 3, 1, 1, 0, 4⟩,
  ⟨2, 1, 3, 0, 1, 1, 1, 1, 0, 1, 1, 2, 4, 1, 1, 0, 3⟩,
  ⟨2, 1, 4, 0, 1, 0, 0, 1, 2, 2, 0, 0, 3, 1, 1, 2, 3⟩,
  ⟨2, 1, 4, 0, 1, 0, 2, 1, 2, 2, 0, 0, 3, 1, 1, 2, 4⟩,
  ⟨2, 1, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 1, 0, 1, 1, 0, 0, 1, 1, 3, 3, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 1, 0, 1, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 4⟩,
  ⟨2, 1, 2, 1, 0, 2, 0, 0, 1, 1, 1, 3, 2, 1, 0, 0, 4⟩,
  ⟨2, 1, 3, 1, 0, 0, 0, 0, 1, 1, 0, 4, 1, 1, 0, 1, 3⟩,
  ⟨2, 1, 3, 1, 0, 0, 2, 0, 1, 1, 0, 4, 1, 1, 0, 1, 4⟩,
  ⟨2, 1, 3, 1, 0, 1, 1, 0, 1, 1, 1, 4, 2, 1, 0, 1, 3⟩,
  ⟨2, 1, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 2, 1, 0, 1, 4⟩,
  ⟨2, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 2, 3, 1, 0, 1, 4⟩,
  ⟨2, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 3, 2, 1, 0, 1, 4⟩,
  ⟨2, 1, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 2, 1, 0, 1, 4⟩,
  ⟨2, 1, 3, 1, 1, 0, 0, 0, 1, 2, 0, 2, 4, 0, 0, 1, 2⟩,
  ⟨2, 1, 3, 1, 1, 0, 2, 0, 1, 2, 0, 2, 4, 0, 0, 1, 3⟩,
  ⟨2, 1, 3, 1, 1, 1, 1, 0, 1, 2, 0, 3, 4, 0, 0, 1, 2⟩,
  ⟨2, 1, 3, 1, 1, 0, 0, 0, 1, 1, 0, 4, 2, 0, 0, 1, 2⟩,
  ⟨2, 1, 3, 1, 1, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 1, 3⟩,
  ⟨2, 1, 3, 1, 1, 1, 1, 0, 1, 1, 1, 4, 3, 0, 0, 1, 2⟩,
  ⟨2, 1, 4, 1, 1, 0, 0, 0, 2, 2, 0, 3, 3, 0, 0, 2, 1⟩,
  ⟨2, 1, 4, 1, 1, 0, 2, 0, 2, 2, 0, 3, 3, 0, 0, 2, 2⟩,
  ⟨2, 1, 3, 2, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 2⟩,
  ⟨2, 1, 3, 2, 0, 0, 2, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3⟩,
  ⟨2, 1, 3, 2, 0, 1, 1, 1, 0, 1, 1, 4, 3, 0, 1, 0, 2⟩,
  ⟨2, 1, 3, 2, 1, 0, 0, 1, 2, 1, 0, 2, 1, 1, 1, 2, 3⟩,
  ⟨2, 1, 3, 2, 1, 0, 2, 1, 2, 1, 0, 2, 1, 1, 1, 2, 4⟩,
  ⟨2, 1, 3, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 3⟩,
  ⟨2, 1, 4, 2, 1, 0, 0, 1, 2, 2, 0, 2, 3, 0, 1, 2, 1⟩,
  ⟨2, 1, 4, 2, 1, 0, 2, 1, 2, 2, 0, 2, 3, 0, 1, 2, 2⟩,
  ⟨2, 2, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 2, 3, 0, 1, 7⟩,
  ⟨2, 2, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 2, 3, 0, 1, 7⟩,
  ⟨2, 2, 3, 2, 1, 0, 0, 1, 2, 1, 0, 2, 1, 3, 1, 2, 6⟩,
  ⟨2, 2, 3, 2, 1, 1, 1, 1, 2, 1, 1, 2, 2, 3, 1, 2, 6⟩,
  ⟨2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 0, 6⟩,
  ⟨2, 2, 2, 0, 2, 2, 0, 1, 0, 2, 0, 0, 6, 4, 0, 0, 6⟩,
  ⟨2, 2, 2, 1, 1, 0, 0, 0, 0, 1, 0, 3, 3, 4, 0, 0, 6⟩,
  ⟨2, 2, 2, 1, 1, 2, 0, 0, 1, 1, 1, 3, 3, 4, 0, 0, 6⟩,
  ⟨2, 2, 3, 1, 2, 0, 0, 0, 1, 2, 0, 2, 5, 1, 0, 1, 4⟩,
  ⟨2, 2, 3, 1, 2, 1, 1, 0, 1, 2, 0, 3, 5, 1, 0, 1, 4⟩,
  ⟨2, 2, 3, 2, 1, 0, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 4⟩,
  ⟨2, 2, 3, 2, 1, 1, 1, 1, 0, 1, 1, 4, 4, 1, 1, 0, 4⟩,
  ⟨2, 2, 4, 2, 2, 0, 0, 1, 2, 2, 0, 2, 4, 1, 1, 2, 3⟩,
  ⟨2, 2, 4, 2, 2, 0, 2, 1, 2, 2, 0, 2, 4, 1, 1, 2, 4⟩,
  ⟨2, 2, 3, 2, 1, 0, 0, 0, 1, 1, 0, 5, 2, 1, 0, 1, 4⟩,
  ⟨2, 2, 3, 2, 1, 1, 1, 0, 1, 1, 1, 5, 3, 1, 0, 1, 4⟩,
  ⟨2, 2, 4, 2, 2, 0, 0, 0, 2, 2, 0, 4, 4, 0, 0, 2, 2⟩,
  ⟨2, 2, 4, 2, 2, 0, 2, 0, 2, 2, 0, 4, 4, 0, 0, 2, 3⟩
]

private def vC0All : List V5Rec := [
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 2, 0, 0, 0, 1⟩,
  ⟨0, 4, 0, 0, 0, 2⟩,
  ⟨0, 6, 0, 0, 0, 3⟩,
  ⟨1, 1, 0, 0, 1, 0⟩,
  ⟨1, 3, 0, 0, 1, 1⟩,
  ⟨1, 5, 0, 0, 1, 2⟩,
  ⟨2, 0, 1, 0, 0, 0⟩,
  ⟨2, 2, 0, 0, 2, 0⟩,
  ⟨2, 2, 1, 0, 0, 1⟩,
  ⟨2, 4, 0, 0, 2, 1⟩,
  ⟨2, 4, 1, 0, 0, 2⟩,
  ⟨2, 6, 0, 0, 2, 2⟩,
  ⟨2, 6, 1, 0, 0, 3⟩,
  ⟨3, 1, 1, 0, 1, 0⟩,
  ⟨3, 3, 0, 0, 3, 0⟩,
  ⟨3, 3, 1, 0, 1, 1⟩,
  ⟨3, 5, 0, 0, 3, 1⟩,
  ⟨3, 5, 1, 0, 1, 2⟩
]


/-- Check that `vFAll` contains an entry matching the first 17 fields of `x` with `v.cyt ≤ x.cyt`. -/
private def hitVF : V3Rec → Bool
  | ⟨b, Lf, qf, wT, w34t, qW012, qW34, pWW, cw012, cwCr, k6wt, ewy012, ewy34, py1, py3, cw012t, cwCrt, cyt⟩ =>
    vFAll.any fun v =>
      Nat.beq v.b b && Nat.beq v.Lf Lf && Nat.beq v.qf qf && Nat.beq v.wT wT && Nat.beq v.w34t w34t &&
      Nat.beq v.qW012 qW012 && Nat.beq v.qW34 qW34 && Nat.beq v.pWW pWW && Nat.beq v.cw012 cw012 &&
      Nat.beq v.cwCr cwCr && Nat.beq v.k6wt k6wt && Nat.beq v.ewy012 ewy012 && Nat.beq v.ewy34 ewy34 &&
      Nat.beq v.py1 py1 && Nat.beq v.py3 py3 && Nat.beq v.cw012t cw012t && Nat.beq v.cwCrt cwCrt &&
      Nat.ble v.cyt cyt

/-- Check that `vOAll` contains an entry matching the first 16 fields of `x` with `v.cy ≤ x.cy`. -/
private def hitVO : V4Rec → Bool
  | ⟨k, q, wT, qW012, qW34, wA, yA, cw012, cwCr, w34t, wA34, ewy012, ewy34, k6wt, cw012t, cwCrt, cy⟩ =>
    vOAll.any fun v =>
      Nat.beq v.k k && Nat.beq v.q q && Nat.beq v.wT wT && Nat.beq v.qW012 qW012 && Nat.beq v.qW34 qW34 &&
      Nat.beq v.wA wA && Nat.beq v.yA yA && Nat.beq v.cw012 cw012 && Nat.beq v.cwCr cwCr &&
      Nat.beq v.w34t w34t && Nat.beq v.wA34 wA34 && Nat.beq v.ewy012 ewy012 && Nat.beq v.ewy34 ewy34 &&
      Nat.beq v.k6wt k6wt && Nat.beq v.cw012t cw012t && Nat.beq v.cwCrt cwCrt &&
      Nat.ble v.cy cy

/-- Check that `vC0All` contains an entry matching the first 5 fields of `x` with `v.cy ≤ x.cy`. -/
private def hitVC0 : V5Rec → Bool
  | ⟨wA, yA, cw012, cwCr, ewy012, cy⟩ =>
    vC0All.any fun v =>
      Nat.beq v.wA wA && Nat.beq v.yA yA && Nat.beq v.cw012 cw012 && Nat.beq v.cwCr cwCr &&
      Nat.beq v.ewy012 ewy012 && Nat.ble v.cy cy

private def mkV3_1 (b s1 w1 a1 p012 : Nat) : V3Rec :=
  let y1 := s1 - w1 - a1
  let qf := if s1 == 4 then 1 else 0
  let qW012 := if s1 == 4 then w1 else 0
  let qW34 := if s1 == 4 then a1 else 0
  let k6 := if y1 == 4 then 3 else if y1 == 3 then 1 else 0
  let pCr := b - a1
  let py1 := (3 - w1) - 2 * p012 - pCr
  let cw012t := c2n w1
  let cwCrt := w1 * a1
  let cyt := c2n y1
  ⟨b, 1, qf, w1 + a1, a1, qW012, qW34, p012 + pCr, cw012t + p012, cwCrt + pCr,
   k6, w1 * y1 + py1, a1 * y1, py1, 0, cw012t, cwCrt, cyt⟩

private def mkV3_2 (b s1 w1 a1 s2 w2 a2 p012 : Nat) : V3Rec :=
  let y1 := s1 - w1 - a1
  let y2 := s2 - w2 - a2
  let w012t := w1 + w2
  let w34t := a1 + a2
  let qf := (if s1 == 4 then 1 else 0) + (if s2 == 4 then 1 else 0)
  let qW012 := (if s1 == 4 then w1 else 0) + (if s2 == 4 then w2 else 0)
  let qW34 := (if s1 == 4 then a1 else 0) + (if s2 == 4 then a2 else 0)
  let ny4 := (if y1 == 4 then 1 else 0) + (if y2 == 4 then 1 else 0)
  let ny3 := (if y1 == 3 then 1 else 0) + (if y2 == 3 then 1 else 0)
  let k6 := if ny4 == 1 then 3 else if Nat.ble 2 ny3 then 4 else ny3
  let pCr := b - w34t
  let py1 := (3 - w012t) - 2 * p012 - pCr
  let cw012t := c2n w1 + c2n w2
  let cwCrt := w1 * a1 + w2 * a2
  let cyt := c2n y1 + c2n y2
  ⟨b, 2, qf, w012t + w34t, w34t, qW012, qW34, p012 + pCr, cw012t + p012, cwCrt + pCr,
   k6, w1 * y1 + w2 * y2 + py1, a1 * y1 + a2 * y2, py1, 0, cw012t, cwCrt, cyt⟩

private def mkV4_1 (s1 w1 a1 wA012 wA34 yA p012 pCr : Nat) : V4Rec :=
  let y1 := s1 - w1 - a1
  let qf := if s1 == 4 then 1 else 0
  let qW012 := if s1 == 4 then w1 else 0
  let qW34 := if s1 == 4 then a1 else 0
  let k6 := if y1 == 4 then 3 else if y1 == 3 then 1 else 0
  let remW012 := wA012 - 2 * p012 - pCr
  let remW34 := wA34 - pCr
  let cw012t := c2n w1
  let cwCrt := w1 * a1
  let cy := c2n y1 + (yA - remW012 - remW34) / 2
  ⟨1, qf, w1 + a1, qW012, qW34, wA012 + wA34, yA, cw012t + p012, cwCrt + pCr,
   a1, wA34, w1 * y1 + remW012, a1 * y1 + remW34, k6, cw012t, cwCrt, cy⟩

private def mkV4_2 (s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr : Nat) : V4Rec :=
  let y1 := s1 - w1 - a1
  let y2 := s2 - w2 - a2
  let w012t := w1 + w2
  let w34t := a1 + a2
  let qf := (if s1 == 4 then 1 else 0) + (if s2 == 4 then 1 else 0)
  let qW012 := (if s1 == 4 then w1 else 0) + (if s2 == 4 then w2 else 0)
  let qW34 := (if s1 == 4 then a1 else 0) + (if s2 == 4 then a2 else 0)
  let ny4 := (if y1 == 4 then 1 else 0) + (if y2 == 4 then 1 else 0)
  let ny3 := (if y1 == 3 then 1 else 0) + (if y2 == 3 then 1 else 0)
  let k6 := if ny4 == 1 then 3 else if Nat.ble 2 ny3 then 4 else ny3
  let remW012 := wA012 - 2 * p012 - pCr
  let remW34 := wA34 - pCr
  let cw012t := c2n w1 + c2n w2
  let cwCrt := w1 * a1 + w2 * a2
  let cy := c2n y1 + c2n y2 + (yA - remW012 - remW34) / 2
  ⟨2, qf, w012t + w34t, qW012, qW34, wA012 + wA34, yA, cw012t + p012, cwCrt + pCr,
   w34t, wA34, w1 * y1 + w2 * y2 + remW012, a1 * y1 + a2 * y2 + remW34, k6, cw012t, cwCrt, cy⟩

private def mkV5 (wA yA p012 : Nat) : V5Rec :=
  let remW := wA - 2 * p012
  ⟨wA, yA, p012, 0, remW, (yA - remW) / 2⟩

private def chkVF1 : Bool :=
  [1, 2].all fun b =>
  [3, 4].all fun s1 =>
  (List.range 4).all fun w1 =>
  [0, 1].all fun a1 =>
    if !Nat.ble (w1 + a1) s1 then true else
    let y1 := s1 - w1 - a1
    if !Nat.ble 1 a1 || !Nat.ble a1 b || !Nat.ble y1 6 then true else
    let w012p := 3 - w1; let pCr := b - a1; let yP := 6 - y1
    (List.range (w012p / 2 + 1)).all fun p012 =>
      if !Nat.ble (2 * p012 + pCr) w012p then true else
      let py1 := w012p - 2 * p012 - pCr
      if !Nat.ble py1 yP || (yP - py1) % 2 != 0 then true else
      let x := mkV3_1 b s1 w1 a1 p012
      if !Nat.ble x.cw012 3 || !Nat.ble x.cwCr 6 || !Nat.ble x.cyt 15 then true else
      hitVF x

private def chkVF2 : Bool :=
  [1, 2].all fun b =>
  [3, 4].all fun s1 =>
  (List.range 4).all fun w1 =>
  [0, 1].all fun a1 =>
    if !Nat.ble (w1 + a1) s1 then true else
    let y1 := s1 - w1 - a1
    [3, 4].all fun s2 =>
    (List.range (4 - w1)).all fun w2 =>
    [0, 1].all fun a2 =>
      if !Nat.ble (w2 + a2) s2 then true else
      let y2 := s2 - w2 - a2
      let w012t := w1 + w2; let w34t := a1 + a2; let yT := y1 + y2
      if !Nat.ble 1 w34t || !Nat.ble w34t b || !Nat.ble yT 6 then true else
      let ny4 := (if y1 == 4 then 1 else 0) + (if y2 == 4 then 1 else 0)
      let ny3 := (if y1 == 3 then 1 else 0) + (if y2 == 3 then 1 else 0)
      if Nat.ble 2 ny4 || (ny4 == 1 && Nat.ble 1 ny3) then true else
      let w012p := 3 - w012t; let pCr := b - w34t; let yP := 6 - yT
      (List.range (w012p / 2 + 1)).all fun p012 =>
        if !Nat.ble (2 * p012 + pCr) w012p then true else
        let py1 := w012p - 2 * p012 - pCr
        if !Nat.ble py1 yP || (yP - py1) % 2 != 0 then true else
        let x := mkV3_2 b s1 w1 a1 s2 w2 a2 p012
        if !Nat.ble x.cw012 3 || !Nat.ble x.cwCr 6 || !Nat.ble x.cyt 15 then true else
        hitVF x

private def chkVO1 : Bool :=
  [3, 4].all fun s1 =>
  (List.range 3).all fun w1 =>
  [0, 1].all fun a1 =>
    if !Nat.ble (w1 + a1) s1 then true else
    let y1 := s1 - w1 - a1
    if !Nat.ble 1 a1 || !Nat.ble y1 6 then true else
    (List.range (3 - w1)).all fun wA012 =>
    (List.range (3 - a1)).all fun wA34 =>
    (List.range (7 - y1)).all fun yA =>
      if (wA012 + wA34 + yA) % 2 != 0 then true else
      (List.range (wA012 / 2 + 1)).all fun p012 =>
      (List.range (min (wA012 - 2 * p012) wA34 + 1)).all fun pCr =>
        let remW := (wA012 - 2 * p012 - pCr) + (wA34 - pCr)
        if !Nat.ble remW yA then true else
        let x := mkV4_1 s1 w1 a1 wA012 wA34 yA p012 pCr
        if !Nat.ble x.cw012 3 || !Nat.ble x.cwCr 6 || !Nat.ble x.cy 15 then true else
        hitVO x

private def chkVO2 : Bool :=
  [3, 4].all fun s1 =>
  (List.range 3).all fun w1 =>
  [0, 1].all fun a1 =>
    if !Nat.ble (w1 + a1) s1 then true else
    let y1 := s1 - w1 - a1
    [3, 4].all fun s2 =>
    (List.range (3 - w1)).all fun w2 =>
    [0, 1].all fun a2 =>
      if !Nat.ble (w2 + a2) s2 then true else
      let y2 := s2 - w2 - a2
      let w012t := w1 + w2; let w34t := a1 + a2; let yT := y1 + y2
      if !Nat.ble 1 w34t || !Nat.ble w34t 2 || !Nat.ble yT 6 then true else
      let ny4 := (if y1 == 4 then 1 else 0) + (if y2 == 4 then 1 else 0)
      let ny3 := (if y1 == 3 then 1 else 0) + (if y2 == 3 then 1 else 0)
      if Nat.ble 2 ny4 || (ny4 == 1 && Nat.ble 1 ny3) then true else
      (List.range (3 - w012t)).all fun wA012 =>
      (List.range (3 - w34t)).all fun wA34 =>
      (List.range (7 - yT)).all fun yA =>
        if (wA012 + wA34 + yA) % 2 != 0 then true else
        (List.range (wA012 / 2 + 1)).all fun p012 =>
        (List.range (min (wA012 - 2 * p012) wA34 + 1)).all fun pCr =>
          let remW := (wA012 - 2 * p012 - pCr) + (wA34 - pCr)
          if !Nat.ble remW yA then true else
          let x := mkV4_2 s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr
          if !Nat.ble x.cw012 3 || !Nat.ble x.cwCr 6 || !Nat.ble x.cy 15 then true else
          hitVO x

private def chkVC0 : Bool :=
  (List.range 4).all fun wA =>
  (List.range 7).all fun yA =>
    if (wA + yA) % 2 != 0 then true else
    (List.range (wA / 2 + 1)).all fun p012 =>
      let remW := wA - 2 * p012
      if !Nat.ble remW yA then true else
      hitVC0 (mkV5 wA yA p012)

private lemma chkVF1_ok : chkVF1 = true := by decide +kernel
private lemma chkVF2_ok : chkVF2 = true := by decide +kernel
private lemma chkVO1_ok : chkVO1 = true := by decide +kernel
private lemma chkVO2_ok : chkVO2 = true := by decide +kernel
private lemma chkVC0_ok : chkVC0 = true := by decide +kernel

end SubA2Farkas

/- === SubA2RowDefsPart1 === -/

/- Pure-Nat LP row definitions, Ctx/Branch state, and CertTree verifier for SubA2 c0=1. -/

namespace SubA2Farkas

private inductive Branch where
  | none
  | n1R (r1v r2v : Nat)
  | n1D (r1v r2v dYv : Nat)
  | n2Mode (mode : Nat)
  | n2SamePre (mode : Nat)
  | n2SameBC (mode bv cv : Nat)
  | n2DiffPre (mode : Nat)
  | n2CO2 (mode co2 : Nat)
  | n2ConnR (mode co2 r1_0 r1_1 r2_0 r2_1 : Nat)
  | n2ConnD (mode co2 r1_0 r1_1 r2_0 r2_1 d0v d1v : Nat)
  | n2MO1 (mode mo1 : Nat)
  | n2MO1R (mode mo1 r1_0 r1_1 r2_0 r2_1 : Nat)
  | n3CO2 (co2 : Nat)
  | n3E1 (co2 : Nat)
  | n3Hall (co2 d0sum r2v dYv : Nat)
  deriving DecidableEq

private structure Ctx where
  qM : Nat
  Lm : Nat
  ny : Nat
  nhw : Nat
  c0Fixed : Bool
  wA0 : Nat
  yA0 : Nat
  wFixed : Bool
  nw52c0 : Nat
  nw52c1 : Nat
  nw51 : Nat
  yFixed : Bool
  n52c0 : Nat
  n52c1 : Nat
  n6 : Nat
  br : Branch
  deriving DecidableEq

private def Ctx.Nc0 (ctx : Ctx) : Nat := if ctx.c0Fixed then 2 + ctx.wA0 + ctx.yA0 else 11
private def Ctx.nw6 (ctx : Ctx) : Nat := ctx.nhw - ctx.nw52c0 - ctx.nw52c1 - ctx.nw51
private def Ctx.nhi1 (ctx : Ctx) : Nat := ctx.nw51 + ctx.nw6
private def Ctx.nm2 (ctx : Ctx) : Nat := ctx.nw51 + ctx.nw6 + ctx.nw52c1
private def Ctx.rW012Cap (ctx : Ctx) : Nat := (ctx.nhw - ctx.nw52c1) * min 2 ctx.wA0 + ctx.nw52c1 * 2
private def Ctx.qL (ctx : Ctx) : Nat := max 1 ctx.qM
private def Ctx.LL (ctx : Ctx) : Nat := max 9 (ctx.Lm + ctx.qL - ctx.qM)
private def Ctx.maxPd (ctx : Ctx) : Nat := 132 - 6 * ctx.LL - 6 * ctx.qL
private def Ctx.maxRu (ctx : Ctx) : Nat := 132 - 3 * ctx.LL - 5 * ctx.qL
private def Ctx.setC0 (ctx : Ctx) (wA0 yA0 : Nat) : Ctx := { ctx with c0Fixed := true, wA0 := wA0, yA0 := yA0 }
private def Ctx.setW (ctx : Ctx) (nw52c0 nw52c1 nw51 : Nat) : Ctx := { ctx with wFixed := true, nw52c0 := nw52c0, nw52c1 := nw52c1, nw51 := nw51 }
private def Ctx.setY (ctx : Ctx) (n52c0 n52c1 n6 : Nat) : Ctx := { ctx with yFixed := true, n52c0 := n52c0, n52c1 := n52c1, n6 := n6 }
private def Ctx.setBr (ctx : Ctx) (br : Branch) : Ctx := { ctx with br := br }

private def initCtx (qM Lm ny nhw : Nat) : Ctx :=
  ⟨qM, Lm, ny, nhw, false, 0, 0, false, 0, 0, 0, false, 0, 0, 0, .none⟩

private def bucketValid (qM Lm ny nhw : Nat) : Prop :=
  qM ≤ 4 ∧ 8 ≤ Lm ∧ Lm ≤ (30 - 3 * max 1 qM) / 2 - (max 1 qM - qM) ∧ ny ≤ 6 ∧ nhw ≤ 3

private inductive RowTag where
  | eAc -- EQ_AC
  | eC0 -- EQ_CNT0
  | eC1 -- EQ_CNT1
  | eC2 -- EQ_CNT2
  | eC3 -- EQ_CNT3
  | eC4 -- EQ_CNT4
  | eC5 -- EQ_CNT5
  | eD0 -- EQ_D0
  | eD0s -- EQ_D0S
  | eD1 -- EQ_D1
  | eD1v -- EQ_D1V
  | eDyv -- EQ_DYV
  | eE2 -- EQ_E2
  | eFy -- EQ_FY
  | eLm -- EQ_LM
  | eNhw -- EQ_NHW
  | eNy -- EQ_NY
  | ePy1 -- EQ_PY1
  | eQ0 -- EQ_Q012
  | eQ3 -- EQ_Q34
  | eQm -- EQ_QM
  | eQs -- EQ_QSUM
  | eR1s -- EQ_R1S
  | eR1v -- EQ_R1V
  | eR2s -- EQ_R2S
  | eR2v -- EQ_R2V
  | eRed -- EQ_RED
  | eTd0 -- EQ_TD012
  | eTd3 -- EQ_TD34
  | eTdH -- EQ_TDHI
  | eTdY -- EQ_TDY
  | eUf3 -- EQ_UF34
  | eUo0 -- EQ_UO012
  | eUo3 -- EQ_UO34
  | eUoY -- EQ_UOY
  | eW51 -- EQ_W51
  | eW0 -- EQ_W52C0
  | eW1 -- EQ_W52C1
  | eWa0 -- EQ_WA0
  | eWaU -- EQ_WA0_U
  | eY0 -- EQ_Y52C0
  | eY1 -- EQ_Y52C1
  | eY6 -- EQ_Y6
  | eYa0 -- EQ_YA0
  | eYaU -- EQ_YA0_U
  | uC01 -- UB_C0_1
  | uC02 -- UB_C0_2
  | uC03 -- UB_C0_3
  | uC04 -- UB_C0_4
  | uC05 -- UB_C0_5
  | uC06 -- UB_C0_6
  | uC2q -- UB_C2QD
  | uCr1 -- UB_CR1
  | uCr2 -- UB_CR2
  | uCr3 -- UB_CR3
  | uCr4 -- UB_CR4
  | uCr5 -- UB_CR5
  | uCrL -- UB_CR_LO
  | uCf1 -- UB_CWF1
  | uCf2 -- UB_CWF2
  | uCfC -- UB_CWF_CAP
  | uCo2 -- UB_CWO2
  | uCo3 -- UB_CWO3
  | uCy -- UB_CY
  | uE2 -- UB_E012_2
  | uEn1 -- UB_E012_NHW1
  | uEp -- UB_E012_POS
  | uFo1 -- UB_FO1
  | uFo3 -- UB_FO3
  | uFo4 -- UB_FO4
  | uFo5 -- UB_FO5
  | uFp0 -- UB_FP012
  | uFlc -- UB_F_LO_CR
  | uHiy -- UB_HIY
  | uK6 -- UB_K6
  | uL0 -- UB_LO012
  | uLo1 -- UB_LO1
  | uLo2 -- UB_LO2
  | uL3 -- UB_LO34
  | uLp1 -- UB_LP1
  | uLp2 -- UB_LP2
  | uLp3 -- UB_LP3
  | uLp4 -- UB_LP4
  | uLp6 -- UB_LP6
  | uMpd -- UB_MAXPD
  | uMru -- UB_MAXRU
  | uN1c -- UB_NHW1_CR
  | uNy1 -- UB_NY1
  | uNy2 -- UB_NY2
  | uPw1 -- UB_PYW1
  | uPw2 -- UB_PYW2
  | uPw3 -- UB_PYW3
  | uPw4 -- UB_PYW4
  | uPy1 -- UB_PYY1
  | uPy2 -- UB_PYY2
  | uPy3 -- UB_PYY3
  | uPy4 -- UB_PYY4
  | uPy5 -- UB_PYY5
  | uPy6 -- UB_PYY6
  | uPy7 -- UB_PYY7
  | uPy8 -- UB_PYY8
  | uPy9 -- UB_PYY9
  | uPyA -- UB_PYY10
  | uP55 -- UB_PYY55
  | uP66 -- UB_PYY66
  | uRu4 -- UB_RU4
  | uR01 -- UB_RW012_1
  | uR02 -- UB_RW012_2
  | uR03 -- UB_RW012_3
  | uR04 -- UB_RW012_4
  | uR05 -- UB_RW012_5
  | uR31 -- UB_RW34_1
  | uR32 -- UB_RW34_2
  | uR33 -- UB_RW34_3
  | uR34 -- UB_RW34_4
  | uR35 -- UB_RW34_5
  | uS2 -- UB_S2
  | uTc -- UB_TC
  | uTf1 -- UB_TDF1
  | uTf2 -- UB_TDF2
  | uTf3 -- UB_TDF3
  | uTf4 -- UB_TDF4
  | uTfn -- UB_TDFNC_CAP
  | uTfc -- UB_TDF_CAP
  | uTfq -- UB_TDF_Q
  | uTo1 -- UB_TDO1
  | uTo2 -- UB_TDO2
  | uTo3 -- UB_TDO3
  | uToq -- UB_TDO_Q
  | uU04 -- UB_U0_4
  | uU13 -- UB_U1_3
  | uWpd -- UB_W34_PD
  | uWtd -- UB_W34_TD
  | uWto -- UB_W34_TDO
  | uWuf -- UB_W34_UF
  | uWy1 -- UB_WHI_Y1
  | uWy2 -- UB_WHI_Y2
  | uY35 -- UB_Y35
  | wC2 -- UW_C2
  | wCa1 -- UW_CRA_51
  | wCa0 -- UW_CRA_52C0
  | wCa2 -- UW_CRA_52C1
  | wCr1 -- UW_CR_51
  | wCr0 -- UW_CR_52C0
  | wCr2 -- UW_CR_52C1
  | wCr6 -- UW_CR_6
  | wCy0 -- UW_CY_52C0
  | wLc0 -- UW_LC0
  | wLin -- UW_LIN
  | wM2 -- UW_M2
  | wN3 -- UW_N3
  | wNo2 -- UW_NO2A
  | wP0 -- UW_P012
  | wPc1 -- UW_PYC_51
  | wPc0 -- UW_PYC_52C0
  | wPc2 -- UW_PYC_52C1
  | wPc6 -- UW_PYC_6
  | wRc0 -- UW_RCAP0
  | wTf0 -- UW_TF0
  | wTf1 -- UW_TF1
  | wW0c -- UW_W0C
  | wW3c -- UW_W34C
  | wYr -- UW_YR
  | wYra -- UW_YRA
  | yP55 -- UY_P55
  | yP66 -- UY_P66
  | yPy0 -- UY_PY0
  | yPy1 -- UY_PY1
  | yS2 -- UY_S2
  | b1Fb -- U1_FB2
  | m0Cr -- UM0_CR2
  | m0Co -- UM0_CRO2
  | m0E2 -- UM0_E2
  | m0Ln -- UM0_LIN
  | m0R1 -- UM0_R1
  | m0R2 -- UM0_R2
  | m0To -- UM0_TDO2
  | m0V1 -- UM0_V11
  | m1Dc -- UM1_DC
  | m1Dy -- UM1_DY
  | m1E1 -- UM1_E1
  | m1No -- UM1_NO2
  | m1R1 -- UM1_R1
  | m1R2 -- UM1_R2
  | sB1 -- US_B1
  | sE0 -- US_E0O
  | sS2 -- US_S2
  | sSy -- US_SY
  | sU0b -- US_U0B
  | dC2o -- UD_C2O
  | dCo2 -- UD_CO2
  | dD3y -- UD_D3Y
  | dDyo -- UD_DYO
  | hC0 -- UH_C0
  | hC1 -- UH_C1
  | hSu -- UH_SU
  | oFb -- UM_FB2
  | oMo -- UM_MO
  | tCo2 -- U3_CO2
  | tE1 -- U3_E1
  | tW0b -- U3_W0B
  | tWco -- U3_WCO
  | b1Cov (r1 r2 dY : Nat) -- U1_COV
  | sEx (bv cv : Nat) -- US_EX
  | dHic (co2 : Nat) -- UD_HIC
  | dLoc (co2 : Nat) -- UD_LOC
  | hS0 (r1 r2 dY : Nat) -- UH_S0
  | hS1 (r1 r2 dY : Nat) -- UH_S1
  | oEx (mo1 : Nat) -- UM_EX
  | tHic (co2 : Nat) -- U3_HIC
  | tLoc (co2 : Nat) -- U3_LOC
  | tS0 (d0n : Nat) -- U3_S0
  | tS1 (r2 dY : Nat) -- U3_S1
  deriving DecidableEq

private def RowTag.isUb : RowTag → Bool
  | .eAc => false
  | .eC0 => false
  | .eC1 => false
  | .eC2 => false
  | .eC3 => false
  | .eC4 => false
  | .eC5 => false
  | .eD0 => false
  | .eD0s => false
  | .eD1 => false
  | .eD1v => false
  | .eDyv => false
  | .eE2 => false
  | .eFy => false
  | .eLm => false
  | .eNhw => false
  | .eNy => false
  | .ePy1 => false
  | .eQ0 => false
  | .eQ3 => false
  | .eQm => false
  | .eQs => false
  | .eR1s => false
  | .eR1v => false
  | .eR2s => false
  | .eR2v => false
  | .eRed => false
  | .eTd0 => false
  | .eTd3 => false
  | .eTdH => false
  | .eTdY => false
  | .eUf3 => false
  | .eUo0 => false
  | .eUo3 => false
  | .eUoY => false
  | .eW51 => false
  | .eW0 => false
  | .eW1 => false
  | .eWa0 => false
  | .eWaU => false
  | .eY0 => false
  | .eY1 => false
  | .eY6 => false
  | .eYa0 => false
  | .eYaU => false
  | _ => true

private def p (r : RowTag) (w : Nat) : CertEntry RowTag := (r, false, w)
private def m (r : RowTag) (w : Nat) : CertEntry RowTag := (r, true, w)

/-- Which RowTags are sound at a given Ctx node. -/
private def tagAllowed (ctx : Ctx) : RowTag → Bool
  -- Base EQs and UBs valid everywhere
  | .eAc | .eC0 | .eC1 | .eC2 | .eC3 | .eC4 | .eC5 | .eFy | .eLm | .eNhw | .eNy
  | .ePy1 | .eQ0 | .eQ3 | .eQm | .eQs | .eRed | .eTd0 | .eTd3 | .eTdH | .eTdY
  | .eUf3 | .eUo0 | .eUo3 | .eUoY | .eWaU | .eYaU
  | .uC01 | .uC02 | .uC06 | .uC2q | .uCr1 | .uCr2 | .uCr3 | .uCr4 | .uCr5 | .uCrL
  | .uCf1 | .uCf2 | .uCfC | .uCo2 | .uCo3 | .uCy | .uE2
  | .uFo1 | .uFo3 | .uFo4 | .uFo5 | .uFlc | .uHiy | .uK6 | .uL0 | .uLo1 | .uLo2
  | .uL3 | .uLp1 | .uLp2 | .uLp3 | .uLp4 | .uLp6 | .uMpd | .uMru | .uNy1 | .uNy2
  | .uPw1 | .uPw2 | .uPw3 | .uPw4 | .uPy1 | .uPy2 | .uPy3 | .uPy4 | .uPy5 | .uPy6
  | .uPy7 | .uPy8 | .uPy9 | .uPyA | .uP55 | .uP66 | .uRu4
  | .uR01 | .uR02 | .uR03 | .uR04 | .uR31 | .uR32 | .uR33 | .uR34 | .uR35
  | .uS2 | .uTc | .uTf1 | .uTf2 | .uTf3 | .uTf4 | .uTfn | .uTfc | .uTfq
  | .uTo1 | .uTo2 | .uTo3 | .uToq | .uU04 | .uU13
  | .uWpd | .uWtd | .uWto | .uWuf | .uWy1 | .uWy2 | .uY35 => true
  -- nhw-guarded base UBs
  | .uEn1 | .uR05 | .uN1c => ctx.nhw == 1
  | .uFp0 => ctx.nhw == 1 || ctx.nhw == 2
  | .uEp => Nat.ble 1 ctx.nhw
  -- c0-level
  | .eWa0 | .eYa0 | .uC03 | .uC04 | .uC05 => ctx.c0Fixed
  -- W-level
  | .eW0 | .eW1 | .eW51 | .wRc0 | .wTf0 | .wTf1
  | .wPc1 | .wPc0 | .wPc2 | .wPc6 => ctx.wFixed
  | .wLc0 => ctx.wFixed && Nat.ble (ctx.nw52c0 + ctx.nw51 + ctx.nw6 + 1) (3 - ctx.wA0)
  | .wP0 => ctx.wFixed && (Nat.ble 2 (ctx.nw52c0 + ctx.nw51) || Nat.ble 2 ctx.nw52c1)
  | .wLin => ctx.wFixed && ctx.nhw == 2 && !(ctx.nw52c0 == 1 && ctx.nw52c1 == 1)
  | .wCr1 | .wCa1 => ctx.wFixed && Nat.ble 1 ctx.nw51
  | .wCr6 => ctx.wFixed && Nat.ble 1 ctx.nw6
  | .wCr0 | .wCa0 | .wCy0 => ctx.wFixed && Nat.ble 1 ctx.nw52c0
  | .wCr2 | .wCa2 => ctx.wFixed && Nat.ble 1 ctx.nw52c1
  | .wN3 => ctx.wFixed && Nat.ble 1 (ctx.nhi1 + ctx.nw52c1)
  | .wYr | .wYra | .wW3c => ctx.wFixed && Nat.ble 1 ctx.nhw
  | .wW0c => ctx.wFixed && ctx.nhw == 1
  | .wM2 | .wC2 => ctx.wFixed && Nat.ble 1 ctx.nm2
  | .wNo2 => ctx.wFixed && Nat.ble 2 ctx.nm2
  -- Y-level
  | .eY0 | .eY1 | .eY6 | .yS2 | .yP55 | .yPy0 | .yPy1 | .yP66 => ctx.yFixed
  -- Branch nhw=1
  | .eR1v | .eR2v =>
    match ctx.br with | .n1R .. | .n1D .. => true | _ => false
  | .b1Fb =>
    match ctx.br with | .n1R _ r2v | .n1D _ r2v _ => ctx.nw6 == 0 && r2v == 2 | _ => false
  | .eDyv =>
    match ctx.br with | .n1D .. => true | _ => false
  | .b1Cov r1 r2 dY =>
    match ctx.br with | .n1D r1v r2v dYv => r1 == r1v && r2 == r2v && dY == dYv | _ => false
  -- Branch nhw=2 mode
  | .m0R1 | .m0R2 | .m0To | .m0Co | .m0E2 | .m0V1 | .m0Cr =>
    match ctx.br with
    | .n2Mode 0 | .n2SamePre 0 | .n2SameBC 0 .. | .n2DiffPre 0
    | .n2CO2 0 .. | .n2ConnR 0 .. | .n2ConnD 0 .. | .n2MO1 0 .. | .n2MO1R 0 .. => true
    | _ => false
  | .m0Ln =>
    ctx.nw52c0 == 1 && ctx.nw52c1 == 1 &&
    match ctx.br with
    | .n2Mode 0 | .n2SamePre 0 | .n2SameBC 0 .. | .n2DiffPre 0
    | .n2CO2 0 .. | .n2ConnR 0 .. | .n2ConnD 0 .. | .n2MO1 0 .. | .n2MO1R 0 .. => true
    | _ => false
  | .m1R1 | .m1R2 | .m1No | .m1E1 | .m1Dc | .m1Dy =>
    ctx.nw52c0 == 1 && ctx.nw52c1 == 1 &&
    match ctx.br with
    | .n2Mode 1 | .n2SamePre 1 | .n2SameBC 1 .. | .n2DiffPre 1
    | .n2CO2 1 .. | .n2ConnR 1 .. | .n2ConnD 1 .. | .n2MO1 1 .. | .n2MO1R 1 .. => true
    | _ => false
  -- Branch nhw=2 same_o
  | .sU0b | .sE0 =>
    match ctx.br with | .n2SamePre _ | .n2SameBC .. => ctx.nm2 == 0 | _ => false
  | .sEx bv cv =>
    match ctx.br with | .n2SameBC _ b c => ctx.nm2 == 0 && bv == b && cv == c | _ => false
  | .sS2 | .sSy =>
    match ctx.br with | .n2SameBC .. => ctx.nm2 == 0 | _ => false
  | .sB1 =>
    match ctx.br with | .n2SameBC _ 1 _ => ctx.nm2 == 0 | _ => false
  -- Branch nhw=2 diff_o
  | .dC2o | .dDyo | .dD3y =>
    match ctx.br with
    | .n2DiffPre _ | .n2CO2 .. | .n2ConnR .. | .n2ConnD .. | .n2MO1 .. | .n2MO1R .. => true
    | _ => false
  | .dHic c | .dLoc c =>
    match ctx.br with
    | .n2CO2 _ co2 | .n2ConnR _ co2 .. | .n2ConnD _ co2 .. => Nat.ble 1 ctx.nm2 && c == co2
    | _ => false
  | .dCo2 =>
    match ctx.br with
    | .n2CO2 .. | .n2ConnR .. | .n2ConnD .. => Nat.ble 1 ctx.nm2
    | _ => false
  | .eR1s | .eR2s =>
    match ctx.br with | .n2ConnR .. | .n2ConnD .. | .n2MO1R .. => true | _ => false
  | .hC0 | .hC1 =>
    match ctx.br with
    | .n2ConnR .. | .n2ConnD .. => ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1)
    | _ => false
  | .eD0 | .eD1 =>
    match ctx.br with
    | .n2ConnD .. => ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1)
    | _ => false
  | .hS0 r1 r2 dY =>
    match ctx.br with
    | .n2ConnD _ _ r1_0 _ r2_0 _ d0v _ =>
      ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1) &&
      r1 == r1_0 && r2 == r2_0 && dY == d0v - r1_0 - r2_0
    | _ => false
  | .hS1 r1 r2 dY =>
    match ctx.br with
    | .n2ConnD _ _ _ r1_1 _ r2_1 _ d1v =>
      ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1) &&
      r1 == r1_1 && r2 == r2_1 && dY == d1v - r1_1 - r2_1
    | _ => false
  | .hSu =>
    match ctx.br with
    | .n2ConnD 1 .. => ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1)
    | _ => false
  | .oEx m1 =>
    match ctx.br with
    | .n2MO1 _ mo1 | .n2MO1R _ mo1 .. => ctx.nm2 == 0 && m1 == mo1
    | _ => false
  | .oMo =>
    match ctx.br with
    | .n2MO1 .. | .n2MO1R .. => ctx.nm2 == 0
    | _ => false
  | .oFb =>
    match ctx.br with
    | .n2MO1R _ _ _ _ r2_0 r2_1 => ctx.nm2 == 0 && (r2_0 == 2 || r2_1 == 2)
    | _ => false
  -- Branch nhw=3
  | .tWco =>
    match ctx.br with
    | .n3CO2 _ | .n3E1 _ | .n3Hall .. => ctx.nhw == 3 && ctx.yFixed
    | _ => false
  | .tHic c | .tLoc c =>
    match ctx.br with
    | .n3CO2 co2 | .n3E1 co2 | .n3Hall co2 .. => ctx.nhw == 3 && Nat.ble 1 ctx.nm2 && c == co2
    | _ => false
  | .tCo2 =>
    match ctx.br with
    | .n3CO2 _ | .n3E1 _ | .n3Hall .. => ctx.nhw == 3 && Nat.ble 1 ctx.nm2
    | _ => false
  | .tE1 =>
    match ctx.br with
    | .n3E1 _ => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1
    | _ => false
  | .eE2 | .eD0s | .eD1v | .tW0b =>
    match ctx.br with
    | .n3Hall .. => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1
    | _ => false
  | .tS0 d0n =>
    match ctx.br with
    | .n3Hall _ d0sum _ _ => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1 && d0n == (d0sum + 1) / 2
    | _ => false
  | .tS1 r2 dY =>
    match ctx.br with
    | .n3Hall _ _ r2v dYv => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1 && r2 == r2v && dY == dYv
    | _ => false

/-- Group 0 (W012) row evaluation. -/
private def eval0 (ctx : Ctx) : RowTag → Option (V0Rec → Nat × Nat)
  | .eC0 => some fun _ => (1, 0)
  | .eNhw => some fun x => (if x.isHi then 1 else 0, 0)
  | .eWa0 | .eWaU => some fun x => (x.uc0, 0)
  | .eTd0 => some fun x => (0, x.td)
  | .eQ0 | .eQs => some fun x => (x.qd, 0)
  | .eUo0 => some fun x => (0, x.uO)
  | .eAc => some fun x => (x.ac, 0)
  | .eRed => some fun x => (0, x.r)
  | .eTdH => some fun x => if x.isHi then (0, x.td) else (0, 0)
  | .eW0 => some fun x => (if x.isW52c0 then 1 else 0, 0)
  | .eW1 => some fun x => (if x.isW52c1 then 1 else 0, 0)
  | .eW51 => some fun x => (if x.isW51 then 1 else 0, 0)
  | .eDyv => some fun x => if x.isHi then (x.r, 0) else (0, 0)
  | .eD0 | .eD0s => some fun x => if x.isW52c0 then (x.r, 0) else (0, 0)
  | .eD1 =>
    if ctx.nw52c1 == 1 then some fun x => if x.isW52c1 then (x.r, 0) else (0, 0)
    else some fun x => if x.isW51 then (x.r, 0) else (0, 0)
  | .eD1v => some fun x => if x.isW52c1 then (x.r, 0) else (0, 0)
  | .uC2q => some fun x => (c2n x.qd, 0)
  | .uTf1 => some fun x => if x.isHi then (0, min 3 x.td) else (0, 0)
  | .uTf4 => some fun x => if !x.isHi then (0, min 3 x.td) else (0, 0)
  | .uTo1 => some fun x => if x.isHi then (0, min x.td (x.uO - 1 - x.uc0)) else (0, 0)
  | .uTo3 => some fun x => if !x.isHi then (0, min x.td (x.uO - 1 - x.uc0)) else (0, 0)
  | .uTfq | .uToq => some fun x => if x.isHi then (0, x.qd) else (0, 0)
  | .uR34 | .uR04 => some fun x => if !x.isHi then (0, min 2 x.r) else (0, 0)
  | .uR35 => some fun x => if !x.isHi then (0, min 2 (x.r + x.td)) else (0, 0)
  | .uR03 => some fun x => if x.isHi then (0, x.r) else (0, 0)
  | .uR05 => some fun x => if !x.isHi then (0, min 1 x.r) else (0, 0)
  | .uWy1 => some fun x => if x.isHi then (x.r + x.td + x.qd, 0) else (0, 0)
  | .uWy2 => some fun x => if x.isHi then (x.r + 2 * x.td + x.qd, 0) else (0, 0)
  | .uLp3 | .uLo2 => some fun x => (x.r, 0)
  | .uEp => some fun x => (0, if Nat.ble 1 x.r then 3 else 0)
  | .uN1c | .m0E2 | .m0Cr => some fun x => if !x.isHi then (0, x.r) else (0, 0)
  | .uCr1 | .uE2 => some fun x => (0, min 2 x.r)
  | .uCr2 => some fun x => (0, min 2 x.td)
  | .uCr3 => some fun x => (0, min 2 (x.r + x.td))
  | .uCr4 => some fun x => (0, min 2 (x.r + x.ac - 1 + x.td))
  | .uFlc | .m0V1 => some fun x => if !x.isHi then (0, x.r + x.td) else (0, 0)
  | .uC01 => some fun x => if x.uc0 == 0 then (x.r, 0) else (0, x.r)
  | .uC02 => some fun x => if x.uc0 == 1 && Nat.ble x.uO 2 then (x.r, 0) else (0, x.r)
  | .uC04 =>
    let wA0 := ctx.wA0
    some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, wA0) else (0, 0)
  | .uC06 => some fun x => if x.uc0 == 1 then (0, x.r) else (0, 0)
  | .uPw1 =>
    let Nc0 := ctx.Nc0
    some fun x => if x.isW51 then (0, x.pyw Nc0) else (0, 0)
  | .uPw2 =>
    let Nc0 := ctx.Nc0
    some fun x => if x.isW52c0 then (0, x.pyw Nc0) else (0, 0)
  | .uPw3 =>
    let Nc0 := ctx.Nc0
    some fun x => if x.isW52c1 then (0, x.pyw Nc0) else (0, 0)
  | .uPw4 =>
    let Nc0 := ctx.Nc0
    some fun x => if x.isW6 then (0, x.pyw Nc0) else (0, 0)
  | .uS2 => some fun x => if x.isW52 then (x.r, 0) else if Nat.ble 2 x.uO then (0, x.r) else (0, 0)
  | .uU04 => some fun x => if x.uO == 4 then (0, x.r) else (0, 0)
  | .uU13 => some fun x => if Nat.ble x.uO 1 then (x.r, 0) else if Nat.ble 3 x.uO then (0, x.r) else (0, 0)
  | .uRu4 => some fun x => (4 * x.r, x.r * x.uO)
  | .uY35 => some fun x => (0, 6 * x.cap012)
  | .uTc => some fun x => (0, x.tc)
  | .uL0 =>
    let ny := ctx.ny
    some fun x => (x.r - min x.r ny, 0)
  | .uHiy =>
    let ny := ctx.ny
    some fun x => (0, min x.r ny)
  | .uMpd => some fun x => (x.r + x.ac, 0)
  | .uMru => some fun x => (x.r + x.ac + x.td, 0)
  | .wTf0 => some fun x => if x.isM2 then (0, x.td) else (0, 0)
  | .wTf1 => some fun x => if x.isM2 then (x.td, 0) else (0, 0)
  | .wLc0 => some fun x => if !x.isHi && x.uc0 == 0 then (x.r, 0) else (0, 0)
  | .wCr1 | .wCa1 =>
    let nw51 := ctx.nw51
    some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw51 x.r) else (0, 0)
  | .wCr6 =>
    let nw6 := ctx.nw6
    some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw6 x.r) else (0, 0)
  | .wCr0 | .wCa0 =>
    let nw52c0 := ctx.nw52c0
    some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 x.r) else (0, 0)
  | .wCr2 | .wCa2 =>
    let nw52c1 := ctx.nw52c1
    some fun x => if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then (0, min nw52c1 x.r) else (0, 0)
  | .wYr | .wYra | .sSy | .dDyo | .dD3y | .oMo =>
    some fun x => if x.isHi then (x.r, 0) else (0, 0)
  | .wW0c =>
    let nhi1 := ctx.nhi1; let nw52c0 := ctx.nw52c0; let nw52c1 := ctx.nw52c1
    some fun x =>
      if !x.isHi then
        let uo := x.uO
        let ch := (if x.uc0 == 1 && Nat.ble 3 uo then nhi1 else 0) +
                  (if x.uc0 == 1 && Nat.ble 2 uo then nw52c0 else 0) +
                  (if (x.uc0 == 0 && Nat.ble 2 uo) || (x.uc0 == 1 && Nat.ble 3 uo) then nw52c1 else 0)
        (0, min ch x.r)
      else (0, 0)
  | .wM2 | .wC2 =>
    let lc := if ctx.nm2 == 1 then 2 else if ctx.nm2 == 2 then 3 else 1
    some fun x => if x.isM2 then (lc * x.r, 0) else (0, 0)
  | .m1Dc | .m1Dy =>
    some fun x => if x.isW52c0 then (x.r, 0) else if x.isW52c1 then (2 * x.r, 0) else (0, 0)
  | .dCo2 | .tCo2 => some fun x => if x.isM2 then (x.r, 0) else (0, 0)
  | .tWco => some fun x => (if x.isM2 then 2 * x.r else x.r, 0)
  | _ => none

/-- Group 1 (W34) row evaluation. -/
private def eval1 (ctx : Ctx) : RowTag → Option (V1Rec → Nat × Nat)
  | .eC1 => some fun _ => (1, 0)
  | .eUf3 => some fun x => (0, x.uF)
  | .eTd3 | .uWtd => some fun x => (0, x.td)
  | .eQ3 | .eQs => some fun x => (x.qd, 0)
  | .eUo3 => some fun x => (0, x.uO)
  | .eAc => some fun x => (x.ac, 0)
  | .eRed | .uLp6 | .uC01 => some fun x => (0, x.r)
  | .uC2q => some fun x => (c2n x.qd, 0)
  | .uWto =>
    let nhw := ctx.nhw
    some fun x =>
      let tdo := x.td - 1 - x.uF
      if Nat.ble tdo nhw then (0, min (min nhw x.r) (nhw - tdo))
      else (tdo - nhw, 0)
  | .uR33 =>
    let nhw := ctx.nhw
    some fun x => (0, min nhw x.r)
  | .uFo1 => some fun x => (0, min (x.td - 1) (x.uO - 1))
  | .uLp4 | .uLo2 => some fun x => (x.r, 0)
  | .uN1c => some fun x => (0, if Nat.ble 1 x.r then 1 else 0)
  | .uCr5 => some fun x => (0, min 3 x.r)
  | .uC02 => some fun x => if Nat.ble x.uO 2 then (x.r, 0) else (0, x.r)
  | .uS2 => some fun x => if Nat.ble 2 x.uO then (0, x.r) else (0, 0)
  | .uU04 => some fun x => if x.uO == 4 then (0, x.r) else (0, 0)
  | .uU13 => some fun x => if Nat.ble x.uO 1 then (x.r, 0) else if Nat.ble 3 x.uO then (0, x.r) else (0, 0)
  | .uRu4 => some fun x => (4 * x.r, x.r * x.uO)
  | .uTc => some fun x => (0, x.tc)
  | .uWuf => some fun x => (0, x.uF)
  | .uWpd | .uMpd => some fun x => (x.r + x.ac, 0)
  | .uL3 =>
    let ny := ctx.ny
    some fun x => (x.r - min x.r ny, 0)
  | .uHiy =>
    let ny := ctx.ny
    some fun x => (0, min x.r ny)
  | .uMru => some fun x => (x.r + x.ac + x.td, 0)
  | .wCr1 | .wCa1 =>
    let nw51 := ctx.nw51
    some fun x => if Nat.ble 3 x.uO then (0, min nw51 x.r) else (0, 0)
  | .wCr6 =>
    let nw6 := ctx.nw6
    some fun x => if Nat.ble 3 x.uO then (0, min nw6 x.r) else (0, 0)
  | .wCr0 | .wCa0 =>
    let nw52c0 := ctx.nw52c0
    some fun x => if Nat.ble 2 x.uO then (0, min nw52c0 x.r) else (0, 0)
  | .wCr2 | .wCa2 =>
    let nw52c1 := ctx.nw52c1
    some fun x => if Nat.ble 3 x.uO then (0, min nw52c1 x.r) else (0, 0)
  | .wN3 =>
    let nn := ctx.nhi1 + ctx.nw52c1
    some fun x => if Nat.ble 3 x.uO then (0, min nn x.r) else (0, 0)
  | .wW3c =>
    let nn := ctx.nhi1 + ctx.nw52c1; let nw52c0 := ctx.nw52c0
    some fun x =>
      let uo := x.uO
      let ch := (if Nat.ble 3 uo then nn else 0) + (if Nat.ble 2 uo then nw52c0 else 0)
      (0, min ch x.r)
  | .m0Cr => some fun x => (0, if Nat.ble 1 x.r then 2 else 0)
  | .sB1 => some fun x => (0, if Nat.ble 2 x.r && Nat.ble 2 x.uO then 1 else 0)
  | _ => none

/-- Group 2 (Y) row evaluation. -/
private def eval2 (ctx : Ctx) : RowTag → Option (V2Rec → Nat × Nat)
  | .eC2 => some fun _ => (1, 0)
  | .eNy => some fun x => (if x.isHi then 1 else 0, 0)
  | .eYa0 | .eYaU => some fun x => (x.uc0, 0)
  | .eQs => some fun x => (x.qd, 0)
  | .eTdY => some fun x => (x.td, 0)
  | .eUoY => some fun x => (x.uO, 0)
  | .eAc => some fun x => (x.ac, 0)
  | .eRed => some fun x => (x.r, 0)
  | .eY0 => some fun x => (if x.isY52c0 then 1 else 0, 0)
  | .eY1 => some fun x => (if x.isY52c1 then 1 else 0, 0)
  | .eY6 => some fun x => (if x.isY6 then 1 else 0, 0)
  | .uC2q => some fun x => (c2n x.qd, 0)
  | .uFo3 => some fun x => (0, min x.td (x.uO - x.uc0))
  | .uFo4 => some fun x => (0, min 3 x.td)
  | .uFo5 => some fun x => (0, min (x.ac - x.uc0) (x.uO - x.uc0))
  | .uC01 => some fun x => if x.uc0 == 0 then (x.r - 1, 0) else (0, x.r - 1)
  | .uC02 => some fun x => if x.uc0 == 1 && Nat.ble x.uO 2 then (x.r - 1, 0) else (0, x.r - 1)
  | .uPy1 => some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, x.fcap) else (0, 0)
  | .uPy2 | .uPy7 => some fun x => if x.isY52c1 then (0, x.fcap) else (0, 0)
  | .uPy3 => some fun x => if !x.isY52 && x.uc0 == 1 && Nat.ble 2 x.uO then (0, x.fcap) else (0, 0)
  | .uPy4 | .uPy8 => some fun x => if x.isY52c0 then (0, x.fcap) else (0, 0)
  | .uPy5 => some fun x => if !x.isY52 && ((x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO)) then (0, x.fcap) else (0, 0)
  | .uPy6 => some fun x => if x.isY52 then (0, x.fcap) else (0, 0)
  | .uPy9 => some fun x => if !x.isY52 && Nat.ble 2 x.uO then (0, x.fcap) else (0, 0)
  | .uPyA => some fun x => (0, x.fcap)
  | .uP55 =>
    let Nc0 := ctx.Nc0
    some fun x => (0, x.pyy55cap Nc0)
  | .uP66 => some fun x => (0, x.pyy66cap)
  | .uS2 => some fun x => if x.isY52 then (x.r - 1, 0) else if Nat.ble 2 x.uO then (0, x.r - 1) else (0, 0)
  | .uU04 => some fun x => if x.uO == 0 then (x.r - 1, 0) else if x.uO == 4 then (0, x.r - 1) else (0, 0)
  | .uU13 => some fun x => if Nat.ble x.uO 1 then (x.r - 1, 0) else if Nat.ble 3 x.uO then (0, x.r - 1) else (0, 0)
  | .uRu4 => some fun x => (0, x.ru)
  | .uY35 => some fun x => (3 * x.r, 5 * x.uO)
  | .uTc => some fun x => (0, x.tc)
  | .uLo1 => some fun x => if !x.isHi then (0, x.r - 1) else (0, 0)
  | .uLo2 => some fun x => if x.isHi then (0, x.r - 1) else (0, 0)
  | .uHiy => some fun x => if x.isHi then (x.r - 1, 0) else (0, 0)
  | .uMpd => some fun x => (x.r + x.uO, x.td)
  | .uMru => some fun x => (x.r + x.uO, 0)
  | .wCr1 =>
    let nw51 := ctx.nw51
    some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw51 (x.r - 1)) else (0, 0)
  | .wCa1 =>
    let nw51 := ctx.nw51
    some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw51 (x.r - 1 + x.fcap)) else (0, 0)
  | .wCr6 =>
    let nw6 := ctx.nw6
    some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw6 (x.r - 1)) else (0, 0)
  | .wCr0 =>
    let nw52c0 := ctx.nw52c0
    some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 (x.r - 1)) else (0, 0)
  | .wCa0 =>
    let nw52c0 := ctx.nw52c0
    some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 (x.r - 1 + x.fcap)) else (0, 0)
  | .wCy0 =>
    let nw52c0 := ctx.nw52c0
    some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 x.fcap) else (0, 0)
  | .wCr2 =>
    let nw52c1 := ctx.nw52c1
    some fun x => if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then (0, min nw52c1 (x.r - 1)) else (0, 0)
  | .wCa2 =>
    let nw52c1 := ctx.nw52c1
    some fun x => if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then (0, min nw52c1 (x.r - 1 + x.fcap)) else (0, 0)
  | .wYr =>
    let nhi1 := ctx.nhi1; let nw52c0 := ctx.nw52c0; let nw52c1 := ctx.nw52c1
    some fun x =>
      let ch := (if x.uc0 == 1 && Nat.ble 3 x.uO then nhi1 else 0) +
                (if x.uc0 == 1 && Nat.ble 2 x.uO then nw52c0 else 0) +
                (if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then nw52c1 else 0)
      (0, min ch (x.r - 1))
  | .wYra =>
    let nhi1 := ctx.nhi1; let nw52c0 := ctx.nw52c0; let nw52c1 := ctx.nw52c1
    some fun x =>
      let ch := (if x.uc0 == 1 && Nat.ble 3 x.uO then nhi1 else 0) +
                (if x.uc0 == 1 && Nat.ble 2 x.uO then nw52c0 else 0) +
                (if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then nw52c1 else 0)
      (0, min ch (x.r - 1 + x.fcap))
  | _ => none

/-- Group 3 (F colors) row evaluation. -/
private def eval3 (ctx : Ctx) : RowTag → Option (V3Rec → Nat × Nat)
  | .eC3 => some fun _ => (1, 0)
  | .eLm => some fun x => (x.Lf, 0)
  | .eUf3 => some fun x => (x.b, 0)
  | .eTd3 => some fun x => (x.w34t, 0)
  | .eTd0 | .uTf4 => some fun x => (x.w012t, 0)
  | .eQ0 => some fun x => (0, x.qW012)
  | .eQ3 => some fun x => (0, x.qW34)
  | .eQm => some fun x => (x.qf, 0)
  | .eTdY => some fun x => (0, x.yT)
  | .eAc => some fun x => (0, (3 + x.b - x.wT) + x.yP)
  | .eFy => some fun x => (x.py1 + x.py3, x.yP)
  | .ePy1 | .eDyv | .uTf3 | .wYra | .sSy | .dDyo | .dD3y | .oMo => some fun x => (x.py1, 0)
  | .uTf2 => some fun x => (0, x.w012t)
  | .uCf1 => some fun x => (0, x.cwCrt)
  | .uTfc =>
    let nhw := ctx.nhw
    some fun x => (0, min (nhw - x.py1) x.w012t)
  | .uTfq =>
    let nhw := ctx.nhw
    some fun x => (0, min (nhw - x.py1) (x.w012t - x.qW012))
  | .uCfC =>
    let nhw := ctx.nhw
    some fun x => (0, min (nhw - x.py1) x.cwCrt)
  | .uTfn =>
    let nhw := ctx.nhw
    some fun x => (0, min (nhw - x.py1) (x.w012t - x.cwCrt))
  | .uCrL =>
    let nhw := ctx.nhw
    some fun x => (x.cwCr - (nhw - x.py1), 0)
  | .uEn1 => some fun x => (if x.py1 == 1 then x.cw012 else 0, 0)
  | .uR35 | .uCr2 | .uCr3 => some fun x => (x.cwCrt, 0)
  | .uWy1 | .uWy2 => some fun x => (x.py1, 2 * x.cw012t)
  | .uFo4 => some fun x => (x.yT, 0)
  | .uLp1 => some fun x => (x.cw012, 0)
  | .uLp2 | .uCr4 => some fun x => (x.cwCr, 0)
  | .uLp3 => some fun x => (x.ewy012, 0)
  | .uLp4 => some fun x => (x.ewy34, 0)
  | .uK6 => some fun x => (x.k6wt, 0)
  | .uCy => some fun x => (x.cyt, 0)
  | .uFp0 | .wLin | .m0Ln => some fun x => (if x.py1 == 1 && Nat.ble 1 x.cw012 then 1 else 0, 0)
  | .uFlc =>
    let nhw := ctx.nhw
    some fun x => (x.cwCrt + (if x.cwCrt == 0 then (x.w012t + x.py1 - nhw) else 0), 0)
  | .wPc1 =>
    let nw51 := ctx.nw51
    some fun x => (0, min nw51 x.py1)
  | .wPc0 =>
    let nw52c0 := ctx.nw52c0
    some fun x => (0, min nw52c0 x.py1)
  | .wPc2 =>
    let nw52c1 := ctx.nw52c1
    some fun x => (0, min nw52c1 x.py1)
  | .wPc6 =>
    let nw6 := ctx.nw6
    some fun x => (0, min nw6 x.py1)
  | .wP0 | .sE0 => some fun x => (x.cw012, x.cw012t)
  | .b1Fb => some fun x => (if x.py1 == 1 && Nat.blt x.b 2 then 1 else 0, 0)
  | .m0V1 => some fun x => (x.cwCrt + (if x.cwCrt == 0 then (x.w012t + x.py1 - 2) else 0), 0)
  | .oFb => some fun x => (if x.py1 == 2 && Nat.blt x.b 2 then 1 else 0, 0)
  | _ => none

/-- Group 4 (O colors) row evaluation. -/
private def eval4 (ctx : Ctx) : RowTag → Option (V4Rec → Nat × Nat)
  | .eC4 => some fun _ => (1, 0)
  | .eLm => some fun x => (x.k, 0)
  | .eTd3 | .uFo1 => some fun x => (x.w34t, 0)
  | .eTd0 | .uTo3 => some fun x => (x.w012t, 0)
  | .eQ0 => some fun x => (0, x.qW012)
  | .eQ3 => some fun x => (0, x.qW34)
  | .eQm => some fun x => (x.q, 0)
  | .eUo3 => some fun x => (x.w34u, 0)
  | .eUo0 => some fun x => (x.w012u, 0)
  | .eTdY => some fun x => (0, x.yT)
  | .eUoY => some fun x => (0, x.yO)
  | .eAc => some fun x => (0, x.wA + x.yA)
  | .uTo2 => some fun x => (0, x.w012t)
  | .uCo3 => some fun x => (0, x.w012tnc)
  | .uToq => some fun x => (0, x.w012t - x.qW012)
  | .uWto => some fun x => (0, x.w34t + (x.cwCrt - 1))
  | .uCrL | .uR35 | .uCr2 | .uCr3 | .uFlc | .m0V1 => some fun x => (x.cwCrt, 0)
  | .uWy1 | .uWy2 => some fun x => (0, 2 * x.cw012t)
  | .uFo3 => some fun x => (x.yT, 0)
  | .uFo5 => some fun x => (x.yA, 0)
  | .uLp1 | .sE0 => some fun x => (x.cw012, 0)
  | .uLp2 | .uCr4 => some fun x => (x.cwCr, 0)
  | .uLp3 => some fun x => (x.ewy012, 0)
  | .uLp4 => some fun x => (x.ewy34, 0)
  | .uK6 => some fun x => (x.k6wt, 0)
  | .uCy => some fun x => (x.cy, 0)
  | .wM2 =>
    let rc := if ctx.nm2 == 1 then 1 else if ctx.nm2 == 2 then 2 else 1
    some fun x => (0, rc * x.yMissPos)
  | .wC2 =>
    let rc := if ctx.nm2 == 1 then 1 else if ctx.nm2 == 2 then 2 else 1
    some fun x => (0, rc * x.cMissPos)
  | .wNo2 | .m1No => some fun x => (if x.w012u == 2 then 1 else 0, 0)
  | .b1Cov r1 r2 dY =>
    some fun x => (0, if Nat.ble x.w012u 1 && Nat.ble r1 (1 + x.w012u) && Nat.ble r2 x.w34u && Nat.ble dY x.yO then 1 else 0)
  | .m0To => some fun x => (if x.cw012t == 1 then 2 else 0, 0)
  | .m0Co => some fun x => (if x.cw012t == 1 && x.cwCrt == 2 then 2 else 0, 0)
  | .m1Dc => some fun x => (0, x.cMissPos)
  | .m1Dy => some fun x => (0, x.yMissPos)
  | .sU0b => some fun x => (0, if x.w012u == 0 then 1 else 0)
  | .sEx bv cv => some fun x => (0, if x.w012u == 0 && x.w34u == bv && x.yO == cv then 1 else 0)
  | .dC2o => some fun x => (0, if Nat.ble x.w012u 1 then 1 else 0)
  | .dDyo => some fun x => (0, if Nat.ble x.w012u 1 then x.yO else 0)
  | .dD3y => some fun x => (0, if Nat.ble x.w012u 1 then x.w34u + x.yO else 0)
  | .dHic c | .tHic c => some fun x => (if Nat.blt c x.cMissPos then 1 else 0, 0)
  | .dLoc c | .tLoc c => some fun x => (if Nat.blt x.cMissPos c then 1 else 0, 0)
  | .hS0 r1 r2 dY | .hS1 r1 r2 dY =>
    some fun x => (0, if Nat.ble x.w012u 1 && Nat.ble r1 (1 + x.w012u) && Nat.ble r2 x.w34u && Nat.ble dY x.yO then 1 else 0)
  | .hSu =>
    match ctx.br with
    | .n2ConnD _ _ r1_0 r1_1 r2_0 r2_1 d0v d1v =>
      let dY_0 := d0v - r1_0 - r2_0; let dY_1 := d1v - r1_1 - r2_1
      some fun x =>
        let in0 := Nat.ble x.w012u 1 && Nat.ble r1_0 (1 + x.w012u) && Nat.ble r2_0 x.w34u && Nat.ble dY_0 x.yO
        let in1 := Nat.ble x.w012u 1 && Nat.ble r1_1 (1 + x.w012u) && Nat.ble r2_1 x.w34u && Nat.ble dY_1 x.yO
        (if in0 || in1 then 0 else 1, 0)
    | _ => none
  | .oEx m1 => some fun x => (0, if Nat.ble x.w012u 1 && x.yO == m1 then 1 else 0)
  | .tWco => some fun x => (0, if Nat.ble x.w012u 2 then (2 - x.w012u) * x.covO else 0)
  | .tS0 d0n => some fun x => (0, if x.w012u == 0 && Nat.ble d0n x.covO then 1 else 0)
  | .tS1 r2 dY =>
    some fun x => (0, if Nat.ble x.w012u 1 && Nat.ble 2 (1 + x.w012u) && Nat.ble r2 x.w34u && Nat.ble dY x.yO then 1 else 0)
  | _ => none

/-- Group 5 (c0 color) row evaluation. -/
private def eval5 : RowTag → Option (V5Rec → Nat × Nat)
  | .eC5 => some fun _ => (1, 0)
  | .eWaU => some fun x => (0, x.wA)
  | .eYaU | .eUoY => some fun x => (0, x.yA)
  | .eUo0 => some fun x => (x.wA, 0)
  | .eAc => some fun x => (0, x.wA + x.yA)
  | .uLp1 | .sE0 => some fun x => (x.cw012, 0)
  | .uLp2 | .uCr4 => some fun x => (x.cwCr, 0)
  | .uLp3 => some fun x => (x.ewy012, 0)
  | .uCy => some fun x => (x.cy, 0)
  | _ => none

/-- Scalar variables (Fin 21) row evaluation. -/
private def evalS (ctx : Ctx) : RowTag → Option (Fin 21 → Nat × Nat)
  | .eRed => some fun s => match s.1 with | 0 | 1 => (2, 0) | 2 | 3 => (0, 2) | _ => (0, 0)
  | .eFy | .uNy2 => some fun s => match s.1 with | 4 | 5 => (2, 0) | _ => (0, 0)
  | .ePy1 => some fun s => match s.1 with | 8 | 9 | 10 | 11 | 12 | 13 => (0, 1) | _ => (0, 0)
  | .eTdH => some fun s => match s.1 with | 15 | 16 => (1, 0) | _ => (0, 0)
  | .eR1v | .eR1s | .uR02 | .uR05 | .wRc0 | .wW0c => some fun s => if s.1 == 19 then (1, 0) else (0, 0)
  | .eR2v | .eR2s | .uR33 | .wW3c | .sS2 | .sB1 => some fun s => if s.1 == 20 then (1, 0) else (0, 0)
  | .eD0 | .eD0s | .uPw2 | .wPc0 | .wCa0 | .wCy0 => some fun s => match s.1 with | 9 | 10 => (1, 0) | _ => (0, 0)
  | .eD1 =>
    if ctx.nw52c1 == 1 then some fun s => match s.1 with | 11 | 12 => (1, 0) | _ => (0, 0)
    else some fun s => if s.1 == 8 then (1, 0) else (0, 0)
  | .eD1v | .uPw3 | .wPc2 | .wCa2 => some fun s => match s.1 with | 11 | 12 => (1, 0) | _ => (0, 0)
  | .eE2 | .uLp1 | .uC03 | .uC04 | .uC06 | .wP0 | .wLin | .m0E2 | .m0Ln | .sE0 | .tE1 =>
    some fun s => if s.1 == 0 then (1, 0) else (0, 0)
  | .uTf1 | .uTf2 | .uTf3 | .uTfc | .uTfq => some fun s => if s.1 == 15 then (1, 0) else (0, 0)
  | .uTf4 | .wTf1 => some fun s => if s.1 == 15 then (0, 1) else (0, 0)
  | .uTo1 | .uTo2 | .uToq => some fun s => if s.1 == 16 then (1, 0) else (0, 0)
  | .uTo3 => some fun s => if s.1 == 16 then (0, 1) else (0, 0)
  | .uCf1 | .uCfC => some fun s => if s.1 == 17 then (1, 0) else (0, 0)
  | .uCf2 => some fun s => match s.1 with | 17 => (1, 0) | 15 => (0, 1) | _ => (0, 0)
  | .uCo2 => some fun s => match s.1 with | 18 => (1, 0) | 16 => (0, 1) | _ => (0, 0)
  | .uCo3 => some fun s => match s.1 with | 16 => (1, 0) | 18 => (0, 1) | _ => (0, 0)
  | .uWto | .tW0b => some fun s => match s.1 with | 20 | 18 => (1, 0) | _ => (0, 0)
  | .uTfn => some fun s => match s.1 with | 15 => (1, 0) | 17 => (0, 1) | _ => (0, 0)
  | .uCrL => some fun s => match s.1 with | 1 => (1, 0) | 20 | 18 => (0, 1) | _ => (0, 0)
  | .uEn1 => some fun s => match s.1 with | 0 => (1, 0) | 19 => (0, 1) | _ => (0, 0)
  | .uR31 => some fun s => match s.1 with | 20 => (1, 0) | 1 => (0, 1) | _ => (0, 0)
  | .uR32 => some fun s => match s.1 with | 20 | 17 | 18 => (1, 0) | _ => (0, 0)
  | .uR34 => some fun s => match s.1 with | 1 => (1, 0) | 20 => (0, 1) | _ => (0, 0)
  | .uR35 => some fun s => match s.1 with | 1 => (1, 0) | 20 | 17 | 18 => (0, 1) | _ => (0, 0)
  | .uR01 =>
    let eb := if ctx.nhw == 0 then 0 else if ctx.nhw == 1 then 1 else 2
    some fun s => match s.1 with | 19 => (1, 0) | 0 => (0, eb) | _ => (0, 0)
  | .uR03 => some fun s => match s.1 with | 19 | 20 => (1, 0) | _ => (0, 0)
  | .uR04 => some fun s => match s.1 with | 0 => (2, 0) | 19 => (0, 1) | _ => (0, 0)
  | .uWy1 | .wYr | .wYra | .sSy | .dDyo | .oMo =>
    some fun s => match s.1 with | 19 | 20 => (0, 1) | _ => (0, 0)
  | .uWy2 => some fun s => match s.1 with | 19 | 20 | 17 | 18 => (0, 1) | _ => (0, 0)
  | .uLp2 | .uLp6 | .uCr1 | .uCr3 | .uCr4 | .uCr5 | .uFlc | .wN3 =>
    some fun s => if s.1 == 1 then (1, 0) else (0, 0)
  | .uLp3 => some fun s => match s.1 with | 0 => (0, 2) | 1 => (0, 1) | _ => (0, 0)
  | .uLp4 => some fun s => if s.1 == 1 then (0, 1) else (0, 0)
  | .uCy => some fun s => match s.1 with | 2 | 3 | 4 | 5 => (1, 0) | _ => (0, 0)
  | .uEp | .uE2 => some fun s => if s.1 == 0 then (2, 0) else (0, 0)
  | .uN1c | .m0V1 | .m0Cr => some fun s => match s.1 with | 0 | 1 => (1, 0) | _ => (0, 0)
  | .uC05 => some fun s => match s.1 with | 2 | 3 => (1, 0) | _ => (0, 0)
  | .uPw1 | .uPy1 | .wPc1 | .wCa1 => some fun s => if s.1 == 8 then (1, 0) else (0, 0)
  | .uPw4 | .wPc6 => some fun s => if s.1 == 13 then (1, 0) else (0, 0)
  | .uPy2 | .yPy0 => some fun s => if s.1 == 9 then (1, 0) else (0, 0)
  | .uPy3 => some fun s => match s.1 with | 8 | 10 => (1, 0) | _ => (0, 0)
  | .uPy4 | .yPy1 => some fun s => if s.1 == 11 then (1, 0) else (0, 0)
  | .uPy5 => some fun s => if s.1 == 12 then (1, 0) else (0, 0)
  | .uPy6 => some fun s => match s.1 with | 9 | 11 => (1, 0) | 4 => (2, 0) | _ => (0, 0)
  | .uPy7 => some fun s => match s.1 with | 9 | 4 => (1, 0) | _ => (0, 0)
  | .uPy8 => some fun s => match s.1 with | 11 | 4 => (1, 0) | _ => (0, 0)
  | .uPy9 => some fun s => match s.1 with | 8 | 10 | 12 => (1, 0) | _ => (0, 0)
  | .uPyA => some fun s => match s.1 with | 8 | 9 | 10 | 11 | 12 | 13 => (1, 0) | 4 | 5 => (2, 0) | _ => (0, 0)
  | .uP55 => some fun s => if s.1 == 4 then (2, 0) else (0, 0)
  | .uP66 => some fun s => if s.1 == 5 then (2, 0) else (0, 0)
  | .uS2 => some fun s => if s.1 == 14 then (0, 2) else (0, 0)
  | .uRu4 => some fun s => match s.1 with | 0 | 1 => (0, 4) | 2 | 3 => (4, 0) | _ => (0, 0)
  | .uLo1 => some fun s => match s.1 with | 3 | 6 | 7 => (1, 0) | _ => (0, 0)
  | .uLo2 => some fun s => match s.1 with | 0 | 1 => (0, 2) | 6 | 7 => (0, 1) | 2 => (2, 0) | _ => (0, 0)
  | .uNy1 => some fun s => match s.1 with | 2 | 4 | 5 => (1, 0) | _ => (0, 0)
  | .uL0 => some fun s => match s.1 with | 0 => (0, 2) | 1 | 6 => (0, 1) | _ => (0, 0)
  | .uL3 => some fun s => match s.1 with | 1 | 7 => (0, 1) | _ => (0, 0)
  | .uHiy => some fun s => match s.1 with | 2 => (0, 2) | 3 => (0, 1) | _ => (0, 0)
  | .wTf0 => some fun s => match s.1 with | 15 | 9 | 10 => (1, 0) | _ => (0, 0)
  | .wLc0 => some fun s => match s.1 with | 0 | 1 => (0, 1) | 20 => (1, 0) | _ => (0, 0)
  | .wM2 =>
    let lc := if ctx.nm2 == 1 then 2 else if ctx.nm2 == 2 then 3 else 1
    some fun s => match s.1 with | 8 | 11 | 12 | 13 => (lc, 0) | 19 | 20 => (0, lc) | _ => (0, 0)
  | .wC2 =>
    let lc := if ctx.nm2 == 1 then 2 else if ctx.nm2 == 2 then 3 else 1
    some fun s => match s.1 with | 8 | 11 | 12 | 13 => (lc, 0) | _ => (0, 0)
  | .yS2 => some fun s => match s.1 with | 4 | 9 | 11 | 14 => (1, 0) | _ => (0, 0)
  | .yP55 => some fun s => if s.1 == 4 then (1, 0) else (0, 0)
  | .yP66 => some fun s => if s.1 == 5 then (1, 0) else (0, 0)
  | .m0R1 | .m1R1 => some fun s => match s.1 with | 19 => (1, 0) | 0 => (0, 1) | _ => (0, 0)
  | .m0R2 | .m1R2 => some fun s => match s.1 with | 0 => (1, 0) | 19 => (0, 1) | _ => (0, 0)
  | .m0To => some fun s => match s.1 with | 0 => (1, 0) | 16 => (0, 1) | _ => (0, 0)
  | .m0Co => some fun s => match s.1 with | 0 => (1, 0) | 18 => (0, 1) | _ => (0, 0)
  | .m1E1 => some fun s => if s.1 == 0 then (0, 1) else (0, 0)
  | .m1Dc => some fun s => match s.1 with | 9 | 10 => (1, 0) | 11 | 12 => (2, 0) | _ => (0, 0)
  | .m1Dy => some fun s => match s.1 with | 9 | 10 => (1, 0) | 11 | 12 => (2, 0) | 19 | 20 => (0, 2) | _ => (0, 0)
  | .dD3y => some fun s => if s.1 == 19 then (0, 1) else (0, 0)
  | .dCo2 | .tCo2 => some fun s => match s.1 with | 8 | 11 | 12 | 13 => (1, 0) | _ => (0, 0)
  | .hC0 => some fun s => if s.1 == 18 then (1, 0) else (0, 0)
  | .hC1 => some fun s => match s.1 with | 17 | 9 | 10 => (1, 0) | _ => (0, 0)
  | .tWco => some fun s => match s.1 with | 9 | 10 => (1, 0) | 8 | 11 | 12 | 13 => (2, 0) | _ => (0, 0)
  | _ => none

/-- RHS evaluation `(pos, neg)` representing `(pos : Int) - (neg : Int)`. -/
private def evalRhs (ctx : Ctx) : RowTag → Nat × Nat
  | .eC0 | .eC3 | .eC4 | .eAc | .uLp1 => (3, 0)
  | .eC1 | .eE2 | .wP0 | .wLin | .m0To | .m0Co | .m0Ln | .sE0 => (2, 0)
  | .eC2 | .eRed | .uLp2 | .uWpd => (6, 0)
  | .eC5 | .uEn1 | .sB1 | .dHic _ | .dLoc _ | .tHic _ | .tLoc _ | .tE1 => (1, 0)
  | .eLm => (ctx.Lm - 1, 0)
  | .eNy => (ctx.ny, 0)
  | .eNhw | .uFp0 => (ctx.nhw, 0)
  | .eWa0 => (ctx.wA0, 0)
  | .eYa0 => (ctx.yA0, 0)
  | .eTd3 | .eUo3 => (0, 2)
  | .eQs => (4 * ctx.qM, 0)
  | .eQm => (ctx.qM, 0)
  | .eUo0 | .uEp => (0, 3)
  | .eW0 => (ctx.nw52c0, 0)
  | .eW1 => (ctx.nw52c1, 0)
  | .eW51 => (ctx.nw51, 0)
  | .eY0 => (ctx.n52c0, 0)
  | .eY1 => (ctx.n52c1, 0)
  | .eY6 => (ctx.n6, 0)
  | .eR1v => match ctx.br with | .n1R r1v _ | .n1D r1v _ _ => (r1v, 0) | _ => (0, 0)
  | .eR2v => match ctx.br with | .n1R _ r2v | .n1D _ r2v _ => (r2v, 0) | _ => (0, 0)
  | .eDyv => match ctx.br with | .n1D r1v r2v dYv => (r1v + r2v + dYv, 0) | _ => (0, 0)
  | .eR1s =>
    match ctx.br with
    | .n2ConnR _ _ r1_0 r1_1 .. | .n2ConnD _ _ r1_0 r1_1 .. | .n2MO1R _ _ r1_0 r1_1 .. => (r1_0 + r1_1, 0)
    | _ => (0, 0)
  | .eR2s =>
    match ctx.br with
    | .n2ConnR _ _ _ _ r2_0 r2_1 | .n2ConnD _ _ _ _ r2_0 r2_1 .. | .n2MO1R _ _ _ _ r2_0 r2_1 => (r2_0 + r2_1, 0)
    | _ => (0, 0)
  | .eD0 => match ctx.br with | .n2ConnD _ _ _ _ _ _ d0v _ => (d0v, 0) | _ => (0, 0)
  | .eD1 => match ctx.br with | .n2ConnD _ _ _ _ _ _ _ d1v => (d1v, 0) | _ => (0, 0)
  | .eD0s => match ctx.br with | .n3Hall _ d0sum _ _ => (d0sum, 0) | _ => (0, 0)
  | .eD1v => match ctx.br with | .n3Hall _ _ r2v dYv => (2 + r2v + dYv, 0) | _ => (0, 0)
  | .uC2q => (c2n ctx.qM, 0)
  | .uTf3 => (3 * ctx.nhw, 0)
  | .uCrL => (2 * (3 - ctx.nhw), 0)
  | .uR32 | .uR02 | .uFlc => (2 * ctx.nhw, 0)
  | .uWy1 | .uWy2 => (6 * ctx.nhw, 0)
  | .uLp3 => (18, 0)
  | .uLp4 => (12, 0)
  | .uK6 | .m0V1 => (4, 0)
  | .uCy => (15, 0)
  | .uC03 => (3 - c2n (3 - ctx.wA0), 0)
  | .uC04 => ((3 - ctx.wA0) * ctx.wA0, 0)
  | .uC05 => (15 - c2n (6 - ctx.yA0), 0)
  | .uTc => (0, 15 * (ctx.Lm - 1) + ctx.qM)
  | .uWtd => (0, 8)
  | .uWuf => (0, 3)
  | .uNy1 => (c2n ctx.ny, 0)
  | .uNy2 => (3 * ctx.ny, 0)
  | .uMpd => if Nat.ble 27 ctx.maxPd then (ctx.maxPd - 27, 0) else (0, 27 - ctx.maxPd)
  | .uMru => if Nat.ble 28 ctx.maxRu then (ctx.maxRu - 28, 0) else (0, 28 - ctx.maxRu)
  | .wRc0 => (ctx.rW012Cap, 0)
  | .wTf0 => (3 * ctx.nw52c0, 0)
  | .wLc0 => (((3 - ctx.wA0) - (ctx.nw52c0 + ctx.nw51 + ctx.nw6)) * ctx.yA0, 0)
  | .wCr1 | .wCa1 => (0, 5 * ctx.nw51)
  | .wCr6 => (0, 6 * ctx.nw6)
  | .wCr0 | .wCa0 => (0, 5 * ctx.nw52c0)
  | .wCr2 | .wCa2 => (0, 5 * ctx.nw52c1)
  | .wN3 => (2 * (3 - (ctx.nhi1 + ctx.nw52c1)), 0)
  | .yS2 => ((ctx.nw52c0 + ctx.n52c0) * (ctx.nw52c1 + ctx.n52c1), 0)
  | .yP55 => (ctx.n52c0 * ctx.n52c1, 0)
  | .yPy0 => (ctx.nw52c0 * ctx.n52c1, 0)
  | .yPy1 => (ctx.nw52c1 * ctx.n52c0, 0)
  | .yP66 => (c2n ctx.n6, 0)
  | .b1Cov _ _ _ => (0, if ctx.nm2 == 1 then 2 else 1)
  | .m1R1 => (1, 0)
  | .m1R2 | .m1E1 | .sU0b | .sEx _ _ | .hS0 _ _ _ | .oEx _ | .tS0 _ => (0, 1)
  | .sS2 => match ctx.br with | .n2SameBC _ bv _ => (2 * bv, 0) | _ => (0, 0)
  | .sSy => match ctx.br with | .n2SameBC _ _ cv => (2 * cv, 0) | _ => (0, 0)
  | .dC2o | .hS1 _ _ _ | .tS1 _ _ => (0, 2)
  | .dCo2 =>
    match ctx.br with
    | .n2CO2 _ co2 | .n2ConnR _ co2 .. | .n2ConnD _ co2 .. => (co2 * ctx.nm2, 0)
    | _ => (0, 0)
  | .tCo2 =>
    match ctx.br with
    | .n3CO2 co2 | .n3E1 co2 | .n3Hall co2 .. => (co2 * ctx.nm2, 0)
    | _ => (0, 0)
  | .hC0 =>
    match ctx.br with
    | .n2ConnR _ _ _ _ r2_0 _ | .n2ConnD _ _ _ _ r2_0 _ _ _ => (2 - r2_0, 0)
    | _ => (0, 0)
  | .hC1 =>
    match ctx.br with
    | .n2ConnR _ _ _ _ _ r2_1 | .n2ConnD _ _ _ _ _ r2_1 _ _ => (5 - r2_1, 0)
    | _ => (0, 0)
  | .oMo =>
    match ctx.br with
    | .n2MO1 _ mo1 | .n2MO1R _ mo1 .. => (mo1 * ctx.nhw, 0)
    | _ => (0, 0)
  | .tW0b => match ctx.br with | .n3Hall _ _ r2v _ => (4 + r2v, 0) | _ => (0, 0)
  | _ => (0, 0)

-- Canonical split lists matching extract_c01_certs_unified.py
private def c0PairsList : List (Nat × Nat) := [(0,0), (0,2), (0,4), (0,6), (1,1), (1,3), (1,5), (2,0), (2,2), (2,4), (2,6), (3,1), (3,3), (3,5)]

private def wSplits (wA0 nhw : Nat) : List (Nat × Nat × Nat) :=
  (List.range (min nhw (3 - wA0) + 1)).flatMap fun nw52c0 =>
  (List.range (min (nhw - nw52c0) wA0 + 1)).flatMap fun nw52c1 =>
  let nw52 := nw52c0 + nw52c1
  (List.range (min (nhw - nw52) (3 - wA0 - nw52c0) + 1)).filterMap fun nw51 =>
    let nw6 := nhw - nw52 - nw51
    if Nat.ble nw6 (3 - wA0 - nw52c0 - nw51) then some (nw52c0, nw52c1, nw51) else none

private def ySplits (yA0 ny : Nat) : List (Nat × Nat × Nat) :=
  (List.range (min ny (6 - yA0) + 1)).flatMap fun n52c0 =>
  (List.range (min (ny - n52c0) yA0 + 1)).flatMap fun n52c1 =>
  let n52 := n52c0 + n52c1
  (List.range (ny - n52 + 1)).map fun n6 => (n52c0, n52c1, n6)

private def n1RSplits (rCap : Nat) : List (Nat × Nat) :=
  (List.range (min 2 rCap + 1)).flatMap fun r1v =>
  [0, 1, 2].map fun r2v => (r1v, r2v)

private def n1DSplits (nw6 r1v r2v : Nat) : List Nat :=
  let lo := (if nw6 == 1 then 6 else 5) - r1v - r2v
  (List.range (7 - lo)).map fun i => lo + i

private def n2ModeSplits (nw52c0 nw52c1 : Nat) : List Nat :=
  if nw52c0 == 1 && nw52c1 == 1 then [0, 1] else [0]

private def n2SameBCSplits : List (Nat × Nat) :=
  [1, 2].flatMap fun bv => (List.range 7).map fun cv => (bv, cv)

private def co2Splits : List Nat := [4, 5, 6, 7, 8, 9, 10, 11]

private def n2ConnRSplits (mode wA0 nw51 : Nat) : List (Nat × Nat × Nat × Nat) :=
  let r1_0_lo := if mode == 1 then 1 else 0
  let r1_0_hi := min (if mode == 1 then 2 else 1) wA0
  let r1_1_lo := if mode == 1 then 1 else 0
  let r1_1_hi := if mode == 1 then 2 else if nw51 == 1 then min 1 wA0 else 1
  (List.range (r1_0_hi + 1 - r1_0_lo)).flatMap fun i0 =>
  let r1_0 := r1_0_lo + i0
  (List.range (r1_1_hi + 1 - r1_1_lo)).flatMap fun i1 =>
  let r1_1 := r1_1_lo + i1
  [0, 1, 2].flatMap fun r2_0 =>
  [0, 1, 2].map fun r2_1 => (r1_0, r1_1, r2_0, r2_1)

private def n2ConnDSplits (yA0 nw52c1 nw51 r1_0 r1_1 r2_0 r2_1 : Nat) : List (Nat × Nat) :=
  let d1Max := if nw52c1 == 1 then 7 else 8
  let yCap0 := min 6 yA0
  let yCap1 := if nw51 == 1 then min 6 yA0 else 6
  [5, 6, 7, 8].flatMap fun d0v =>
  if Nat.ble (r1_0 + r2_0) d0v && Nat.ble (d0v - r1_0 - r2_0) yCap0 then
    (List.range (d1Max + 1 - 5)).filterMap fun j =>
      let d1v := 5 + j
      if Nat.ble (r1_1 + r2_1) d1v && Nat.ble (d1v - r1_1 - r2_1) yCap1 then some (d0v, d1v) else none
  else []

private def n2MO1RSplits (mode rCap : Nat) : List (Nat × Nat × Nat × Nat) :=
  let r1Max := if mode == 0 then 1 else 2
  (List.range (min r1Max rCap + 1)).flatMap fun r1_0 =>
  (List.range (min r1Max (rCap - r1_0) + 1 - r1_0)).flatMap fun j =>
  let r1_1 := r1_0 + j
  [0, 1, 2].flatMap fun r2_0 =>
  [0, 1, 2].filterMap fun r2_1 =>
    if r1_0 == r1_1 && Nat.blt r2_1 r2_0 then none else some (r1_0, r1_1, r2_0, r2_1)

private def n3HallSplits : List (Nat × Nat × Nat) :=
  [10, 11, 12, 13, 14, 15, 16].flatMap fun d0sum =>
  [0, 1, 2].flatMap fun r2v =>
  let lo := 3 - r2v
  (List.range (7 - lo)).filterMap fun j =>
    let dYv := lo + j
    if Nat.ble (2 + r2v + dYv) 7 then some (d0sum, r2v, dYv) else none


end SubA2Farkas

/- === SubA2FastCore === -/

/- Fast first-order flat Farkas evaluator for SubA2 c0=1 Tier 1 (r-first dispatch + flat Nat accumulators). -/

namespace SubA2Farkas

private def mulIf0 (a b : Nat) : Nat := if a == 0 then 0 else a * b

private lemma mulIf0_eq (a b : Nat) : mulIf0 a b = a * b := by
  unfold mulIf0; cases a <;> simp

private def tagAllowedR (r : RowTag) : Ctx → Bool :=
  match r with
  -- Base EQs and UBs valid everywhere
  | .eAc | .eC0 | .eC1 | .eC2 | .eC3 | .eC4 | .eC5 | .eFy | .eLm | .eNhw | .eNy
  | .ePy1 | .eQ0 | .eQ3 | .eQm | .eQs | .eRed | .eTd0 | .eTd3 | .eTdH | .eTdY
  | .eUf3 | .eUo0 | .eUo3 | .eUoY | .eWaU | .eYaU
  | .uC01 | .uC02 | .uC06 | .uC2q | .uCr1 | .uCr2 | .uCr3 | .uCr4 | .uCr5 | .uCrL
  | .uCf1 | .uCf2 | .uCfC | .uCo2 | .uCo3 | .uCy | .uE2
  | .uFo1 | .uFo3 | .uFo4 | .uFo5 | .uFlc | .uHiy | .uK6 | .uL0 | .uLo1 | .uLo2
  | .uL3 | .uLp1 | .uLp2 | .uLp3 | .uLp4 | .uLp6 | .uMpd | .uMru | .uNy1 | .uNy2
  | .uPw1 | .uPw2 | .uPw3 | .uPw4 | .uPy1 | .uPy2 | .uPy3 | .uPy4 | .uPy5 | .uPy6
  | .uPy7 | .uPy8 | .uPy9 | .uPyA | .uP55 | .uP66 | .uRu4
  | .uR01 | .uR02 | .uR03 | .uR04 | .uR31 | .uR32 | .uR33 | .uR34 | .uR35
  | .uS2 | .uTc | .uTf1 | .uTf2 | .uTf3 | .uTf4 | .uTfn | .uTfc | .uTfq
  | .uTo1 | .uTo2 | .uTo3 | .uToq | .uU04 | .uU13
  | .uWpd | .uWtd | .uWto | .uWuf | .uWy1 | .uWy2 | .uY35 => fun _ => true
  -- nhw-guarded base UBs
  | .uEn1 | .uR05 | .uN1c => fun ctx => ctx.nhw == 1
  | .uFp0 => fun ctx => ctx.nhw == 1 || ctx.nhw == 2
  | .uEp => fun ctx => Nat.ble 1 ctx.nhw
  -- c0-level
  | .eWa0 | .eYa0 | .uC03 | .uC04 | .uC05 => fun ctx => ctx.c0Fixed
  -- W-level
  | .eW0 | .eW1 | .eW51 | .wRc0 | .wTf0 | .wTf1
  | .wPc1 | .wPc0 | .wPc2 | .wPc6 => fun ctx => ctx.wFixed
  | .wLc0 => fun ctx => ctx.wFixed && Nat.ble (ctx.nw52c0 + ctx.nw51 + ctx.nw6 + 1) (3 - ctx.wA0)
  | .wP0 => fun ctx => ctx.wFixed && (Nat.ble 2 (ctx.nw52c0 + ctx.nw51) || Nat.ble 2 ctx.nw52c1)
  | .wLin => fun ctx => ctx.wFixed && ctx.nhw == 2 && !(ctx.nw52c0 == 1 && ctx.nw52c1 == 1)
  | .wCr1 | .wCa1 => fun ctx => ctx.wFixed && Nat.ble 1 ctx.nw51
  | .wCr6 => fun ctx => ctx.wFixed && Nat.ble 1 ctx.nw6
  | .wCr0 | .wCa0 | .wCy0 => fun ctx => ctx.wFixed && Nat.ble 1 ctx.nw52c0
  | .wCr2 | .wCa2 => fun ctx => ctx.wFixed && Nat.ble 1 ctx.nw52c1
  | .wN3 => fun ctx => ctx.wFixed && Nat.ble 1 (ctx.nhi1 + ctx.nw52c1)
  | .wYr | .wYra | .wW3c => fun ctx => ctx.wFixed && Nat.ble 1 ctx.nhw
  | .wW0c => fun ctx => ctx.wFixed && ctx.nhw == 1
  | .wM2 | .wC2 => fun ctx => ctx.wFixed && Nat.ble 1 ctx.nm2
  | .wNo2 => fun ctx => ctx.wFixed && Nat.ble 2 ctx.nm2
  -- Y-level
  | .eY0 | .eY1 | .eY6 | .yS2 | .yP55 | .yPy0 | .yPy1 | .yP66 => fun ctx => ctx.yFixed
  -- Branch nhw=1
  | .eR1v | .eR2v => fun ctx =>
      match ctx.br with | .n1R .. | .n1D .. => true | _ => false
  | .b1Fb => fun ctx =>
      match ctx.br with | .n1R _ r2v | .n1D _ r2v _ => ctx.nw6 == 0 && r2v == 2 | _ => false
  | .eDyv => fun ctx =>
      match ctx.br with | .n1D .. => true | _ => false
  | .b1Cov r1 r2 dY => fun ctx =>
      match ctx.br with | .n1D r1v r2v dYv => r1 == r1v && r2 == r2v && dY == dYv | _ => false
  -- Branch nhw=2 mode
  | .m0R1 | .m0R2 | .m0To | .m0Co | .m0E2 | .m0V1 | .m0Cr => fun ctx =>
      match ctx.br with
      | .n2Mode 0 | .n2SamePre 0 | .n2SameBC 0 .. | .n2DiffPre 0
      | .n2CO2 0 .. | .n2ConnR 0 .. | .n2ConnD 0 .. | .n2MO1 0 .. | .n2MO1R 0 .. => true
      | _ => false
  | .m0Ln => fun ctx =>
      ctx.nw52c0 == 1 && ctx.nw52c1 == 1 &&
      match ctx.br with
      | .n2Mode 0 | .n2SamePre 0 | .n2SameBC 0 .. | .n2DiffPre 0
      | .n2CO2 0 .. | .n2ConnR 0 .. | .n2ConnD 0 .. | .n2MO1 0 .. | .n2MO1R 0 .. => true
      | _ => false
  | .m1R1 | .m1R2 | .m1No | .m1E1 | .m1Dc | .m1Dy => fun ctx =>
      ctx.nw52c0 == 1 && ctx.nw52c1 == 1 &&
      match ctx.br with
      | .n2Mode 1 | .n2SamePre 1 | .n2SameBC 1 .. | .n2DiffPre 1
      | .n2CO2 1 .. | .n2ConnR 1 .. | .n2ConnD 1 .. | .n2MO1 1 .. | .n2MO1R 1 .. => true
      | _ => false
  -- Branch nhw=2 same_o
  | .sU0b | .sE0 => fun ctx =>
      match ctx.br with | .n2SamePre _ | .n2SameBC .. => ctx.nm2 == 0 | _ => false
  | .sEx bv cv => fun ctx =>
      match ctx.br with | .n2SameBC _ b c => ctx.nm2 == 0 && bv == b && cv == c | _ => false
  | .sS2 | .sSy => fun ctx =>
      match ctx.br with | .n2SameBC .. => ctx.nm2 == 0 | _ => false
  | .sB1 => fun ctx =>
      match ctx.br with | .n2SameBC _ 1 _ => ctx.nm2 == 0 | _ => false
  -- Branch nhw=2 diff_o
  | .dC2o | .dDyo | .dD3y => fun ctx =>
      match ctx.br with
      | .n2DiffPre _ | .n2CO2 .. | .n2ConnR .. | .n2ConnD .. | .n2MO1 .. | .n2MO1R .. => true
      | _ => false
  | .dHic c | .dLoc c => fun ctx =>
      match ctx.br with
      | .n2CO2 _ co2 | .n2ConnR _ co2 .. | .n2ConnD _ co2 .. => Nat.ble 1 ctx.nm2 && c == co2
      | _ => false
  | .dCo2 => fun ctx =>
      match ctx.br with
      | .n2CO2 .. | .n2ConnR .. | .n2ConnD .. => Nat.ble 1 ctx.nm2
      | _ => false
  | .eR1s | .eR2s => fun ctx =>
      match ctx.br with | .n2ConnR .. | .n2ConnD .. | .n2MO1R .. => true | _ => false
  | .hC0 | .hC1 => fun ctx =>
      match ctx.br with
      | .n2ConnR .. | .n2ConnD .. => ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1)
      | _ => false
  | .eD0 | .eD1 => fun ctx =>
      match ctx.br with
      | .n2ConnD .. => ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1)
      | _ => false
  | .hS0 r1 r2 dY => fun ctx =>
      match ctx.br with
      | .n2ConnD _ _ r1_0 _ r2_0 _ d0v _ =>
        ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1) &&
        r1 == r1_0 && r2 == r2_0 && dY == d0v - r1_0 - r2_0
      | _ => false
  | .hS1 r1 r2 dY => fun ctx =>
      match ctx.br with
      | .n2ConnD _ _ _ r1_1 _ r2_1 _ d1v =>
        ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1) &&
        r1 == r1_1 && r2 == r2_1 && dY == d1v - r1_1 - r2_1
      | _ => false
  | .hSu => fun ctx =>
      match ctx.br with
      | .n2ConnD 1 .. => ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1)
      | _ => false
  | .oEx m1 => fun ctx =>
      match ctx.br with
      | .n2MO1 _ mo1 | .n2MO1R _ mo1 .. => ctx.nm2 == 0 && m1 == mo1
      | _ => false
  | .oMo => fun ctx =>
      match ctx.br with
      | .n2MO1 .. | .n2MO1R .. => ctx.nm2 == 0
      | _ => false
  | .oFb => fun ctx =>
      match ctx.br with
      | .n2MO1R _ _ _ _ r2_0 r2_1 => ctx.nm2 == 0 && (r2_0 == 2 || r2_1 == 2)
      | _ => false
  -- Branch nhw=3
  | .tWco => fun ctx =>
      match ctx.br with
      | .n3CO2 _ | .n3E1 _ | .n3Hall .. => ctx.nhw == 3 && ctx.yFixed
      | _ => false
  | .tHic c | .tLoc c => fun ctx =>
      match ctx.br with
      | .n3CO2 co2 | .n3E1 co2 | .n3Hall co2 .. => ctx.nhw == 3 && Nat.ble 1 ctx.nm2 && c == co2
      | _ => false
  | .tCo2 => fun ctx =>
      match ctx.br with
      | .n3CO2 _ | .n3E1 _ | .n3Hall .. => ctx.nhw == 3 && Nat.ble 1 ctx.nm2
      | _ => false
  | .tE1 => fun ctx =>
      match ctx.br with
      | .n3E1 _ => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1
      | _ => false
  | .eE2 | .eD0s | .eD1v | .tW0b => fun ctx =>
      match ctx.br with
      | .n3Hall .. => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1
      | _ => false
  | .tS0 d0n => fun ctx =>
      match ctx.br with
      | .n3Hall _ d0sum _ _ => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1 && d0n == (d0sum + 1) / 2
      | _ => false
  | .tS1 r2 dY => fun ctx =>
      match ctx.br with
      | .n3Hall _ _ r2v dYv => ctx.nhw == 3 && ctx.nw52c0 == 2 && ctx.nw52c1 == 1 && r2 == r2v && dY == dYv
      | _ => false
  

private lemma tagAllowedR_eq (ctx : Ctx) (r : RowTag) : tagAllowedR r ctx = tagAllowed ctx r := by cases r <;> rfl

private def evalRhsR (r : RowTag) : Ctx → Nat × Nat :=
  match r with
  | .eC0 | .eC3 | .eC4 | .eAc | .uLp1 => fun _ => (3, 0)
  | .eC1 | .eE2 | .wP0 | .wLin | .m0To | .m0Co | .m0Ln | .sE0 => fun _ => (2, 0)
  | .eC2 | .eRed | .uLp2 | .uWpd => fun _ => (6, 0)
  | .eC5 | .uEn1 | .sB1 | .dHic _ | .dLoc _ | .tHic _ | .tLoc _ | .tE1 => fun _ => (1, 0)
  | .eLm => fun ctx => (ctx.Lm - 1, 0)
  | .eNy => fun ctx => (ctx.ny, 0)
  | .eNhw | .uFp0 => fun ctx => (ctx.nhw, 0)
  | .eWa0 => fun ctx => (ctx.wA0, 0)
  | .eYa0 => fun ctx => (ctx.yA0, 0)
  | .eTd3 | .eUo3 => fun _ => (0, 2)
  | .eQs => fun ctx => (4 * ctx.qM, 0)
  | .eQm => fun ctx => (ctx.qM, 0)
  | .eUo0 | .uEp => fun _ => (0, 3)
  | .eW0 => fun ctx => (ctx.nw52c0, 0)
  | .eW1 => fun ctx => (ctx.nw52c1, 0)
  | .eW51 => fun ctx => (ctx.nw51, 0)
  | .eY0 => fun ctx => (ctx.n52c0, 0)
  | .eY1 => fun ctx => (ctx.n52c1, 0)
  | .eY6 => fun ctx => (ctx.n6, 0)
  | .eR1v => fun ctx => match ctx.br with | .n1R r1v _ | .n1D r1v _ _ => (r1v, 0) | _ => (0, 0)
  | .eR2v => fun ctx => match ctx.br with | .n1R _ r2v | .n1D _ r2v _ => (r2v, 0) | _ => (0, 0)
  | .eDyv => fun ctx => match ctx.br with | .n1D r1v r2v dYv => (r1v + r2v + dYv, 0) | _ => (0, 0)
  | .eR1s => fun ctx =>
      match ctx.br with
      | .n2ConnR _ _ r1_0 r1_1 .. | .n2ConnD _ _ r1_0 r1_1 .. | .n2MO1R _ _ r1_0 r1_1 .. => (r1_0 + r1_1, 0)
      | _ => (0, 0)
  | .eR2s => fun ctx =>
      match ctx.br with
      | .n2ConnR _ _ _ _ r2_0 r2_1 | .n2ConnD _ _ _ _ r2_0 r2_1 .. | .n2MO1R _ _ _ _ r2_0 r2_1 => (r2_0 + r2_1, 0)
      | _ => (0, 0)
  | .eD0 => fun ctx => match ctx.br with | .n2ConnD _ _ _ _ _ _ d0v _ => (d0v, 0) | _ => (0, 0)
  | .eD1 => fun ctx => match ctx.br with | .n2ConnD _ _ _ _ _ _ _ d1v => (d1v, 0) | _ => (0, 0)
  | .eD0s => fun ctx => match ctx.br with | .n3Hall _ d0sum _ _ => (d0sum, 0) | _ => (0, 0)
  | .eD1v => fun ctx => match ctx.br with | .n3Hall _ _ r2v dYv => (2 + r2v + dYv, 0) | _ => (0, 0)
  | .uC2q => fun ctx => (c2n ctx.qM, 0)
  | .uTf3 => fun ctx => (3 * ctx.nhw, 0)
  | .uCrL => fun ctx => (2 * (3 - ctx.nhw), 0)
  | .uR32 | .uR02 | .uFlc => fun ctx => (2 * ctx.nhw, 0)
  | .uWy1 | .uWy2 => fun ctx => (6 * ctx.nhw, 0)
  | .uLp3 => fun _ => (18, 0)
  | .uLp4 => fun _ => (12, 0)
  | .uK6 | .m0V1 => fun _ => (4, 0)
  | .uCy => fun _ => (15, 0)
  | .uC03 => fun ctx => (3 - c2n (3 - ctx.wA0), 0)
  | .uC04 => fun ctx => ((3 - ctx.wA0) * ctx.wA0, 0)
  | .uC05 => fun ctx => (15 - c2n (6 - ctx.yA0), 0)
  | .uTc => fun ctx => (0, 15 * (ctx.Lm - 1) + ctx.qM)
  | .uWtd => fun _ => (0, 8)
  | .uWuf => fun _ => (0, 3)
  | .uNy1 => fun ctx => (c2n ctx.ny, 0)
  | .uNy2 => fun ctx => (3 * ctx.ny, 0)
  | .uMpd => fun ctx => if Nat.ble 27 ctx.maxPd then (ctx.maxPd - 27, 0) else (0, 27 - ctx.maxPd)
  | .uMru => fun ctx => if Nat.ble 28 ctx.maxRu then (ctx.maxRu - 28, 0) else (0, 28 - ctx.maxRu)
  | .wRc0 => fun ctx => (ctx.rW012Cap, 0)
  | .wTf0 => fun ctx => (3 * ctx.nw52c0, 0)
  | .wLc0 => fun ctx => (((3 - ctx.wA0) - (ctx.nw52c0 + ctx.nw51 + ctx.nw6)) * ctx.yA0, 0)
  | .wCr1 | .wCa1 => fun ctx => (0, 5 * ctx.nw51)
  | .wCr6 => fun ctx => (0, 6 * ctx.nw6)
  | .wCr0 | .wCa0 => fun ctx => (0, 5 * ctx.nw52c0)
  | .wCr2 | .wCa2 => fun ctx => (0, 5 * ctx.nw52c1)
  | .wN3 => fun ctx => (2 * (3 - (ctx.nhi1 + ctx.nw52c1)), 0)
  | .yS2 => fun ctx => ((ctx.nw52c0 + ctx.n52c0) * (ctx.nw52c1 + ctx.n52c1), 0)
  | .yP55 => fun ctx => (ctx.n52c0 * ctx.n52c1, 0)
  | .yPy0 => fun ctx => (ctx.nw52c0 * ctx.n52c1, 0)
  | .yPy1 => fun ctx => (ctx.nw52c1 * ctx.n52c0, 0)
  | .yP66 => fun ctx => (c2n ctx.n6, 0)
  | .b1Cov _ _ _ => fun ctx => (0, if ctx.nm2 == 1 then 2 else 1)
  | .m1R1 => fun _ => (1, 0)
  | .m1R2 | .m1E1 | .sU0b | .sEx _ _ | .hS0 _ _ _ | .oEx _ | .tS0 _ => fun _ => (0, 1)
  | .sS2 => fun ctx => match ctx.br with | .n2SameBC _ bv _ => (2 * bv, 0) | _ => (0, 0)
  | .sSy => fun ctx => match ctx.br with | .n2SameBC _ _ cv => (2 * cv, 0) | _ => (0, 0)
  | .dC2o | .hS1 _ _ _ | .tS1 _ _ => fun _ => (0, 2)
  | .dCo2 => fun ctx =>
      match ctx.br with
      | .n2CO2 _ co2 | .n2ConnR _ co2 .. | .n2ConnD _ co2 .. => (co2 * ctx.nm2, 0)
      | _ => (0, 0)
  | .tCo2 => fun ctx =>
      match ctx.br with
      | .n3CO2 co2 | .n3E1 co2 | .n3Hall co2 .. => (co2 * ctx.nm2, 0)
      | _ => (0, 0)
  | .hC0 => fun ctx =>
      match ctx.br with
      | .n2ConnR _ _ _ _ r2_0 _ | .n2ConnD _ _ _ _ r2_0 _ _ _ => (2 - r2_0, 0)
      | _ => (0, 0)
  | .hC1 => fun ctx =>
      match ctx.br with
      | .n2ConnR _ _ _ _ _ r2_1 | .n2ConnD _ _ _ _ _ r2_1 _ _ => (5 - r2_1, 0)
      | _ => (0, 0)
  | .oMo => fun ctx =>
      match ctx.br with
      | .n2MO1 _ mo1 | .n2MO1R _ mo1 .. => (mo1 * ctx.nhw, 0)
      | _ => (0, 0)
  | .tW0b => fun ctx => match ctx.br with | .n3Hall _ _ r2v _ => (4 + r2v, 0) | _ => (0, 0)
  | _ => fun _ => (0, 0)
  

private lemma evalRhsR_eq (ctx : Ctx) (r : RowTag) : evalRhsR r ctx = evalRhs ctx r := by cases r <;> rfl

private def eval0R (r : RowTag) : Ctx → Option (V0Rec → Nat × Nat) :=
  match r with
  | .eC0 => fun _ => some fun _ => (1, 0)
  | .eNhw => fun _ => some fun x => (if x.isHi then 1 else 0, 0)
  | .eWa0 | .eWaU => fun _ => some fun x => (x.uc0, 0)
  | .eTd0 => fun _ => some fun x => (0, x.td)
  | .eQ0 | .eQs => fun _ => some fun x => (x.qd, 0)
  | .eUo0 => fun _ => some fun x => (0, x.uO)
  | .eAc => fun _ => some fun x => (x.ac, 0)
  | .eRed => fun _ => some fun x => (0, x.r)
  | .eTdH => fun _ => some fun x => if x.isHi then (0, x.td) else (0, 0)
  | .eW0 => fun _ => some fun x => (if x.isW52c0 then 1 else 0, 0)
  | .eW1 => fun _ => some fun x => (if x.isW52c1 then 1 else 0, 0)
  | .eW51 => fun _ => some fun x => (if x.isW51 then 1 else 0, 0)
  | .eDyv => fun _ => some fun x => if x.isHi then (x.r, 0) else (0, 0)
  | .eD0 | .eD0s => fun _ => some fun x => if x.isW52c0 then (x.r, 0) else (0, 0)
  | .eD1 => fun ctx =>
      if ctx.nw52c1 == 1 then some fun x => if x.isW52c1 then (x.r, 0) else (0, 0)
      else some fun x => if x.isW51 then (x.r, 0) else (0, 0)
  | .eD1v => fun _ => some fun x => if x.isW52c1 then (x.r, 0) else (0, 0)
  | .uC2q => fun _ => some fun x => (c2n x.qd, 0)
  | .uTf1 => fun _ => some fun x => if x.isHi then (0, min 3 x.td) else (0, 0)
  | .uTf4 => fun _ => some fun x => if !x.isHi then (0, min 3 x.td) else (0, 0)
  | .uTo1 => fun _ => some fun x => if x.isHi then (0, min x.td (x.uO - 1 - x.uc0)) else (0, 0)
  | .uTo3 => fun _ => some fun x => if !x.isHi then (0, min x.td (x.uO - 1 - x.uc0)) else (0, 0)
  | .uTfq | .uToq => fun _ => some fun x => if x.isHi then (0, x.qd) else (0, 0)
  | .uR34 | .uR04 => fun _ => some fun x => if !x.isHi then (0, min 2 x.r) else (0, 0)
  | .uR35 => fun _ => some fun x => if !x.isHi then (0, min 2 (x.r + x.td)) else (0, 0)
  | .uR03 => fun _ => some fun x => if x.isHi then (0, x.r) else (0, 0)
  | .uR05 => fun _ => some fun x => if !x.isHi then (0, min 1 x.r) else (0, 0)
  | .uWy1 => fun _ => some fun x => if x.isHi then (x.r + x.td + x.qd, 0) else (0, 0)
  | .uWy2 => fun _ => some fun x => if x.isHi then (x.r + 2 * x.td + x.qd, 0) else (0, 0)
  | .uLp3 | .uLo2 => fun _ => some fun x => (x.r, 0)
  | .uEp => fun _ => some fun x => (0, if Nat.ble 1 x.r then 3 else 0)
  | .uN1c | .m0E2 | .m0Cr => fun _ => some fun x => if !x.isHi then (0, x.r) else (0, 0)
  | .uCr1 | .uE2 => fun _ => some fun x => (0, min 2 x.r)
  | .uCr2 => fun _ => some fun x => (0, min 2 x.td)
  | .uCr3 => fun _ => some fun x => (0, min 2 (x.r + x.td))
  | .uCr4 => fun _ => some fun x => (0, min 2 (x.r + x.ac - 1 + x.td))
  | .uFlc | .m0V1 => fun _ => some fun x => if !x.isHi then (0, x.r + x.td) else (0, 0)
  | .uC01 => fun _ => some fun x => if x.uc0 == 0 then (x.r, 0) else (0, x.r)
  | .uC02 => fun _ => some fun x => if x.uc0 == 1 && Nat.ble x.uO 2 then (x.r, 0) else (0, x.r)
  | .uC04 => fun ctx =>
      let wA0 := ctx.wA0
      some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, wA0) else (0, 0)
  | .uC06 => fun _ => some fun x => if x.uc0 == 1 then (0, x.r) else (0, 0)
  | .uPw1 => fun ctx =>
      let Nc0 := ctx.Nc0
      some fun x => if x.isW51 then (0, x.pyw Nc0) else (0, 0)
  | .uPw2 => fun ctx =>
      let Nc0 := ctx.Nc0
      some fun x => if x.isW52c0 then (0, x.pyw Nc0) else (0, 0)
  | .uPw3 => fun ctx =>
      let Nc0 := ctx.Nc0
      some fun x => if x.isW52c1 then (0, x.pyw Nc0) else (0, 0)
  | .uPw4 => fun ctx =>
      let Nc0 := ctx.Nc0
      some fun x => if x.isW6 then (0, x.pyw Nc0) else (0, 0)
  | .uS2 => fun _ => some fun x => if x.isW52 then (x.r, 0) else if Nat.ble 2 x.uO then (0, x.r) else (0, 0)
  | .uU04 => fun _ => some fun x => if x.uO == 4 then (0, x.r) else (0, 0)
  | .uU13 => fun _ => some fun x => if Nat.ble x.uO 1 then (x.r, 0) else if Nat.ble 3 x.uO then (0, x.r) else (0, 0)
  | .uRu4 => fun _ => some fun x => (4 * x.r, x.r * x.uO)
  | .uY35 => fun _ => some fun x => (0, 6 * x.cap012)
  | .uTc => fun _ => some fun x => (0, x.tc)
  | .uL0 => fun ctx =>
      let ny := ctx.ny
      some fun x => (x.r - min x.r ny, 0)
  | .uHiy => fun ctx =>
      let ny := ctx.ny
      some fun x => (0, min x.r ny)
  | .uMpd => fun _ => some fun x => (x.r + x.ac, 0)
  | .uMru => fun _ => some fun x => (x.r + x.ac + x.td, 0)
  | .wTf0 => fun _ => some fun x => if x.isM2 then (0, x.td) else (0, 0)
  | .wTf1 => fun _ => some fun x => if x.isM2 then (x.td, 0) else (0, 0)
  | .wLc0 => fun _ => some fun x => if !x.isHi && x.uc0 == 0 then (x.r, 0) else (0, 0)
  | .wCr1 | .wCa1 => fun ctx =>
      let nw51 := ctx.nw51
      some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw51 x.r) else (0, 0)
  | .wCr6 => fun ctx =>
      let nw6 := ctx.nw6
      some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw6 x.r) else (0, 0)
  | .wCr0 | .wCa0 => fun ctx =>
      let nw52c0 := ctx.nw52c0
      some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 x.r) else (0, 0)
  | .wCr2 | .wCa2 => fun ctx =>
      let nw52c1 := ctx.nw52c1
      some fun x => if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then (0, min nw52c1 x.r) else (0, 0)
  | .wYr | .wYra | .sSy | .dDyo | .dD3y | .oMo => fun _ =>
      some fun x => if x.isHi then (x.r, 0) else (0, 0)
  | .wW0c => fun ctx =>
      let nhi1 := ctx.nhi1; let nw52c0 := ctx.nw52c0; let nw52c1 := ctx.nw52c1
      some fun x =>
        if !x.isHi then
          let uo := x.uO
          let ch := (if x.uc0 == 1 && Nat.ble 3 uo then nhi1 else 0) +
                    (if x.uc0 == 1 && Nat.ble 2 uo then nw52c0 else 0) +
                    (if (x.uc0 == 0 && Nat.ble 2 uo) || (x.uc0 == 1 && Nat.ble 3 uo) then nw52c1 else 0)
          (0, min ch x.r)
        else (0, 0)
  | .wM2 | .wC2 => fun ctx =>
      let lc := if ctx.nm2 == 1 then 2 else if ctx.nm2 == 2 then 3 else 1
      some fun x => if x.isM2 then (lc * x.r, 0) else (0, 0)
  | .m1Dc | .m1Dy => fun _ =>
      some fun x => if x.isW52c0 then (x.r, 0) else if x.isW52c1 then (2 * x.r, 0) else (0, 0)
  | .dCo2 | .tCo2 => fun _ => some fun x => if x.isM2 then (x.r, 0) else (0, 0)
  | .tWco => fun _ => some fun x => (if x.isM2 then 2 * x.r else x.r, 0)
  | _ => fun _ => none
  

private lemma eval0R_eq (ctx : Ctx) (r : RowTag) : eval0R r ctx = eval0 ctx r := by cases r <;> rfl

private def eval1R (r : RowTag) : Ctx → Option (V1Rec → Nat × Nat) :=
  match r with
  | .eC1 => fun _ => some fun _ => (1, 0)
  | .eUf3 => fun _ => some fun x => (0, x.uF)
  | .eTd3 | .uWtd => fun _ => some fun x => (0, x.td)
  | .eQ3 | .eQs => fun _ => some fun x => (x.qd, 0)
  | .eUo3 => fun _ => some fun x => (0, x.uO)
  | .eAc => fun _ => some fun x => (x.ac, 0)
  | .eRed | .uLp6 | .uC01 => fun _ => some fun x => (0, x.r)
  | .uC2q => fun _ => some fun x => (c2n x.qd, 0)
  | .uWto => fun ctx =>
      let nhw := ctx.nhw
      some fun x =>
        let tdo := x.td - 1 - x.uF
        if Nat.ble tdo nhw then (0, min (min nhw x.r) (nhw - tdo))
        else (tdo - nhw, 0)
  | .uR33 => fun ctx =>
      let nhw := ctx.nhw
      some fun x => (0, min nhw x.r)
  | .uFo1 => fun _ => some fun x => (0, min (x.td - 1) (x.uO - 1))
  | .uLp4 | .uLo2 => fun _ => some fun x => (x.r, 0)
  | .uN1c => fun _ => some fun x => (0, if Nat.ble 1 x.r then 1 else 0)
  | .uCr5 => fun _ => some fun x => (0, min 3 x.r)
  | .uC02 => fun _ => some fun x => if Nat.ble x.uO 2 then (x.r, 0) else (0, x.r)
  | .uS2 => fun _ => some fun x => if Nat.ble 2 x.uO then (0, x.r) else (0, 0)
  | .uU04 => fun _ => some fun x => if x.uO == 4 then (0, x.r) else (0, 0)
  | .uU13 => fun _ => some fun x => if Nat.ble x.uO 1 then (x.r, 0) else if Nat.ble 3 x.uO then (0, x.r) else (0, 0)
  | .uRu4 => fun _ => some fun x => (4 * x.r, x.r * x.uO)
  | .uTc => fun _ => some fun x => (0, x.tc)
  | .uWuf => fun _ => some fun x => (0, x.uF)
  | .uWpd | .uMpd => fun _ => some fun x => (x.r + x.ac, 0)
  | .uL3 => fun ctx =>
      let ny := ctx.ny
      some fun x => (x.r - min x.r ny, 0)
  | .uHiy => fun ctx =>
      let ny := ctx.ny
      some fun x => (0, min x.r ny)
  | .uMru => fun _ => some fun x => (x.r + x.ac + x.td, 0)
  | .wCr1 | .wCa1 => fun ctx =>
      let nw51 := ctx.nw51
      some fun x => if Nat.ble 3 x.uO then (0, min nw51 x.r) else (0, 0)
  | .wCr6 => fun ctx =>
      let nw6 := ctx.nw6
      some fun x => if Nat.ble 3 x.uO then (0, min nw6 x.r) else (0, 0)
  | .wCr0 | .wCa0 => fun ctx =>
      let nw52c0 := ctx.nw52c0
      some fun x => if Nat.ble 2 x.uO then (0, min nw52c0 x.r) else (0, 0)
  | .wCr2 | .wCa2 => fun ctx =>
      let nw52c1 := ctx.nw52c1
      some fun x => if Nat.ble 3 x.uO then (0, min nw52c1 x.r) else (0, 0)
  | .wN3 => fun ctx =>
      let nn := ctx.nhi1 + ctx.nw52c1
      some fun x => if Nat.ble 3 x.uO then (0, min nn x.r) else (0, 0)
  | .wW3c => fun ctx =>
      let nn := ctx.nhi1 + ctx.nw52c1; let nw52c0 := ctx.nw52c0
      some fun x =>
        let uo := x.uO
        let ch := (if Nat.ble 3 uo then nn else 0) + (if Nat.ble 2 uo then nw52c0 else 0)
        (0, min ch x.r)
  | .m0Cr => fun _ => some fun x => (0, if Nat.ble 1 x.r then 2 else 0)
  | .sB1 => fun _ => some fun x => (0, if Nat.ble 2 x.r && Nat.ble 2 x.uO then 1 else 0)
  | _ => fun _ => none
  

private lemma eval1R_eq (ctx : Ctx) (r : RowTag) : eval1R r ctx = eval1 ctx r := by cases r <;> rfl

private def eval2R (r : RowTag) : Ctx → Option (V2Rec → Nat × Nat) :=
  match r with
  | .eC2 => fun _ => some fun _ => (1, 0)
  | .eNy => fun _ => some fun x => (if x.isHi then 1 else 0, 0)
  | .eYa0 | .eYaU => fun _ => some fun x => (x.uc0, 0)
  | .eQs => fun _ => some fun x => (x.qd, 0)
  | .eTdY => fun _ => some fun x => (x.td, 0)
  | .eUoY => fun _ => some fun x => (x.uO, 0)
  | .eAc => fun _ => some fun x => (x.ac, 0)
  | .eRed => fun _ => some fun x => (x.r, 0)
  | .eY0 => fun _ => some fun x => (if x.isY52c0 then 1 else 0, 0)
  | .eY1 => fun _ => some fun x => (if x.isY52c1 then 1 else 0, 0)
  | .eY6 => fun _ => some fun x => (if x.isY6 then 1 else 0, 0)
  | .uC2q => fun _ => some fun x => (c2n x.qd, 0)
  | .uFo3 => fun _ => some fun x => (0, min x.td (x.uO - x.uc0))
  | .uFo4 => fun _ => some fun x => (0, min 3 x.td)
  | .uFo5 => fun _ => some fun x => (0, min (x.ac - x.uc0) (x.uO - x.uc0))
  | .uC01 => fun _ => some fun x => if x.uc0 == 0 then (x.r - 1, 0) else (0, x.r - 1)
  | .uC02 => fun _ => some fun x => if x.uc0 == 1 && Nat.ble x.uO 2 then (x.r - 1, 0) else (0, x.r - 1)
  | .uPy1 => fun _ => some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, x.fcap) else (0, 0)
  | .uPy2 | .uPy7 => fun _ => some fun x => if x.isY52c1 then (0, x.fcap) else (0, 0)
  | .uPy3 => fun _ => some fun x => if !x.isY52 && x.uc0 == 1 && Nat.ble 2 x.uO then (0, x.fcap) else (0, 0)
  | .uPy4 | .uPy8 => fun _ => some fun x => if x.isY52c0 then (0, x.fcap) else (0, 0)
  | .uPy5 => fun _ => some fun x => if !x.isY52 && ((x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO)) then (0, x.fcap) else (0, 0)
  | .uPy6 => fun _ => some fun x => if x.isY52 then (0, x.fcap) else (0, 0)
  | .uPy9 => fun _ => some fun x => if !x.isY52 && Nat.ble 2 x.uO then (0, x.fcap) else (0, 0)
  | .uPyA => fun _ => some fun x => (0, x.fcap)
  | .uP55 => fun ctx =>
      let Nc0 := ctx.Nc0
      some fun x => (0, x.pyy55cap Nc0)
  | .uP66 => fun _ => some fun x => (0, x.pyy66cap)
  | .uS2 => fun _ => some fun x => if x.isY52 then (x.r - 1, 0) else if Nat.ble 2 x.uO then (0, x.r - 1) else (0, 0)
  | .uU04 => fun _ => some fun x => if x.uO == 0 then (x.r - 1, 0) else if x.uO == 4 then (0, x.r - 1) else (0, 0)
  | .uU13 => fun _ => some fun x => if Nat.ble x.uO 1 then (x.r - 1, 0) else if Nat.ble 3 x.uO then (0, x.r - 1) else (0, 0)
  | .uRu4 => fun _ => some fun x => (0, x.ru)
  | .uY35 => fun _ => some fun x => (3 * x.r, 5 * x.uO)
  | .uTc => fun _ => some fun x => (0, x.tc)
  | .uLo1 => fun _ => some fun x => if !x.isHi then (0, x.r - 1) else (0, 0)
  | .uLo2 => fun _ => some fun x => if x.isHi then (0, x.r - 1) else (0, 0)
  | .uHiy => fun _ => some fun x => if x.isHi then (x.r - 1, 0) else (0, 0)
  | .uMpd => fun _ => some fun x => (x.r + x.uO, x.td)
  | .uMru => fun _ => some fun x => (x.r + x.uO, 0)
  | .wCr1 => fun ctx =>
      let nw51 := ctx.nw51
      some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw51 (x.r - 1)) else (0, 0)
  | .wCa1 => fun ctx =>
      let nw51 := ctx.nw51
      some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw51 (x.r - 1 + x.fcap)) else (0, 0)
  | .wCr6 => fun ctx =>
      let nw6 := ctx.nw6
      some fun x => if x.uc0 == 1 && Nat.ble 3 x.uO then (0, min nw6 (x.r - 1)) else (0, 0)
  | .wCr0 => fun ctx =>
      let nw52c0 := ctx.nw52c0
      some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 (x.r - 1)) else (0, 0)
  | .wCa0 => fun ctx =>
      let nw52c0 := ctx.nw52c0
      some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 (x.r - 1 + x.fcap)) else (0, 0)
  | .wCy0 => fun ctx =>
      let nw52c0 := ctx.nw52c0
      some fun x => if x.uc0 == 1 && Nat.ble 2 x.uO then (0, min nw52c0 x.fcap) else (0, 0)
  | .wCr2 => fun ctx =>
      let nw52c1 := ctx.nw52c1
      some fun x => if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then (0, min nw52c1 (x.r - 1)) else (0, 0)
  | .wCa2 => fun ctx =>
      let nw52c1 := ctx.nw52c1
      some fun x => if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then (0, min nw52c1 (x.r - 1 + x.fcap)) else (0, 0)
  | .wYr => fun ctx =>
      let nhi1 := ctx.nhi1; let nw52c0 := ctx.nw52c0; let nw52c1 := ctx.nw52c1
      some fun x =>
        let ch := (if x.uc0 == 1 && Nat.ble 3 x.uO then nhi1 else 0) +
                  (if x.uc0 == 1 && Nat.ble 2 x.uO then nw52c0 else 0) +
                  (if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then nw52c1 else 0)
        (0, min ch (x.r - 1))
  | .wYra => fun ctx =>
      let nhi1 := ctx.nhi1; let nw52c0 := ctx.nw52c0; let nw52c1 := ctx.nw52c1
      some fun x =>
        let ch := (if x.uc0 == 1 && Nat.ble 3 x.uO then nhi1 else 0) +
                  (if x.uc0 == 1 && Nat.ble 2 x.uO then nw52c0 else 0) +
                  (if (x.uc0 == 0 && Nat.ble 2 x.uO) || (x.uc0 == 1 && Nat.ble 3 x.uO) then nw52c1 else 0)
        (0, min ch (x.r - 1 + x.fcap))
  | _ => fun _ => none
  

private lemma eval2R_eq (ctx : Ctx) (r : RowTag) : eval2R r ctx = eval2 ctx r := by cases r <;> rfl

private def eval3R (r : RowTag) : Ctx → Option (V3Rec → Nat × Nat) :=
  match r with
  | .eC3 => fun _ => some fun _ => (1, 0)
  | .eLm => fun _ => some fun x => (x.Lf, 0)
  | .eUf3 => fun _ => some fun x => (x.b, 0)
  | .eTd3 => fun _ => some fun x => (x.w34t, 0)
  | .eTd0 | .uTf4 => fun _ => some fun x => (x.w012t, 0)
  | .eQ0 => fun _ => some fun x => (0, x.qW012)
  | .eQ3 => fun _ => some fun x => (0, x.qW34)
  | .eQm => fun _ => some fun x => (x.qf, 0)
  | .eTdY => fun _ => some fun x => (0, x.yT)
  | .eAc => fun _ => some fun x => (0, (3 + x.b - x.wT) + x.yP)
  | .eFy => fun _ => some fun x => (x.py1 + x.py3, x.yP)
  | .ePy1 | .eDyv | .uTf3 | .wYra | .sSy | .dDyo | .dD3y | .oMo => fun _ => some fun x => (x.py1, 0)
  | .uTf2 => fun _ => some fun x => (0, x.w012t)
  | .uCf1 => fun _ => some fun x => (0, x.cwCrt)
  | .uTfc => fun ctx =>
      let nhw := ctx.nhw
      some fun x => (0, min (nhw - x.py1) x.w012t)
  | .uTfq => fun ctx =>
      let nhw := ctx.nhw
      some fun x => (0, min (nhw - x.py1) (x.w012t - x.qW012))
  | .uCfC => fun ctx =>
      let nhw := ctx.nhw
      some fun x => (0, min (nhw - x.py1) x.cwCrt)
  | .uTfn => fun ctx =>
      let nhw := ctx.nhw
      some fun x => (0, min (nhw - x.py1) (x.w012t - x.cwCrt))
  | .uCrL => fun ctx =>
      let nhw := ctx.nhw
      some fun x => (x.cwCr - (nhw - x.py1), 0)
  | .uEn1 => fun _ => some fun x => (if x.py1 == 1 then x.cw012 else 0, 0)
  | .uR35 | .uCr2 | .uCr3 => fun _ => some fun x => (x.cwCrt, 0)
  | .uWy1 | .uWy2 => fun _ => some fun x => (x.py1, 2 * x.cw012t)
  | .uFo4 => fun _ => some fun x => (x.yT, 0)
  | .uLp1 => fun _ => some fun x => (x.cw012, 0)
  | .uLp2 | .uCr4 => fun _ => some fun x => (x.cwCr, 0)
  | .uLp3 => fun _ => some fun x => (x.ewy012, 0)
  | .uLp4 => fun _ => some fun x => (x.ewy34, 0)
  | .uK6 => fun _ => some fun x => (x.k6wt, 0)
  | .uCy => fun _ => some fun x => (x.cyt, 0)
  | .uFp0 | .wLin | .m0Ln => fun _ => some fun x => (if x.py1 == 1 && Nat.ble 1 x.cw012 then 1 else 0, 0)
  | .uFlc => fun ctx =>
      let nhw := ctx.nhw
      some fun x => (x.cwCrt + (if x.cwCrt == 0 then (x.w012t + x.py1 - nhw) else 0), 0)
  | .wPc1 => fun ctx =>
      let nw51 := ctx.nw51
      some fun x => (0, min nw51 x.py1)
  | .wPc0 => fun ctx =>
      let nw52c0 := ctx.nw52c0
      some fun x => (0, min nw52c0 x.py1)
  | .wPc2 => fun ctx =>
      let nw52c1 := ctx.nw52c1
      some fun x => (0, min nw52c1 x.py1)
  | .wPc6 => fun ctx =>
      let nw6 := ctx.nw6
      some fun x => (0, min nw6 x.py1)
  | .wP0 | .sE0 => fun _ => some fun x => (x.cw012, x.cw012t)
  | .b1Fb => fun _ => some fun x => (if x.py1 == 1 && Nat.blt x.b 2 then 1 else 0, 0)
  | .m0V1 => fun _ => some fun x => (x.cwCrt + (if x.cwCrt == 0 then (x.w012t + x.py1 - 2) else 0), 0)
  | .oFb => fun _ => some fun x => (if x.py1 == 2 && Nat.blt x.b 2 then 1 else 0, 0)
  | _ => fun _ => none
  

private lemma eval3R_eq (ctx : Ctx) (r : RowTag) : eval3R r ctx = eval3 ctx r := by cases r <;> rfl

private def eval4R (r : RowTag) : Ctx → Option (V4Rec → Nat × Nat) :=
  match r with
  | .eC4 => fun _ => some fun _ => (1, 0)
  | .eLm => fun _ => some fun x => (x.k, 0)
  | .eTd3 | .uFo1 => fun _ => some fun x => (x.w34t, 0)
  | .eTd0 | .uTo3 => fun _ => some fun x => (x.w012t, 0)
  | .eQ0 => fun _ => some fun x => (0, x.qW012)
  | .eQ3 => fun _ => some fun x => (0, x.qW34)
  | .eQm => fun _ => some fun x => (x.q, 0)
  | .eUo3 => fun _ => some fun x => (x.w34u, 0)
  | .eUo0 => fun _ => some fun x => (x.w012u, 0)
  | .eTdY => fun _ => some fun x => (0, x.yT)
  | .eUoY => fun _ => some fun x => (0, x.yO)
  | .eAc => fun _ => some fun x => (0, x.wA + x.yA)
  | .uTo2 => fun _ => some fun x => (0, x.w012t)
  | .uCo3 => fun _ => some fun x => (0, x.w012tnc)
  | .uToq => fun _ => some fun x => (0, x.w012t - x.qW012)
  | .uWto => fun _ => some fun x => (0, x.w34t + (x.cwCrt - 1))
  | .uCrL | .uR35 | .uCr2 | .uCr3 | .uFlc | .m0V1 => fun _ => some fun x => (x.cwCrt, 0)
  | .uWy1 | .uWy2 => fun _ => some fun x => (0, 2 * x.cw012t)
  | .uFo3 => fun _ => some fun x => (x.yT, 0)
  | .uFo5 => fun _ => some fun x => (x.yA, 0)
  | .uLp1 | .sE0 => fun _ => some fun x => (x.cw012, 0)
  | .uLp2 | .uCr4 => fun _ => some fun x => (x.cwCr, 0)
  | .uLp3 => fun _ => some fun x => (x.ewy012, 0)
  | .uLp4 => fun _ => some fun x => (x.ewy34, 0)
  | .uK6 => fun _ => some fun x => (x.k6wt, 0)
  | .uCy => fun _ => some fun x => (x.cy, 0)
  | .wM2 => fun ctx =>
      let rc := if ctx.nm2 == 1 then 1 else if ctx.nm2 == 2 then 2 else 1
      some fun x => (0, rc * x.yMissPos)
  | .wC2 => fun ctx =>
      let rc := if ctx.nm2 == 1 then 1 else if ctx.nm2 == 2 then 2 else 1
      some fun x => (0, rc * x.cMissPos)
  | .wNo2 | .m1No => fun _ => some fun x => (if x.w012u == 2 then 1 else 0, 0)
  | .b1Cov r1 r2 dY => fun _ =>
      some fun x => (0, if Nat.ble x.w012u 1 && Nat.ble r1 (1 + x.w012u) && Nat.ble r2 x.w34u && Nat.ble dY x.yO then 1 else 0)
  | .m0To => fun _ => some fun x => (if x.cw012t == 1 then 2 else 0, 0)
  | .m0Co => fun _ => some fun x => (if x.cw012t == 1 && x.cwCrt == 2 then 2 else 0, 0)
  | .m1Dc => fun _ => some fun x => (0, x.cMissPos)
  | .m1Dy => fun _ => some fun x => (0, x.yMissPos)
  | .sU0b => fun _ => some fun x => (0, if x.w012u == 0 then 1 else 0)
  | .sEx bv cv => fun _ => some fun x => (0, if x.w012u == 0 && x.w34u == bv && x.yO == cv then 1 else 0)
  | .dC2o => fun _ => some fun x => (0, if Nat.ble x.w012u 1 then 1 else 0)
  | .dDyo => fun _ => some fun x => (0, if Nat.ble x.w012u 1 then x.yO else 0)
  | .dD3y => fun _ => some fun x => (0, if Nat.ble x.w012u 1 then x.w34u + x.yO else 0)
  | .dHic c | .tHic c => fun _ => some fun x => (if Nat.blt c x.cMissPos then 1 else 0, 0)
  | .dLoc c | .tLoc c => fun _ => some fun x => (if Nat.blt x.cMissPos c then 1 else 0, 0)
  | .hS0 r1 r2 dY | .hS1 r1 r2 dY => fun _ =>
      some fun x => (0, if Nat.ble x.w012u 1 && Nat.ble r1 (1 + x.w012u) && Nat.ble r2 x.w34u && Nat.ble dY x.yO then 1 else 0)
  | .hSu => fun ctx =>
      match ctx.br with
      | .n2ConnD _ _ r1_0 r1_1 r2_0 r2_1 d0v d1v =>
        let dY_0 := d0v - r1_0 - r2_0; let dY_1 := d1v - r1_1 - r2_1
        some fun x =>
          let in0 := Nat.ble x.w012u 1 && Nat.ble r1_0 (1 + x.w012u) && Nat.ble r2_0 x.w34u && Nat.ble dY_0 x.yO
          let in1 := Nat.ble x.w012u 1 && Nat.ble r1_1 (1 + x.w012u) && Nat.ble r2_1 x.w34u && Nat.ble dY_1 x.yO
          (if in0 || in1 then 0 else 1, 0)
      | _ => none
  | .oEx m1 => fun _ => some fun x => (0, if Nat.ble x.w012u 1 && x.yO == m1 then 1 else 0)
  | .tWco => fun _ => some fun x => (0, if Nat.ble x.w012u 2 then (2 - x.w012u) * x.covO else 0)
  | .tS0 d0n => fun _ => some fun x => (0, if x.w012u == 0 && Nat.ble d0n x.covO then 1 else 0)
  | .tS1 r2 dY => fun _ =>
      some fun x => (0, if Nat.ble x.w012u 1 && Nat.ble 2 (1 + x.w012u) && Nat.ble r2 x.w34u && Nat.ble dY x.yO then 1 else 0)
  | _ => fun _ => none
  

private lemma eval4R_eq (ctx : Ctx) (r : RowTag) : eval4R r ctx = eval4 ctx r := by cases r <;> rfl

private def evalSR (r : RowTag) : Ctx → Option (Fin 21 → Nat × Nat) :=
  match r with
  | .eRed => fun _ => some fun s => match s.1 with | 0 | 1 => (2, 0) | 2 | 3 => (0, 2) | _ => (0, 0)
  | .eFy | .uNy2 => fun _ => some fun s => match s.1 with | 4 | 5 => (2, 0) | _ => (0, 0)
  | .ePy1 => fun _ => some fun s => match s.1 with | 8 | 9 | 10 | 11 | 12 | 13 => (0, 1) | _ => (0, 0)
  | .eTdH => fun _ => some fun s => match s.1 with | 15 | 16 => (1, 0) | _ => (0, 0)
  | .eR1v | .eR1s | .uR02 | .uR05 | .wRc0 | .wW0c => fun _ => some fun s => if s.1 == 19 then (1, 0) else (0, 0)
  | .eR2v | .eR2s | .uR33 | .wW3c | .sS2 | .sB1 => fun _ => some fun s => if s.1 == 20 then (1, 0) else (0, 0)
  | .eD0 | .eD0s | .uPw2 | .wPc0 | .wCa0 | .wCy0 => fun _ => some fun s => match s.1 with | 9 | 10 => (1, 0) | _ => (0, 0)
  | .eD1 => fun ctx =>
      if ctx.nw52c1 == 1 then some fun s => match s.1 with | 11 | 12 => (1, 0) | _ => (0, 0)
      else some fun s => if s.1 == 8 then (1, 0) else (0, 0)
  | .eD1v | .uPw3 | .wPc2 | .wCa2 => fun _ => some fun s => match s.1 with | 11 | 12 => (1, 0) | _ => (0, 0)
  | .eE2 | .uLp1 | .uC03 | .uC04 | .uC06 | .wP0 | .wLin | .m0E2 | .m0Ln | .sE0 | .tE1 => fun _ =>
      some fun s => if s.1 == 0 then (1, 0) else (0, 0)
  | .uTf1 | .uTf2 | .uTf3 | .uTfc | .uTfq => fun _ => some fun s => if s.1 == 15 then (1, 0) else (0, 0)
  | .uTf4 | .wTf1 => fun _ => some fun s => if s.1 == 15 then (0, 1) else (0, 0)
  | .uTo1 | .uTo2 | .uToq => fun _ => some fun s => if s.1 == 16 then (1, 0) else (0, 0)
  | .uTo3 => fun _ => some fun s => if s.1 == 16 then (0, 1) else (0, 0)
  | .uCf1 | .uCfC => fun _ => some fun s => if s.1 == 17 then (1, 0) else (0, 0)
  | .uCf2 => fun _ => some fun s => match s.1 with | 17 => (1, 0) | 15 => (0, 1) | _ => (0, 0)
  | .uCo2 => fun _ => some fun s => match s.1 with | 18 => (1, 0) | 16 => (0, 1) | _ => (0, 0)
  | .uCo3 => fun _ => some fun s => match s.1 with | 16 => (1, 0) | 18 => (0, 1) | _ => (0, 0)
  | .uWto | .tW0b => fun _ => some fun s => match s.1 with | 20 | 18 => (1, 0) | _ => (0, 0)
  | .uTfn => fun _ => some fun s => match s.1 with | 15 => (1, 0) | 17 => (0, 1) | _ => (0, 0)
  | .uCrL => fun _ => some fun s => match s.1 with | 1 => (1, 0) | 20 | 18 => (0, 1) | _ => (0, 0)
  | .uEn1 => fun _ => some fun s => match s.1 with | 0 => (1, 0) | 19 => (0, 1) | _ => (0, 0)
  | .uR31 => fun _ => some fun s => match s.1 with | 20 => (1, 0) | 1 => (0, 1) | _ => (0, 0)
  | .uR32 => fun _ => some fun s => match s.1 with | 20 | 17 | 18 => (1, 0) | _ => (0, 0)
  | .uR34 => fun _ => some fun s => match s.1 with | 1 => (1, 0) | 20 => (0, 1) | _ => (0, 0)
  | .uR35 => fun _ => some fun s => match s.1 with | 1 => (1, 0) | 20 | 17 | 18 => (0, 1) | _ => (0, 0)
  | .uR01 => fun ctx =>
      let eb := if ctx.nhw == 0 then 0 else if ctx.nhw == 1 then 1 else 2
      some fun s => match s.1 with | 19 => (1, 0) | 0 => (0, eb) | _ => (0, 0)
  | .uR03 => fun _ => some fun s => match s.1 with | 19 | 20 => (1, 0) | _ => (0, 0)
  | .uR04 => fun _ => some fun s => match s.1 with | 0 => (2, 0) | 19 => (0, 1) | _ => (0, 0)
  | .uWy1 | .wYr | .wYra | .sSy | .dDyo | .oMo => fun _ =>
      some fun s => match s.1 with | 19 | 20 => (0, 1) | _ => (0, 0)
  | .uWy2 => fun _ => some fun s => match s.1 with | 19 | 20 | 17 | 18 => (0, 1) | _ => (0, 0)
  | .uLp2 | .uLp6 | .uCr1 | .uCr3 | .uCr4 | .uCr5 | .uFlc | .wN3 => fun _ =>
      some fun s => if s.1 == 1 then (1, 0) else (0, 0)
  | .uLp3 => fun _ => some fun s => match s.1 with | 0 => (0, 2) | 1 => (0, 1) | _ => (0, 0)
  | .uLp4 => fun _ => some fun s => if s.1 == 1 then (0, 1) else (0, 0)
  | .uCy => fun _ => some fun s => match s.1 with | 2 | 3 | 4 | 5 => (1, 0) | _ => (0, 0)
  | .uEp | .uE2 => fun _ => some fun s => if s.1 == 0 then (2, 0) else (0, 0)
  | .uN1c | .m0V1 | .m0Cr => fun _ => some fun s => match s.1 with | 0 | 1 => (1, 0) | _ => (0, 0)
  | .uC05 => fun _ => some fun s => match s.1 with | 2 | 3 => (1, 0) | _ => (0, 0)
  | .uPw1 | .uPy1 | .wPc1 | .wCa1 => fun _ => some fun s => if s.1 == 8 then (1, 0) else (0, 0)
  | .uPw4 | .wPc6 => fun _ => some fun s => if s.1 == 13 then (1, 0) else (0, 0)
  | .uPy2 | .yPy0 => fun _ => some fun s => if s.1 == 9 then (1, 0) else (0, 0)
  | .uPy3 => fun _ => some fun s => match s.1 with | 8 | 10 => (1, 0) | _ => (0, 0)
  | .uPy4 | .yPy1 => fun _ => some fun s => if s.1 == 11 then (1, 0) else (0, 0)
  | .uPy5 => fun _ => some fun s => if s.1 == 12 then (1, 0) else (0, 0)
  | .uPy6 => fun _ => some fun s => match s.1 with | 9 | 11 => (1, 0) | 4 => (2, 0) | _ => (0, 0)
  | .uPy7 => fun _ => some fun s => match s.1 with | 9 | 4 => (1, 0) | _ => (0, 0)
  | .uPy8 => fun _ => some fun s => match s.1 with | 11 | 4 => (1, 0) | _ => (0, 0)
  | .uPy9 => fun _ => some fun s => match s.1 with | 8 | 10 | 12 => (1, 0) | _ => (0, 0)
  | .uPyA => fun _ => some fun s => match s.1 with | 8 | 9 | 10 | 11 | 12 | 13 => (1, 0) | 4 | 5 => (2, 0) | _ => (0, 0)
  | .uP55 => fun _ => some fun s => if s.1 == 4 then (2, 0) else (0, 0)
  | .uP66 => fun _ => some fun s => if s.1 == 5 then (2, 0) else (0, 0)
  | .uS2 => fun _ => some fun s => if s.1 == 14 then (0, 2) else (0, 0)
  | .uRu4 => fun _ => some fun s => match s.1 with | 0 | 1 => (0, 4) | 2 | 3 => (4, 0) | _ => (0, 0)
  | .uLo1 => fun _ => some fun s => match s.1 with | 3 | 6 | 7 => (1, 0) | _ => (0, 0)
  | .uLo2 => fun _ => some fun s => match s.1 with | 0 | 1 => (0, 2) | 6 | 7 => (0, 1) | 2 => (2, 0) | _ => (0, 0)
  | .uNy1 => fun _ => some fun s => match s.1 with | 2 | 4 | 5 => (1, 0) | _ => (0, 0)
  | .uL0 => fun _ => some fun s => match s.1 with | 0 => (0, 2) | 1 | 6 => (0, 1) | _ => (0, 0)
  | .uL3 => fun _ => some fun s => match s.1 with | 1 | 7 => (0, 1) | _ => (0, 0)
  | .uHiy => fun _ => some fun s => match s.1 with | 2 => (0, 2) | 3 => (0, 1) | _ => (0, 0)
  | .wTf0 => fun _ => some fun s => match s.1 with | 15 | 9 | 10 => (1, 0) | _ => (0, 0)
  | .wLc0 => fun _ => some fun s => match s.1 with | 0 | 1 => (0, 1) | 20 => (1, 0) | _ => (0, 0)
  | .wM2 => fun ctx =>
      let lc := if ctx.nm2 == 1 then 2 else if ctx.nm2 == 2 then 3 else 1
      some fun s => match s.1 with | 8 | 11 | 12 | 13 => (lc, 0) | 19 | 20 => (0, lc) | _ => (0, 0)
  | .wC2 => fun ctx =>
      let lc := if ctx.nm2 == 1 then 2 else if ctx.nm2 == 2 then 3 else 1
      some fun s => match s.1 with | 8 | 11 | 12 | 13 => (lc, 0) | _ => (0, 0)
  | .yS2 => fun _ => some fun s => match s.1 with | 4 | 9 | 11 | 14 => (1, 0) | _ => (0, 0)
  | .yP55 => fun _ => some fun s => if s.1 == 4 then (1, 0) else (0, 0)
  | .yP66 => fun _ => some fun s => if s.1 == 5 then (1, 0) else (0, 0)
  | .m0R1 | .m1R1 => fun _ => some fun s => match s.1 with | 19 => (1, 0) | 0 => (0, 1) | _ => (0, 0)
  | .m0R2 | .m1R2 => fun _ => some fun s => match s.1 with | 0 => (1, 0) | 19 => (0, 1) | _ => (0, 0)
  | .m0To => fun _ => some fun s => match s.1 with | 0 => (1, 0) | 16 => (0, 1) | _ => (0, 0)
  | .m0Co => fun _ => some fun s => match s.1 with | 0 => (1, 0) | 18 => (0, 1) | _ => (0, 0)
  | .m1E1 => fun _ => some fun s => if s.1 == 0 then (0, 1) else (0, 0)
  | .m1Dc => fun _ => some fun s => match s.1 with | 9 | 10 => (1, 0) | 11 | 12 => (2, 0) | _ => (0, 0)
  | .m1Dy => fun _ => some fun s => match s.1 with | 9 | 10 => (1, 0) | 11 | 12 => (2, 0) | 19 | 20 => (0, 2) | _ => (0, 0)
  | .dD3y => fun _ => some fun s => if s.1 == 19 then (0, 1) else (0, 0)
  | .dCo2 | .tCo2 => fun _ => some fun s => match s.1 with | 8 | 11 | 12 | 13 => (1, 0) | _ => (0, 0)
  | .hC0 => fun _ => some fun s => if s.1 == 18 then (1, 0) else (0, 0)
  | .hC1 => fun _ => some fun s => match s.1 with | 17 | 9 | 10 => (1, 0) | _ => (0, 0)
  | .tWco => fun _ => some fun s => match s.1 with | 9 | 10 => (1, 0) | 8 | 11 | 12 | 13 => (2, 0) | _ => (0, 0)
  | _ => fun _ => none
  

private lemma evalSR_eq (ctx : Ctx) (r : RowTag) : evalSR r ctx = evalS ctx r := by cases r <;> rfl

private structure W4 where
  p_c1 : Nat := 0
  n_c1 : Nat := 0
  p_k : Nat := 0
  n_k : Nat := 0
  p_q : Nat := 0
  n_q : Nat := 0
  p_w34t : Nat := 0
  n_w34t : Nat := 0
  p_w012t : Nat := 0
  n_w012t : Nat := 0
  p_qW012 : Nat := 0
  n_qW012 : Nat := 0
  p_qW34 : Nat := 0
  n_qW34 : Nat := 0
  p_w34u : Nat := 0
  n_w34u : Nat := 0
  p_w012u : Nat := 0
  n_w012u : Nat := 0
  p_yT : Nat := 0
  n_yT : Nat := 0
  p_yO : Nat := 0
  n_yO : Nat := 0
  p_ac : Nat := 0
  n_ac : Nat := 0
  p_yA : Nat := 0
  n_yA : Nat := 0
  p_cw012 : Nat := 0
  n_cw012 : Nat := 0
  p_cw012t : Nat := 0
  n_cw012t : Nat := 0
  p_cwCr : Nat := 0
  n_cwCr : Nat := 0
  p_cwCrt : Nat := 0
  n_cwCrt : Nat := 0
  p_ewy012 : Nat := 0
  n_ewy012 : Nat := 0
  p_ewy34 : Nat := 0
  n_ewy34 : Nat := 0
  p_k6wt : Nat := 0
  n_k6wt : Nat := 0
  p_cy : Nat := 0
  n_cy : Nat := 0
  p_w012tnc : Nat := 0
  n_w012tnc : Nat := 0
  p_yMiss : Nat := 0
  n_yMiss : Nat := 0
  p_cMiss : Nat := 0
  n_cMiss : Nat := 0
  p_w2 : Nat := 0
  n_w2 : Nat := 0
  rem : List (Bool × Nat × (V4Rec → Nat × Nat)) := []

private def evalW4 (W : W4) (x : V4Rec) : Nat × Nat :=
  let w012t := x.w012t
  let w012u := x.w012u
  let w34u := x.w34u
  let yT := x.yT
  let yO := x.yO
  let p := W.p_c1 + W.p_k * (x.k) + W.p_q * (x.q) + W.p_w34t * (x.w34t) + W.p_w012t * (w012t) + W.p_qW012 * (x.qW012) + W.p_qW34 * (x.qW34) + W.p_w34u * (w34u) + W.p_w012u * (w012u) + W.p_yT * (yT) + W.p_yO * (yO) + W.p_ac * (x.wA + x.yA) + W.p_yA * (x.yA) + W.p_cw012 * (x.cw012) + mulIf0 W.p_cw012t (x.cw012t) + W.p_cwCr * (x.cwCr) + W.p_cwCrt * (x.cwCrt) + W.p_ewy012 * (x.ewy012) + W.p_ewy34 * (x.ewy34) + mulIf0 W.p_k6wt (x.k6wt) + W.p_cy * (x.cy) + mulIf0 W.p_w012tnc (x.w012tnc) + mulIf0 W.p_yMiss (x.yMissPos) + mulIf0 W.p_cMiss (x.cMissPos) + mulIf0 W.p_w2 (if w012u == 2 then 1 else 0)
  let n := W.n_c1 + W.n_k * (x.k) + W.n_q * (x.q) + W.n_w34t * (x.w34t) + W.n_w012t * (w012t) + W.n_qW012 * (x.qW012) + W.n_qW34 * (x.qW34) + W.n_w34u * (w34u) + W.n_w012u * (w012u) + W.n_yT * (yT) + W.n_yO * (yO) + W.n_ac * (x.wA + x.yA) + W.n_yA * (x.yA) + W.n_cw012 * (x.cw012) + mulIf0 W.n_cw012t (x.cw012t) + W.n_cwCr * (x.cwCr) + W.n_cwCrt * (x.cwCrt) + W.n_ewy012 * (x.ewy012) + W.n_ewy34 * (x.ewy34) + mulIf0 W.n_k6wt (x.k6wt) + W.n_cy * (x.cy) + mulIf0 W.n_w012tnc (x.w012tnc) + mulIf0 W.n_yMiss (x.yMissPos) + mulIf0 W.n_cMiss (x.cMissPos) + mulIf0 W.n_w2 (if w012u == 2 then 1 else 0)
  match W.rem with
  | [] => (p, n)
  | rem => dotSplitAux x rem p n

private def evalW4Lin (W : W4) (x : V4Rec) : Int :=
  let w012t := x.w012t
  let w012u := x.w012u
  let w34u := x.w34u
  let yT := x.yT
  let yO := x.yO
  ((W.p_c1 : Int) - (W.n_c1 : Int)) + ((W.p_k : Int) - (W.n_k : Int)) * ((x.k : Nat) : Int) + ((W.p_q : Int) - (W.n_q : Int)) * ((x.q : Nat) : Int) + ((W.p_w34t : Int) - (W.n_w34t : Int)) * ((x.w34t : Nat) : Int) + ((W.p_w012t : Int) - (W.n_w012t : Int)) * ((w012t : Nat) : Int) + ((W.p_qW012 : Int) - (W.n_qW012 : Int)) * ((x.qW012 : Nat) : Int) + ((W.p_qW34 : Int) - (W.n_qW34 : Int)) * ((x.qW34 : Nat) : Int) + ((W.p_w34u : Int) - (W.n_w34u : Int)) * ((w34u : Nat) : Int) + ((W.p_w012u : Int) - (W.n_w012u : Int)) * ((w012u : Nat) : Int) + ((W.p_yT : Int) - (W.n_yT : Int)) * ((yT : Nat) : Int) + ((W.p_yO : Int) - (W.n_yO : Int)) * ((yO : Nat) : Int) + ((W.p_ac : Int) - (W.n_ac : Int)) * ((x.wA + x.yA : Nat) : Int) + ((W.p_yA : Int) - (W.n_yA : Int)) * ((x.yA : Nat) : Int) + ((W.p_cw012 : Int) - (W.n_cw012 : Int)) * ((x.cw012 : Nat) : Int) + ((W.p_cw012t : Int) - (W.n_cw012t : Int)) * ((x.cw012t : Nat) : Int) + ((W.p_cwCr : Int) - (W.n_cwCr : Int)) * ((x.cwCr : Nat) : Int) + ((W.p_cwCrt : Int) - (W.n_cwCrt : Int)) * ((x.cwCrt : Nat) : Int) + ((W.p_ewy012 : Int) - (W.n_ewy012 : Int)) * ((x.ewy012 : Nat) : Int) + ((W.p_ewy34 : Int) - (W.n_ewy34 : Int)) * ((x.ewy34 : Nat) : Int) + ((W.p_k6wt : Int) - (W.n_k6wt : Int)) * ((x.k6wt : Nat) : Int) + ((W.p_cy : Int) - (W.n_cy : Int)) * ((x.cy : Nat) : Int) + ((W.p_w012tnc : Int) - (W.n_w012tnc : Int)) * ((x.w012tnc : Nat) : Int) + ((W.p_yMiss : Int) - (W.n_yMiss : Int)) * ((x.yMissPos : Nat) : Int) + ((W.p_cMiss : Int) - (W.n_cMiss : Int)) * ((x.cMissPos : Nat) : Int) + ((W.p_w2 : Int) - (W.n_w2 : Int)) * ((if w012u == 2 then 1 else 0 : Nat) : Int)

private lemma evalW4_spec_int (W : W4) (x : V4Rec) :
    ((evalW4 W x).1 : Int) - ((evalW4 W x).2 : Int) =
    evalW4Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum := by
  unfold evalW4 evalW4Lin
  cases hrem : W.rem with
  | nil => simp only [mulIf0_eq, List.map_nil, List.sum_nil, add_zero]; push_cast; ring
  | cons hd tl =>
    have hds := dotSplitAux_spec x (hd :: tl)
    simp only [mulIf0_eq] at *
    rw [hds]; push_cast; ring

private def addRowW4 (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W4) : W4 :=
  match r with
  | .eC4 => if isNeg then { W with n_c1 := W.n_c1 + (w) } else { W with p_c1 := W.p_c1 + (w) }
  | .eLm => if isNeg then { W with n_k := W.n_k + (w) } else { W with p_k := W.p_k + (w) }
  | .eQm => if isNeg then { W with n_q := W.n_q + (w) } else { W with p_q := W.p_q + (w) }
  | .eTd3 | .uFo1 => if isNeg then { W with n_w34t := W.n_w34t + (w) } else { W with p_w34t := W.p_w34t + (w) }
  | .eTd0 | .uTo3 => if isNeg then { W with n_w012t := W.n_w012t + (w) } else { W with p_w012t := W.p_w012t + (w) }
  | .uTo2 => if isNeg then { W with p_w012t := W.p_w012t + (w) } else { W with n_w012t := W.n_w012t + (w) }
  | .eQ0 => if isNeg then { W with p_qW012 := W.p_qW012 + (w) } else { W with n_qW012 := W.n_qW012 + (w) }
  | .eQ3 => if isNeg then { W with p_qW34 := W.p_qW34 + (w) } else { W with n_qW34 := W.n_qW34 + (w) }
  | .eUo3 => if isNeg then { W with n_w34u := W.n_w34u + (w) } else { W with p_w34u := W.p_w34u + (w) }
  | .eUo0 => if isNeg then { W with n_w012u := W.n_w012u + (w) } else { W with p_w012u := W.p_w012u + (w) }
  | .eTdY => if isNeg then { W with p_yT := W.p_yT + (w) } else { W with n_yT := W.n_yT + (w) }
  | .uFo3 => if isNeg then { W with n_yT := W.n_yT + (w) } else { W with p_yT := W.p_yT + (w) }
  | .eUoY => if isNeg then { W with p_yO := W.p_yO + (w) } else { W with n_yO := W.n_yO + (w) }
  | .eAc => if isNeg then { W with p_ac := W.p_ac + (w) } else { W with n_ac := W.n_ac + (w) }
  | .uFo5 => if isNeg then { W with n_yA := W.n_yA + (w) } else { W with p_yA := W.p_yA + (w) }
  | .uLp1 | .sE0 => if isNeg then { W with n_cw012 := W.n_cw012 + (w) } else { W with p_cw012 := W.p_cw012 + (w) }
  | .uWy1 | .uWy2 => if isNeg then { W with p_cw012t := W.p_cw012t + (2 * w) } else { W with n_cw012t := W.n_cw012t + (2 * w) }
  | .uLp2 | .uCr4 => if isNeg then { W with n_cwCr := W.n_cwCr + (w) } else { W with p_cwCr := W.p_cwCr + (w) }
  | .uCrL | .uR35 | .uCr2 | .uCr3 | .uFlc | .m0V1 => if isNeg then { W with n_cwCrt := W.n_cwCrt + (w) } else { W with p_cwCrt := W.p_cwCrt + (w) }
  | .uLp3 => if isNeg then { W with n_ewy012 := W.n_ewy012 + (w) } else { W with p_ewy012 := W.p_ewy012 + (w) }
  | .uLp4 => if isNeg then { W with n_ewy34 := W.n_ewy34 + (w) } else { W with p_ewy34 := W.p_ewy34 + (w) }
  | .uK6 => if isNeg then { W with n_k6wt := W.n_k6wt + (w) } else { W with p_k6wt := W.p_k6wt + (w) }
  | .uCy => if isNeg then { W with n_cy := W.n_cy + (w) } else { W with p_cy := W.p_cy + (w) }
  | .uCo3 => if isNeg then { W with p_w012tnc := W.p_w012tnc + (w) } else { W with n_w012tnc := W.n_w012tnc + (w) }
  | .m1Dy => if isNeg then { W with p_yMiss := W.p_yMiss + (w) } else { W with n_yMiss := W.n_yMiss + (w) }
  | .m1Dc => if isNeg then { W with p_cMiss := W.p_cMiss + (w) } else { W with n_cMiss := W.n_cMiss + (w) }
  | .wNo2 | .m1No => if isNeg then { W with n_w2 := W.n_w2 + (w) } else { W with p_w2 := W.p_w2 + (w) }
  | _ => match eval4R r ctx with
    | none => W
    | some f => { W with rem := (isNeg, w, f) :: W.rem }

private def buildW4Aux (ctx : Ctx) : List (CertEntry RowTag) → W4 → W4
  | [], W => W
  | (r, isNeg, w) :: tl, W => buildW4Aux ctx tl (addRowW4 r isNeg w ctx W)

private def buildW4 (ctx : Ctx) (cert : List (CertEntry RowTag)) : W4 :=
  buildW4Aux ctx cert {}


private lemma lpa (p n w x : Nat) : (((p + w : Nat) : Int) - (n : Int)) * (x : Int) = ((p : Int) - (n : Int)) * (x : Int) + (w : Int) * (x : Int) := by push_cast; ring
private lemma lna (p n w x : Nat) : ((p : Int) - ((n + w : Nat) : Int)) * (x : Int) = ((p : Int) - (n : Int)) * (x : Int) - (w : Int) * (x : Int) := by push_cast; ring
private lemma lp1 (p n w : Nat) : ((p + w : Nat) : Int) - (n : Int) = ((p : Int) - (n : Int)) + (w : Int) := by push_cast; ring
private lemma ln1 (p n w : Nat) : (p : Int) - ((n + w : Nat) : Int) = ((p : Int) - (n : Int)) - (w : Int) := by push_cast; ring
private lemma lpm (p n c w x : Nat) : (((p + c * w : Nat) : Int) - (n : Int)) * (x : Int) = ((p : Int) - (n : Int)) * (x : Int) + (c : Int) * ((w : Int) * (x : Int)) := by push_cast; ring
private lemma lnm (p n c w x : Nat) : ((p : Int) - ((n + c * w : Nat) : Int)) * (x : Int) = ((p : Int) - (n : Int)) * (x : Int) - (c : Int) * ((w : Int) * (x : Int)) := by push_cast; ring
private lemma mma (w c x : Int) : w * (c * x) = c * (w * x) := by ring
private lemma mnm (w c x : Int) : -w * (c * x) = -(c * (w * x)) := by ring

set_option maxHeartbeats 400000 in
private lemma evalW4_addRow (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W4) (x : V4Rec) :
    let W' := addRowW4 r isNeg w ctx W
    evalW4Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW4Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    signedWt isNeg w * evalOrZero (eval4 ctx) r x := by
  dsimp only
  unfold addRowW4
  split
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> ring
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> ring
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW4Lin, eval4, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · rw [eval4R_eq]
    cases he : eval4 ctx r with
    | none => simp only [evalOrZero, he, mul_zero, add_zero]
    | some f =>
      simp only [evalOrZero, he, evalW4Lin, List.map_cons, List.sum_cons]
      ring

private lemma buildW4Aux_spec (ctx : Ctx) (cert : List (CertEntry RowTag)) (W : W4) (x : V4Rec) :
    let W' := buildW4Aux ctx cert W
    evalW4Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW4Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * evalOrZero (eval4 ctx) rw.1 x).sum := by
  induction cert generalizing W with
  | nil => simp [buildW4Aux]
  | cons hd tl ih =>
    rcases hd with ⟨r, isNeg, w⟩
    simp only [buildW4Aux, List.map_cons, List.sum_cons]
    rw [ih, evalW4_addRow]; ring

private def flatNonnegW4 (W : W4) (x : V4Rec) : Bool :=
  let (p, n) := evalW4 W x
  Nat.ble n p

private lemma flatNonnegW4_to_dot (ctx : Ctx) (cert : List (CertEntry RowTag)) (x : V4Rec)
    (h : flatNonnegW4 (buildW4 ctx cert) x = true) :
    dotSplitNonneg (dispatchGroup (eval4 ctx) cert) x = true := by
  unfold flatNonnegW4 at h
  have hle : (evalW4 (buildW4 ctx cert) x).2 ≤ (evalW4 (buildW4 ctx cert) x).1 := Nat.le_of_ble_eq_true h
  have h1 := evalW4_spec_int (buildW4 ctx cert) x
  have h2 := buildW4Aux_spec ctx cert {} x
  have h0 : evalW4Lin {} x = 0 := by simp [evalW4Lin]
  simp only [buildW4, h0, List.map_nil, List.sum_nil, add_zero, zero_add] at hle h1 h2
  have h3 := dotSplitAux_spec x (dispatchGroup (eval4 ctx) cert) 0 0
  rw [dispatchGroup_sum] at h3
  unfold dotSplitNonneg
  apply Nat.ble_eq.mpr
  omega

private structure W1 where
  p_c1 : Nat := 0
  n_c1 : Nat := 0
  p_r : Nat := 0
  n_r : Nat := 0
  p_ac : Nat := 0
  n_ac : Nat := 0
  p_td : Nat := 0
  n_td : Nat := 0
  p_uF : Nat := 0
  n_uF : Nat := 0
  p_qd : Nat := 0
  n_qd : Nat := 0
  p_uO : Nat := 0
  n_uO : Nat := 0
  p_c2q : Nat := 0
  n_c2q : Nat := 0
  p_ruo : Nat := 0
  n_ruo : Nat := 0
  p_tc : Nat := 0
  n_tc : Nat := 0
  p_u04 : Nat := 0
  n_u04 : Nat := 0
  p_u13p : Nat := 0
  n_u13p : Nat := 0
  p_u13n : Nat := 0
  n_u13n : Nat := 0
  p_s2 : Nat := 0
  n_s2 : Nat := 0
  rem : List (Bool × Nat × (V1Rec → Nat × Nat)) := []

private def evalW1 (W : W1) (x : V1Rec) : Nat × Nat :=
  let uO := x.uO
  let p := W.p_c1 + W.p_r * (x.r) + W.p_ac * (x.ac) + W.p_td * (x.td) + W.p_uF * (x.uF) + W.p_qd * (x.qd) + W.p_uO * (uO) + mulIf0 W.p_c2q (c2n x.qd) + mulIf0 W.p_ruo (x.r * uO) + mulIf0 W.p_tc (x.tc) + mulIf0 W.p_u04 (if uO == 4 then x.r else 0) + mulIf0 W.p_u13p (if Nat.ble uO 1 then x.r else 0) + mulIf0 W.p_u13n (if Nat.ble 3 uO then x.r else 0) + mulIf0 W.p_s2 (if Nat.ble 2 uO then x.r else 0)
  let n := W.n_c1 + W.n_r * (x.r) + W.n_ac * (x.ac) + W.n_td * (x.td) + W.n_uF * (x.uF) + W.n_qd * (x.qd) + W.n_uO * (uO) + mulIf0 W.n_c2q (c2n x.qd) + mulIf0 W.n_ruo (x.r * uO) + mulIf0 W.n_tc (x.tc) + mulIf0 W.n_u04 (if uO == 4 then x.r else 0) + mulIf0 W.n_u13p (if Nat.ble uO 1 then x.r else 0) + mulIf0 W.n_u13n (if Nat.ble 3 uO then x.r else 0) + mulIf0 W.n_s2 (if Nat.ble 2 uO then x.r else 0)
  match W.rem with
  | [] => (p, n)
  | rem => dotSplitAux x rem p n

private def evalW1Lin (W : W1) (x : V1Rec) : Int :=
  let uO := x.uO
  ((W.p_c1 : Int) - (W.n_c1 : Int)) + ((W.p_r : Int) - (W.n_r : Int)) * ((x.r : Nat) : Int) + ((W.p_ac : Int) - (W.n_ac : Int)) * ((x.ac : Nat) : Int) + ((W.p_td : Int) - (W.n_td : Int)) * ((x.td : Nat) : Int) + ((W.p_uF : Int) - (W.n_uF : Int)) * ((x.uF : Nat) : Int) + ((W.p_qd : Int) - (W.n_qd : Int)) * ((x.qd : Nat) : Int) + ((W.p_uO : Int) - (W.n_uO : Int)) * ((uO : Nat) : Int) + ((W.p_c2q : Int) - (W.n_c2q : Int)) * ((c2n x.qd : Nat) : Int) + ((W.p_ruo : Int) - (W.n_ruo : Int)) * ((x.r * uO : Nat) : Int) + ((W.p_tc : Int) - (W.n_tc : Int)) * ((x.tc : Nat) : Int) + ((W.p_u04 : Int) - (W.n_u04 : Int)) * ((if uO == 4 then x.r else 0 : Nat) : Int) + ((W.p_u13p : Int) - (W.n_u13p : Int)) * ((if Nat.ble uO 1 then x.r else 0 : Nat) : Int) + ((W.p_u13n : Int) - (W.n_u13n : Int)) * ((if Nat.ble 3 uO then x.r else 0 : Nat) : Int) + ((W.p_s2 : Int) - (W.n_s2 : Int)) * ((if Nat.ble 2 uO then x.r else 0 : Nat) : Int)

private lemma evalW1_spec_int (W : W1) (x : V1Rec) :
    ((evalW1 W x).1 : Int) - ((evalW1 W x).2 : Int) =
    evalW1Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum := by
  unfold evalW1 evalW1Lin
  cases hrem : W.rem with
  | nil => simp only [mulIf0_eq, List.map_nil, List.sum_nil, add_zero]; push_cast; ring
  | cons hd tl =>
    have hds := dotSplitAux_spec x (hd :: tl)
    simp only [mulIf0_eq] at *
    rw [hds]; push_cast; ring

private def addRowW1 (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W1) : W1 :=
  match r with
  | .eC1 => if isNeg then { W with n_c1 := W.n_c1 + (w) } else { W with p_c1 := W.p_c1 + (w) }
  | .eUf3 | .uWuf => if isNeg then { W with p_uF := W.p_uF + (w) } else { W with n_uF := W.n_uF + (w) }
  | .eTd3 | .uWtd => if isNeg then { W with p_td := W.p_td + (w) } else { W with n_td := W.n_td + (w) }
  | .eQ3 | .eQs => if isNeg then { W with n_qd := W.n_qd + (w) } else { W with p_qd := W.p_qd + (w) }
  | .eUo3 => if isNeg then { W with p_uO := W.p_uO + (w) } else { W with n_uO := W.n_uO + (w) }
  | .eAc => if isNeg then { W with n_ac := W.n_ac + (w) } else { W with p_ac := W.p_ac + (w) }
  | .eRed | .uLp6 | .uC01 => if isNeg then { W with p_r := W.p_r + (w) } else { W with n_r := W.n_r + (w) }
  | .uLp4 | .uLo2 => if isNeg then { W with n_r := W.n_r + (w) } else { W with p_r := W.p_r + (w) }
  | .uC2q => if isNeg then { W with n_c2q := W.n_c2q + (w) } else { W with p_c2q := W.p_c2q + (w) }
  | .uWpd | .uMpd => if isNeg then { W with n_r := W.n_r + (w), n_ac := W.n_ac + (w) } else { W with p_r := W.p_r + (w), p_ac := W.p_ac + (w) }
  | .uMru => if isNeg then { W with n_r := W.n_r + (w), n_ac := W.n_ac + (w), n_td := W.n_td + (w) } else { W with p_r := W.p_r + (w), p_ac := W.p_ac + (w), p_td := W.p_td + (w) }
  | .uRu4 => if isNeg then { W with n_r := W.n_r + (4 * w), p_ruo := W.p_ruo + (w) } else { W with p_r := W.p_r + (4 * w), n_ruo := W.n_ruo + (w) }
  | .uTc => if isNeg then { W with p_tc := W.p_tc + (w) } else { W with n_tc := W.n_tc + (w) }
  | .uU04 => if isNeg then { W with p_u04 := W.p_u04 + (w) } else { W with n_u04 := W.n_u04 + (w) }
  | .uU13 => if isNeg then { W with n_u13p := W.n_u13p + (w), p_u13n := W.p_u13n + (w) } else { W with p_u13p := W.p_u13p + (w), n_u13n := W.n_u13n + (w) }
  | .uS2 => if isNeg then { W with p_s2 := W.p_s2 + (w) } else { W with n_s2 := W.n_s2 + (w) }
  | _ => match eval1R r ctx with
    | none => W
    | some f => { W with rem := (isNeg, w, f) :: W.rem }

private def buildW1Aux (ctx : Ctx) : List (CertEntry RowTag) → W1 → W1
  | [], W => W
  | (r, isNeg, w) :: tl, W => buildW1Aux ctx tl (addRowW1 r isNeg w ctx W)

private def buildW1 (ctx : Ctx) (cert : List (CertEntry RowTag)) : W1 :=
  buildW1Aux ctx cert {}

set_option maxHeartbeats 400000 in
private lemma evalW1_addRow (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W1) (x : V1Rec) :
    let W' := addRowW1 r isNeg w ctx W
    evalW1Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW1Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    signedWt isNeg w * evalOrZero (eval1 ctx) r x := by
  dsimp only
  unfold addRowW1
  split
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> ring
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : (x.uO == 4) = true <;> simp only [Bool.false_eq_true, ↓reduceIte, h, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · by_cases h1 : Nat.ble x.uO 1 = true <;> by_cases h3 : Nat.ble 3 x.uO = true
    · have := Nat.ble_eq.mp h1; have := Nat.ble_eq.mp h3; omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : Nat.ble 2 x.uO = true <;> simp only [Bool.false_eq_true, ↓reduceIte, h, evalW1Lin, eval1, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · rw [eval1R_eq]
    cases he : eval1 ctx r with
    | none => simp only [evalOrZero, he, mul_zero, add_zero]
    | some f =>
      simp only [evalOrZero, he, evalW1Lin, List.map_cons, List.sum_cons]
      ring

private lemma buildW1Aux_spec (ctx : Ctx) (cert : List (CertEntry RowTag)) (W : W1) (x : V1Rec) :
    let W' := buildW1Aux ctx cert W
    evalW1Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW1Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * evalOrZero (eval1 ctx) rw.1 x).sum := by
  induction cert generalizing W with
  | nil => simp [buildW1Aux]
  | cons hd tl ih =>
    rcases hd with ⟨r, isNeg, w⟩
    simp only [buildW1Aux, List.map_cons, List.sum_cons]
    rw [ih, evalW1_addRow]; ring

private def flatNonnegW1 (W : W1) (x : V1Rec) : Bool :=
  let (p, n) := evalW1 W x
  Nat.ble n p

private lemma flatNonnegW1_to_dot (ctx : Ctx) (cert : List (CertEntry RowTag)) (x : V1Rec)
    (h : flatNonnegW1 (buildW1 ctx cert) x = true) :
    dotSplitNonneg (dispatchGroup (eval1 ctx) cert) x = true := by
  unfold flatNonnegW1 at h
  have hle : (evalW1 (buildW1 ctx cert) x).2 ≤ (evalW1 (buildW1 ctx cert) x).1 := Nat.le_of_ble_eq_true h
  have h1 := evalW1_spec_int (buildW1 ctx cert) x
  have h2 := buildW1Aux_spec ctx cert {} x
  have h0 : evalW1Lin {} x = 0 := by simp [evalW1Lin]
  simp only [buildW1, h0, List.map_nil, List.sum_nil, add_zero, zero_add] at hle h1 h2
  have h3 := dotSplitAux_spec x (dispatchGroup (eval1 ctx) cert) 0 0
  rw [dispatchGroup_sum] at h3
  unfold dotSplitNonneg
  apply Nat.ble_eq.mpr
  omega

private structure W0 where
  p_c1 : Nat := 0
  n_c1 : Nat := 0
  p_r : Nat := 0
  n_r : Nat := 0
  p_ac : Nat := 0
  n_ac : Nat := 0
  p_td : Nat := 0
  n_td : Nat := 0
  p_qd : Nat := 0
  n_qd : Nat := 0
  p_uc0 : Nat := 0
  n_uc0 : Nat := 0
  p_uO : Nat := 0
  n_uO : Nat := 0
  p_c2q : Nat := 0
  n_c2q : Nat := 0
  p_ruo : Nat := 0
  n_ruo : Nat := 0
  p_tc : Nat := 0
  n_tc : Nat := 0
  p_hi1 : Nat := 0
  n_hi1 : Nat := 0
  p_hir : Nat := 0
  n_hir : Nat := 0
  p_hitd : Nat := 0
  n_hitd : Nat := 0
  p_hiqd : Nat := 0
  n_hiqd : Nat := 0
  p_lor : Nat := 0
  n_lor : Nat := 0
  p_lotd : Nat := 0
  n_lotd : Nat := 0
  p_w0 : Nat := 0
  n_w0 : Nat := 0
  p_w1 : Nat := 0
  n_w1 : Nat := 0
  p_w51 : Nat := 0
  n_w51 : Nat := 0
  p_m2r : Nat := 0
  n_m2r : Nat := 0
  p_m2td : Nat := 0
  n_m2td : Nat := 0
  p_u04 : Nat := 0
  n_u04 : Nat := 0
  p_u13p : Nat := 0
  n_u13p : Nat := 0
  p_u13n : Nat := 0
  n_u13n : Nat := 0
  rem : List (Bool × Nat × (V0Rec → Nat × Nat)) := []

private def evalW0 (W : W0) (x : V0Rec) : Nat × Nat :=
  let uO := x.uO
  let hi := x.isHi
  let m2 := x.isM2
  let p := W.p_c1 + W.p_r * (x.r) + W.p_ac * (x.ac) + W.p_td * (x.td) + W.p_qd * (x.qd) + W.p_uc0 * (x.uc0) + W.p_uO * (uO) + mulIf0 W.p_c2q (c2n x.qd) + mulIf0 W.p_ruo (x.r * uO) + mulIf0 W.p_tc (x.tc) + mulIf0 W.p_hi1 (if hi then 1 else 0) + mulIf0 W.p_hir (if hi then x.r else 0) + mulIf0 W.p_hitd (if hi then x.td else 0) + mulIf0 W.p_hiqd (if hi then x.qd else 0) + mulIf0 W.p_lor (if !hi then x.r else 0) + mulIf0 W.p_lotd (if !hi then x.td else 0) + mulIf0 W.p_w0 (if x.isW52c0 then 1 else 0) + mulIf0 W.p_w1 (if x.isW52c1 then 1 else 0) + mulIf0 W.p_w51 (if x.isW51 then 1 else 0) + mulIf0 W.p_m2r (if m2 then x.r else 0) + mulIf0 W.p_m2td (if m2 then x.td else 0) + mulIf0 W.p_u04 (if uO == 4 then x.r else 0) + mulIf0 W.p_u13p (if Nat.ble uO 1 then x.r else 0) + mulIf0 W.p_u13n (if Nat.ble 3 uO then x.r else 0)
  let n := W.n_c1 + W.n_r * (x.r) + W.n_ac * (x.ac) + W.n_td * (x.td) + W.n_qd * (x.qd) + W.n_uc0 * (x.uc0) + W.n_uO * (uO) + mulIf0 W.n_c2q (c2n x.qd) + mulIf0 W.n_ruo (x.r * uO) + mulIf0 W.n_tc (x.tc) + mulIf0 W.n_hi1 (if hi then 1 else 0) + mulIf0 W.n_hir (if hi then x.r else 0) + mulIf0 W.n_hitd (if hi then x.td else 0) + mulIf0 W.n_hiqd (if hi then x.qd else 0) + mulIf0 W.n_lor (if !hi then x.r else 0) + mulIf0 W.n_lotd (if !hi then x.td else 0) + mulIf0 W.n_w0 (if x.isW52c0 then 1 else 0) + mulIf0 W.n_w1 (if x.isW52c1 then 1 else 0) + mulIf0 W.n_w51 (if x.isW51 then 1 else 0) + mulIf0 W.n_m2r (if m2 then x.r else 0) + mulIf0 W.n_m2td (if m2 then x.td else 0) + mulIf0 W.n_u04 (if uO == 4 then x.r else 0) + mulIf0 W.n_u13p (if Nat.ble uO 1 then x.r else 0) + mulIf0 W.n_u13n (if Nat.ble 3 uO then x.r else 0)
  match W.rem with
  | [] => (p, n)
  | rem => dotSplitAux x rem p n

private def evalW0Lin (W : W0) (x : V0Rec) : Int :=
  let uO := x.uO
  let hi := x.isHi
  let m2 := x.isM2
  ((W.p_c1 : Int) - (W.n_c1 : Int)) + ((W.p_r : Int) - (W.n_r : Int)) * ((x.r : Nat) : Int) + ((W.p_ac : Int) - (W.n_ac : Int)) * ((x.ac : Nat) : Int) + ((W.p_td : Int) - (W.n_td : Int)) * ((x.td : Nat) : Int) + ((W.p_qd : Int) - (W.n_qd : Int)) * ((x.qd : Nat) : Int) + ((W.p_uc0 : Int) - (W.n_uc0 : Int)) * ((x.uc0 : Nat) : Int) + ((W.p_uO : Int) - (W.n_uO : Int)) * ((uO : Nat) : Int) + ((W.p_c2q : Int) - (W.n_c2q : Int)) * ((c2n x.qd : Nat) : Int) + ((W.p_ruo : Int) - (W.n_ruo : Int)) * ((x.r * uO : Nat) : Int) + ((W.p_tc : Int) - (W.n_tc : Int)) * ((x.tc : Nat) : Int) + ((W.p_hi1 : Int) - (W.n_hi1 : Int)) * ((if hi then 1 else 0 : Nat) : Int) + ((W.p_hir : Int) - (W.n_hir : Int)) * ((if hi then x.r else 0 : Nat) : Int) + ((W.p_hitd : Int) - (W.n_hitd : Int)) * ((if hi then x.td else 0 : Nat) : Int) + ((W.p_hiqd : Int) - (W.n_hiqd : Int)) * ((if hi then x.qd else 0 : Nat) : Int) + ((W.p_lor : Int) - (W.n_lor : Int)) * ((if !hi then x.r else 0 : Nat) : Int) + ((W.p_lotd : Int) - (W.n_lotd : Int)) * ((if !hi then x.td else 0 : Nat) : Int) + ((W.p_w0 : Int) - (W.n_w0 : Int)) * ((if x.isW52c0 then 1 else 0 : Nat) : Int) + ((W.p_w1 : Int) - (W.n_w1 : Int)) * ((if x.isW52c1 then 1 else 0 : Nat) : Int) + ((W.p_w51 : Int) - (W.n_w51 : Int)) * ((if x.isW51 then 1 else 0 : Nat) : Int) + ((W.p_m2r : Int) - (W.n_m2r : Int)) * ((if m2 then x.r else 0 : Nat) : Int) + ((W.p_m2td : Int) - (W.n_m2td : Int)) * ((if m2 then x.td else 0 : Nat) : Int) + ((W.p_u04 : Int) - (W.n_u04 : Int)) * ((if uO == 4 then x.r else 0 : Nat) : Int) + ((W.p_u13p : Int) - (W.n_u13p : Int)) * ((if Nat.ble uO 1 then x.r else 0 : Nat) : Int) + ((W.p_u13n : Int) - (W.n_u13n : Int)) * ((if Nat.ble 3 uO then x.r else 0 : Nat) : Int)

private lemma evalW0_spec_int (W : W0) (x : V0Rec) :
    ((evalW0 W x).1 : Int) - ((evalW0 W x).2 : Int) =
    evalW0Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum := by
  unfold evalW0 evalW0Lin
  cases hrem : W.rem with
  | nil => simp only [mulIf0_eq, List.map_nil, List.sum_nil, add_zero]; push_cast; ring
  | cons hd tl =>
    have hds := dotSplitAux_spec x (hd :: tl)
    simp only [mulIf0_eq] at *
    rw [hds]; push_cast; ring

private def addRowW0 (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W0) : W0 :=
  match r with
  | .eC0 => if isNeg then { W with n_c1 := W.n_c1 + (w) } else { W with p_c1 := W.p_c1 + (w) }
  | .eNhw => if isNeg then { W with n_hi1 := W.n_hi1 + (w) } else { W with p_hi1 := W.p_hi1 + (w) }
  | .eWa0 | .eWaU => if isNeg then { W with n_uc0 := W.n_uc0 + (w) } else { W with p_uc0 := W.p_uc0 + (w) }
  | .eTd0 => if isNeg then { W with p_td := W.p_td + (w) } else { W with n_td := W.n_td + (w) }
  | .eQ0 | .eQs => if isNeg then { W with n_qd := W.n_qd + (w) } else { W with p_qd := W.p_qd + (w) }
  | .eUo0 => if isNeg then { W with p_uO := W.p_uO + (w) } else { W with n_uO := W.n_uO + (w) }
  | .eAc => if isNeg then { W with n_ac := W.n_ac + (w) } else { W with p_ac := W.p_ac + (w) }
  | .eRed => if isNeg then { W with p_r := W.p_r + (w) } else { W with n_r := W.n_r + (w) }
  | .uLp3 | .uLo2 => if isNeg then { W with n_r := W.n_r + (w) } else { W with p_r := W.p_r + (w) }
  | .eTdH => if isNeg then { W with p_hitd := W.p_hitd + (w) } else { W with n_hitd := W.n_hitd + (w) }
  | .eW0 => if isNeg then { W with n_w0 := W.n_w0 + (w) } else { W with p_w0 := W.p_w0 + (w) }
  | .eW1 => if isNeg then { W with n_w1 := W.n_w1 + (w) } else { W with p_w1 := W.p_w1 + (w) }
  | .eW51 => if isNeg then { W with n_w51 := W.n_w51 + (w) } else { W with p_w51 := W.p_w51 + (w) }
  | .eDyv | .wYr | .wYra | .sSy | .dDyo | .dD3y | .oMo => if isNeg then { W with n_hir := W.n_hir + (w) } else { W with p_hir := W.p_hir + (w) }
  | .uR03 => if isNeg then { W with p_hir := W.p_hir + (w) } else { W with n_hir := W.n_hir + (w) }
  | .uTfq | .uToq => if isNeg then { W with p_hiqd := W.p_hiqd + (w) } else { W with n_hiqd := W.n_hiqd + (w) }
  | .uWy1 => if isNeg then { W with n_hir := W.n_hir + (w), n_hitd := W.n_hitd + (w), n_hiqd := W.n_hiqd + (w) } else { W with p_hir := W.p_hir + (w), p_hitd := W.p_hitd + (w), p_hiqd := W.p_hiqd + (w) }
  | .uWy2 => if isNeg then { W with n_hir := W.n_hir + (w), n_hitd := W.n_hitd + (2 * w), n_hiqd := W.n_hiqd + (w) } else { W with p_hir := W.p_hir + (w), p_hitd := W.p_hitd + (2 * w), p_hiqd := W.p_hiqd + (w) }
  | .uN1c | .m0E2 | .m0Cr => if isNeg then { W with p_lor := W.p_lor + (w) } else { W with n_lor := W.n_lor + (w) }
  | .uFlc | .m0V1 => if isNeg then { W with p_lor := W.p_lor + (w), p_lotd := W.p_lotd + (w) } else { W with n_lor := W.n_lor + (w), n_lotd := W.n_lotd + (w) }
  | .uC2q => if isNeg then { W with n_c2q := W.n_c2q + (w) } else { W with p_c2q := W.p_c2q + (w) }
  | .uMpd => if isNeg then { W with n_r := W.n_r + (w), n_ac := W.n_ac + (w) } else { W with p_r := W.p_r + (w), p_ac := W.p_ac + (w) }
  | .uMru => if isNeg then { W with n_r := W.n_r + (w), n_ac := W.n_ac + (w), n_td := W.n_td + (w) } else { W with p_r := W.p_r + (w), p_ac := W.p_ac + (w), p_td := W.p_td + (w) }
  | .uRu4 => if isNeg then { W with n_r := W.n_r + (4 * w), p_ruo := W.p_ruo + (w) } else { W with p_r := W.p_r + (4 * w), n_ruo := W.n_ruo + (w) }
  | .uTc => if isNeg then { W with p_tc := W.p_tc + (w) } else { W with n_tc := W.n_tc + (w) }
  | .wTf0 => if isNeg then { W with p_m2td := W.p_m2td + (w) } else { W with n_m2td := W.n_m2td + (w) }
  | .wTf1 => if isNeg then { W with n_m2td := W.n_m2td + (w) } else { W with p_m2td := W.p_m2td + (w) }
  | .dCo2 | .tCo2 => if isNeg then { W with n_m2r := W.n_m2r + (w) } else { W with p_m2r := W.p_m2r + (w) }
  | .tWco => if isNeg then { W with n_r := W.n_r + (w), n_m2r := W.n_m2r + (w) } else { W with p_r := W.p_r + (w), p_m2r := W.p_m2r + (w) }
  | .uU04 => if isNeg then { W with p_u04 := W.p_u04 + (w) } else { W with n_u04 := W.n_u04 + (w) }
  | .uU13 => if isNeg then { W with n_u13p := W.n_u13p + (w), p_u13n := W.p_u13n + (w) } else { W with p_u13p := W.p_u13p + (w), n_u13n := W.n_u13n + (w) }
  | _ => match eval0R r ctx with
    | none => W
    | some f => { W with rem := (isNeg, w, f) :: W.rem }

private def buildW0Aux (ctx : Ctx) : List (CertEntry RowTag) → W0 → W0
  | [], W => W
  | (r, isNeg, w) :: tl, W => buildW0Aux ctx tl (addRowW0 r isNeg w ctx W)

private def buildW0 (ctx : Ctx) (cert : List (CertEntry RowTag)) : W0 :=
  buildW0Aux ctx cert {}

set_option maxHeartbeats 600000 in
private lemma evalW0_addRow (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W0) (x : V0Rec) :
    let W' := addRowW0 r isNeg w ctx W
    evalW0Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW0Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    signedWt isNeg w * evalOrZero (eval0 ctx) r x := by
  dsimp only
  unfold addRowW0
  split
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> ring
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> ring
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isM2 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isM2 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isM2 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isM2 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isM2 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> ring
  · cases isNeg <;> by_cases h : (x.uO == 4) = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · by_cases h1 : Nat.ble x.uO 1 = true <;> by_cases h3 : Nat.ble 3 x.uO = true
    · have := Nat.ble_eq.mp h1; have := Nat.ble_eq.mp h3; omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW0Lin, eval0, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · rw [eval0R_eq]
    cases he : eval0 ctx r with
    | none => simp only [evalOrZero, he, mul_zero, add_zero]
    | some f =>
      simp only [evalOrZero, he, evalW0Lin, List.map_cons, List.sum_cons]
      ring

private lemma buildW0Aux_spec (ctx : Ctx) (cert : List (CertEntry RowTag)) (W : W0) (x : V0Rec) :
    let W' := buildW0Aux ctx cert W
    evalW0Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW0Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * evalOrZero (eval0 ctx) rw.1 x).sum := by
  induction cert generalizing W with
  | nil => simp [buildW0Aux]
  | cons hd tl ih =>
    rcases hd with ⟨r, isNeg, w⟩
    simp only [buildW0Aux, List.map_cons, List.sum_cons]
    rw [ih, evalW0_addRow]; ring

private def flatNonnegW0 (W : W0) (x : V0Rec) : Bool :=
  let (p, n) := evalW0 W x
  Nat.ble n p

private lemma flatNonnegW0_to_dot (ctx : Ctx) (cert : List (CertEntry RowTag)) (x : V0Rec)
    (h : flatNonnegW0 (buildW0 ctx cert) x = true) :
    dotSplitNonneg (dispatchGroup (eval0 ctx) cert) x = true := by
  unfold flatNonnegW0 at h
  have hle : (evalW0 (buildW0 ctx cert) x).2 ≤ (evalW0 (buildW0 ctx cert) x).1 := Nat.le_of_ble_eq_true h
  have h1 := evalW0_spec_int (buildW0 ctx cert) x
  have h2 := buildW0Aux_spec ctx cert {} x
  have h0 : evalW0Lin {} x = 0 := by simp [evalW0Lin]
  simp only [buildW0, h0, List.map_nil, List.sum_nil, add_zero, zero_add] at hle h1 h2
  have h3 := dotSplitAux_spec x (dispatchGroup (eval0 ctx) cert) 0 0
  rw [dispatchGroup_sum] at h3
  unfold dotSplitNonneg
  apply Nat.ble_eq.mpr
  omega

private structure W2 where
  p_c1 : Nat := 0
  n_c1 : Nat := 0
  p_r : Nat := 0
  n_r : Nat := 0
  p_ac : Nat := 0
  n_ac : Nat := 0
  p_td : Nat := 0
  n_td : Nat := 0
  p_qd : Nat := 0
  n_qd : Nat := 0
  p_uc0 : Nat := 0
  n_uc0 : Nat := 0
  p_uO : Nat := 0
  n_uO : Nat := 0
  p_c2q : Nat := 0
  n_c2q : Nat := 0
  p_ru : Nat := 0
  n_ru : Nat := 0
  p_tc : Nat := 0
  n_tc : Nat := 0
  p_hi1 : Nat := 0
  n_hi1 : Nat := 0
  p_hirm1 : Nat := 0
  n_hirm1 : Nat := 0
  p_lorm1 : Nat := 0
  n_lorm1 : Nat := 0
  p_y0 : Nat := 0
  n_y0 : Nat := 0
  p_y1 : Nat := 0
  n_y1 : Nat := 0
  p_y6 : Nat := 0
  n_y6 : Nat := 0
  p_p66 : Nat := 0
  n_p66 : Nat := 0
  p_y0fc : Nat := 0
  n_y0fc : Nat := 0
  p_y1fc : Nat := 0
  n_y1fc : Nat := 0
  p_u04p : Nat := 0
  n_u04p : Nat := 0
  p_u04n : Nat := 0
  n_u04n : Nat := 0
  p_u13p : Nat := 0
  n_u13p : Nat := 0
  p_u13n : Nat := 0
  n_u13n : Nat := 0
  rem : List (Bool × Nat × (V2Rec → Nat × Nat)) := []

private def evalW2 (W : W2) (x : V2Rec) : Nat × Nat :=
  let rm1 := x.r - 1
  let hi := x.isHi
  let ac := x.ac
  let p := W.p_c1 + W.p_r * (x.r) + W.p_ac * (ac) + W.p_td * (x.td) + W.p_qd * (x.qd) + W.p_uc0 * (x.uc0) + W.p_uO * (x.uO) + mulIf0 W.p_c2q (c2n x.qd) + mulIf0 W.p_ru (x.ru) + mulIf0 W.p_tc (x.tc) + mulIf0 W.p_hi1 (if hi then 1 else 0) + mulIf0 W.p_hirm1 (if hi then rm1 else 0) + mulIf0 W.p_lorm1 (if !hi then rm1 else 0) + mulIf0 W.p_y0 (if x.isY52c0 then 1 else 0) + mulIf0 W.p_y1 (if x.isY52c1 then 1 else 0) + mulIf0 W.p_y6 (if x.isY6 then 1 else 0) + mulIf0 W.p_p66 (x.pyy66cap) + mulIf0 W.p_y0fc (if x.isY52c0 then x.fcap else 0) + mulIf0 W.p_y1fc (if x.isY52c1 then x.fcap else 0) + mulIf0 W.p_u04p (if x.uO == 0 then rm1 else 0) + mulIf0 W.p_u04n (if x.uO == 4 then rm1 else 0) + mulIf0 W.p_u13p (if Nat.ble x.uO 1 then rm1 else 0) + mulIf0 W.p_u13n (if Nat.ble 3 x.uO then rm1 else 0)
  let n := W.n_c1 + W.n_r * (x.r) + W.n_ac * (ac) + W.n_td * (x.td) + W.n_qd * (x.qd) + W.n_uc0 * (x.uc0) + W.n_uO * (x.uO) + mulIf0 W.n_c2q (c2n x.qd) + mulIf0 W.n_ru (x.ru) + mulIf0 W.n_tc (x.tc) + mulIf0 W.n_hi1 (if hi then 1 else 0) + mulIf0 W.n_hirm1 (if hi then rm1 else 0) + mulIf0 W.n_lorm1 (if !hi then rm1 else 0) + mulIf0 W.n_y0 (if x.isY52c0 then 1 else 0) + mulIf0 W.n_y1 (if x.isY52c1 then 1 else 0) + mulIf0 W.n_y6 (if x.isY6 then 1 else 0) + mulIf0 W.n_p66 (x.pyy66cap) + mulIf0 W.n_y0fc (if x.isY52c0 then x.fcap else 0) + mulIf0 W.n_y1fc (if x.isY52c1 then x.fcap else 0) + mulIf0 W.n_u04p (if x.uO == 0 then rm1 else 0) + mulIf0 W.n_u04n (if x.uO == 4 then rm1 else 0) + mulIf0 W.n_u13p (if Nat.ble x.uO 1 then rm1 else 0) + mulIf0 W.n_u13n (if Nat.ble 3 x.uO then rm1 else 0)
  match W.rem with
  | [] => (p, n)
  | rem => dotSplitAux x rem p n

private def evalW2Lin (W : W2) (x : V2Rec) : Int :=
  let rm1 := x.r - 1
  let hi := x.isHi
  let ac := x.ac
  ((W.p_c1 : Int) - (W.n_c1 : Int)) + ((W.p_r : Int) - (W.n_r : Int)) * ((x.r : Nat) : Int) + ((W.p_ac : Int) - (W.n_ac : Int)) * ((ac : Nat) : Int) + ((W.p_td : Int) - (W.n_td : Int)) * ((x.td : Nat) : Int) + ((W.p_qd : Int) - (W.n_qd : Int)) * ((x.qd : Nat) : Int) + ((W.p_uc0 : Int) - (W.n_uc0 : Int)) * ((x.uc0 : Nat) : Int) + ((W.p_uO : Int) - (W.n_uO : Int)) * ((x.uO : Nat) : Int) + ((W.p_c2q : Int) - (W.n_c2q : Int)) * ((c2n x.qd : Nat) : Int) + ((W.p_ru : Int) - (W.n_ru : Int)) * ((x.ru : Nat) : Int) + ((W.p_tc : Int) - (W.n_tc : Int)) * ((x.tc : Nat) : Int) + ((W.p_hi1 : Int) - (W.n_hi1 : Int)) * ((if hi then 1 else 0 : Nat) : Int) + ((W.p_hirm1 : Int) - (W.n_hirm1 : Int)) * ((if hi then rm1 else 0 : Nat) : Int) + ((W.p_lorm1 : Int) - (W.n_lorm1 : Int)) * ((if !hi then rm1 else 0 : Nat) : Int) + ((W.p_y0 : Int) - (W.n_y0 : Int)) * ((if x.isY52c0 then 1 else 0 : Nat) : Int) + ((W.p_y1 : Int) - (W.n_y1 : Int)) * ((if x.isY52c1 then 1 else 0 : Nat) : Int) + ((W.p_y6 : Int) - (W.n_y6 : Int)) * ((if x.isY6 then 1 else 0 : Nat) : Int) + ((W.p_p66 : Int) - (W.n_p66 : Int)) * ((x.pyy66cap : Nat) : Int) + ((W.p_y0fc : Int) - (W.n_y0fc : Int)) * ((if x.isY52c0 then x.fcap else 0 : Nat) : Int) + ((W.p_y1fc : Int) - (W.n_y1fc : Int)) * ((if x.isY52c1 then x.fcap else 0 : Nat) : Int) + ((W.p_u04p : Int) - (W.n_u04p : Int)) * ((if x.uO == 0 then rm1 else 0 : Nat) : Int) + ((W.p_u04n : Int) - (W.n_u04n : Int)) * ((if x.uO == 4 then rm1 else 0 : Nat) : Int) + ((W.p_u13p : Int) - (W.n_u13p : Int)) * ((if Nat.ble x.uO 1 then rm1 else 0 : Nat) : Int) + ((W.p_u13n : Int) - (W.n_u13n : Int)) * ((if Nat.ble 3 x.uO then rm1 else 0 : Nat) : Int)

private lemma evalW2_spec_int (W : W2) (x : V2Rec) :
    ((evalW2 W x).1 : Int) - ((evalW2 W x).2 : Int) =
    evalW2Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum := by
  unfold evalW2 evalW2Lin
  cases hrem : W.rem with
  | nil => simp only [mulIf0_eq, List.map_nil, List.sum_nil, add_zero]; push_cast; ring
  | cons hd tl =>
    have hds := dotSplitAux_spec x (hd :: tl)
    simp only [mulIf0_eq] at *
    rw [hds]; push_cast; ring

private def addRowW2 (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W2) : W2 :=
  match r with
  | .eC2 => if isNeg then { W with n_c1 := W.n_c1 + (w) } else { W with p_c1 := W.p_c1 + (w) }
  | .eNy => if isNeg then { W with n_hi1 := W.n_hi1 + (w) } else { W with p_hi1 := W.p_hi1 + (w) }
  | .eYa0 | .eYaU => if isNeg then { W with n_uc0 := W.n_uc0 + (w) } else { W with p_uc0 := W.p_uc0 + (w) }
  | .eQs => if isNeg then { W with n_qd := W.n_qd + (w) } else { W with p_qd := W.p_qd + (w) }
  | .eTdY => if isNeg then { W with n_td := W.n_td + (w) } else { W with p_td := W.p_td + (w) }
  | .eUoY => if isNeg then { W with n_uO := W.n_uO + (w) } else { W with p_uO := W.p_uO + (w) }
  | .eAc => if isNeg then { W with n_ac := W.n_ac + (w) } else { W with p_ac := W.p_ac + (w) }
  | .eRed => if isNeg then { W with n_r := W.n_r + (w) } else { W with p_r := W.p_r + (w) }
  | .eY0 => if isNeg then { W with n_y0 := W.n_y0 + (w) } else { W with p_y0 := W.p_y0 + (w) }
  | .eY1 => if isNeg then { W with n_y1 := W.n_y1 + (w) } else { W with p_y1 := W.p_y1 + (w) }
  | .eY6 => if isNeg then { W with n_y6 := W.n_y6 + (w) } else { W with p_y6 := W.p_y6 + (w) }
  | .uC2q => if isNeg then { W with n_c2q := W.n_c2q + (w) } else { W with p_c2q := W.p_c2q + (w) }
  | .uPy2 | .uPy7 => if isNeg then { W with p_y1fc := W.p_y1fc + (w) } else { W with n_y1fc := W.n_y1fc + (w) }
  | .uPy4 | .uPy8 => if isNeg then { W with p_y0fc := W.p_y0fc + (w) } else { W with n_y0fc := W.n_y0fc + (w) }
  | .uP66 => if isNeg then { W with p_p66 := W.p_p66 + (w) } else { W with n_p66 := W.n_p66 + (w) }
  | .uRu4 => if isNeg then { W with p_ru := W.p_ru + (w) } else { W with n_ru := W.n_ru + (w) }
  | .uY35 => if isNeg then { W with n_r := W.n_r + (3 * w), p_uO := W.p_uO + (5 * w) } else { W with p_r := W.p_r + (3 * w), n_uO := W.n_uO + (5 * w) }
  | .uTc => if isNeg then { W with p_tc := W.p_tc + (w) } else { W with n_tc := W.n_tc + (w) }
  | .uLo1 => if isNeg then { W with p_lorm1 := W.p_lorm1 + (w) } else { W with n_lorm1 := W.n_lorm1 + (w) }
  | .uLo2 => if isNeg then { W with p_hirm1 := W.p_hirm1 + (w) } else { W with n_hirm1 := W.n_hirm1 + (w) }
  | .uHiy => if isNeg then { W with n_hirm1 := W.n_hirm1 + (w) } else { W with p_hirm1 := W.p_hirm1 + (w) }
  | .uMpd => if isNeg then { W with n_r := W.n_r + (w), n_uO := W.n_uO + (w), p_td := W.p_td + (w) } else { W with p_r := W.p_r + (w), p_uO := W.p_uO + (w), n_td := W.n_td + (w) }
  | .uMru => if isNeg then { W with n_r := W.n_r + (w), n_uO := W.n_uO + (w) } else { W with p_r := W.p_r + (w), p_uO := W.p_uO + (w) }
  | .uU04 => if isNeg then { W with n_u04p := W.n_u04p + (w), p_u04n := W.p_u04n + (w) } else { W with p_u04p := W.p_u04p + (w), n_u04n := W.n_u04n + (w) }
  | .uU13 => if isNeg then { W with n_u13p := W.n_u13p + (w), p_u13n := W.p_u13n + (w) } else { W with p_u13p := W.p_u13p + (w), n_u13n := W.n_u13n + (w) }
  | _ => match eval2R r ctx with
    | none => W
    | some f => { W with rem := (isNeg, w, f) :: W.rem }

private def buildW2Aux (ctx : Ctx) : List (CertEntry RowTag) → W2 → W2
  | [], W => W
  | (r, isNeg, w) :: tl, W => buildW2Aux ctx tl (addRowW2 r isNeg w ctx W)

private def buildW2 (ctx : Ctx) (cert : List (CertEntry RowTag)) : W2 :=
  buildW2Aux ctx cert {}

set_option maxHeartbeats 400000 in
private lemma evalW2_addRow (r : RowTag) (isNeg : Bool) (w : Nat) (ctx : Ctx) (W : W2) (x : V2Rec) :
    let W' := addRowW2 r isNeg w ctx W
    evalW2Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW2Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    signedWt isNeg w * evalOrZero (eval2 ctx) r x := by
  dsimp only
  unfold addRowW2
  split
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isY52c1 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isY52c1 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isY52c0 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isY52c0 = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> ring
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> by_cases h : x.isHi = true <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, h, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · by_cases h0 : (x.uO == 0) = true <;> by_cases h4 : (x.uO == 4) = true
    · simp only [beq_iff_eq] at h0 h4; omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h4, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h4, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h4, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · by_cases h1 : Nat.ble x.uO 1 = true <;> by_cases h3 : Nat.ble 3 x.uO = true
    · have := Nat.ble_eq.mp h1; have := Nat.ble_eq.mp h3; omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
    · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, evalW2Lin, eval2, evalOrZero, signedWt, pnVal] <;> simp only [lpm, lnm, lpa, lna, lp1, ln1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, neg_zero, mma, mnm] <;> omega
  · rw [eval2R_eq]
    cases he : eval2 ctx r with
    | none => simp only [evalOrZero, he, mul_zero, add_zero]
    | some f =>
      simp only [evalOrZero, he, evalW2Lin, List.map_cons, List.sum_cons]
      ring

private lemma buildW2Aux_spec (ctx : Ctx) (cert : List (CertEntry RowTag)) (W : W2) (x : V2Rec) :
    let W' := buildW2Aux ctx cert W
    evalW2Lin W' x + (W'.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum =
    (evalW2Lin W x + (W.rem.map fun e => signedWt e.1 e.2.1 * pnVal (e.2.2 x)).sum) +
    (cert.map fun rw => signedWt rw.2.1 rw.2.2 * evalOrZero (eval2 ctx) rw.1 x).sum := by
  induction cert generalizing W with
  | nil => simp [buildW2Aux]
  | cons hd tl ih =>
    rcases hd with ⟨r, isNeg, w⟩
    simp only [buildW2Aux, List.map_cons, List.sum_cons]
    rw [ih, evalW2_addRow]; ring

private def flatNonnegW2 (W : W2) (x : V2Rec) : Bool :=
  let (p, n) := evalW2 W x
  Nat.ble n p

private lemma flatNonnegW2_to_dot (ctx : Ctx) (cert : List (CertEntry RowTag)) (x : V2Rec)
    (h : flatNonnegW2 (buildW2 ctx cert) x = true) :
    dotSplitNonneg (dispatchGroup (eval2 ctx) cert) x = true := by
  unfold flatNonnegW2 at h
  have hle : (evalW2 (buildW2 ctx cert) x).2 ≤ (evalW2 (buildW2 ctx cert) x).1 := Nat.le_of_ble_eq_true h
  have h1 := evalW2_spec_int (buildW2 ctx cert) x
  have h2 := buildW2Aux_spec ctx cert {} x
  have h0 : evalW2Lin {} x = 0 := by simp [evalW2Lin]
  simp only [buildW2, h0, List.map_nil, List.sum_nil, add_zero, zero_add] at hle h1 h2
  have h3 := dotSplitAux_spec x (dispatchGroup (eval2 ctx) cert) 0 0
  rw [dispatchGroup_sum] at h3
  unfold dotSplitNonneg
  apply Nat.ble_eq.mpr
  omega

/-- Fast check of `tagAllowed` + UB nonnegativity + RHS < 0 using r-first dispatch. -/
private def checkMetaRhsAux (ctx : Ctx) : List (CertEntry RowTag) → Nat → Nat → Bool
  | [], p, n => Nat.blt p n
  | (r, isNeg, w) :: tl, p, n =>
    if tagAllowedR r ctx && (!r.isUb || !isNeg) then
      let pn := evalRhsR r ctx
      if isNeg then checkMetaRhsAux ctx tl (p + w * pn.2) (n + w * pn.1)
      else checkMetaRhsAux ctx tl (p + w * pn.1) (n + w * pn.2)
    else false

private lemma checkMetaRhsAux_sound (ctx : Ctx) (cert : List (CertEntry RowTag)) (p n : Nat)
    (h : checkMetaRhsAux ctx cert p n = true) :
    cert.all (fun rw => tagAllowed ctx rw.1 && (!rw.1.isUb || !rw.2.1)) = true ∧
    let res := dotRhsAux (evalRhs ctx) cert p n
    Nat.blt res.1 res.2 = true := by
  induction cert generalizing p n with
  | nil => simp [checkMetaRhsAux, dotRhsAux] at h ⊢; exact h
  | cons hd tl ih =>
    rcases hd with ⟨r, isNeg, w⟩
    simp only [checkMetaRhsAux] at h
    split at h
    · rename_i hok
      rw [tagAllowedR_eq] at hok
      rw [evalRhsR_eq] at h
      simp only [List.all_cons, hok, Bool.true_and, dotRhsAux]
      cases isNeg
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih _ _ h
      · simp only [↓reduceIte] at h ⊢
        exact ih _ _ h
    · cases h

private def allFin21 (f : Fin 21 → Bool) : Bool :=
  f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ && f ⟨3, by decide⟩ &&
  f ⟨4, by decide⟩ && f ⟨5, by decide⟩ && f ⟨6, by decide⟩ && f ⟨7, by decide⟩ &&
  f ⟨8, by decide⟩ && f ⟨9, by decide⟩ && f ⟨10, by decide⟩ && f ⟨11, by decide⟩ &&
  f ⟨12, by decide⟩ && f ⟨13, by decide⟩ && f ⟨14, by decide⟩ && f ⟨15, by decide⟩ &&
  f ⟨16, by decide⟩ && f ⟨17, by decide⟩ && f ⟨18, by decide⟩ && f ⟨19, by decide⟩ &&
  f ⟨20, by decide⟩

private lemma allFin21_to_list (f : Fin 21 → Bool) (h : allFin21 f = true) :
    (List.finRange 21).all f = true := by
  unfold allFin21 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩
  rw [List.all_eq_true]
  intro i _
  fin_cases i <;> assumption

private def dispatchGroupR {α : Type*} (evalR : RowTag → Ctx → Option (α → Nat × Nat)) (ctx : Ctx)
    (cert : List (CertEntry RowTag)) : List (Bool × Nat × (α → Nat × Nat)) :=
  cert.filterMap fun (r, isNeg, w) =>
    match evalR r ctx with
    | none => none
    | some f => some (isNeg, w, f)

private lemma dispatchGroupR_eq {α : Type*} (evalR : RowTag → Ctx → Option (α → Nat × Nat))
    (eval : Ctx → RowTag → Option (α → Nat × Nat)) (heq : ∀ c r, evalR r c = eval c r)
    (ctx : Ctx) (cert : List (CertEntry RowTag)) :
    dispatchGroupR evalR ctx cert = dispatchGroup (eval ctx) cert := by
  unfold dispatchGroupR dispatchGroup
  congr 1; funext ⟨r, isNeg, w⟩; dsimp only; rw [heq]

/-- Ultra-fast first-order flat Farkas certificate checker. -/
private def checkCertFast (ctx : Ctx)
    (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec)
    (cert : List (CertEntry RowTag)) : Bool :=
  checkMetaRhsAux ctx cert 0 0 &&
  (let w0 := buildW0 ctx cert; L0.all (flatNonnegW0 w0)) &&
  (let w1 := buildW1 ctx cert; L1.all (flatNonnegW1 w1)) &&
  (let w2 := buildW2 ctx cert; L2.all (flatNonnegW2 w2)) &&
  (let f3 := dispatchGroupR eval3R ctx cert; L3.all (dotSplitNonneg f3)) &&
  (let w4 := buildW4 ctx cert; L4.all (flatNonnegW4 w4)) &&
  (let f5 := dispatchGroup eval5 cert; L5.all (dotSplitNonneg f5)) &&
  (let fS := dispatchGroupR evalSR ctx cert; allFin21 (dotSplitNonneg fS))

private lemma checkCertFast_sound (ctx : Ctx)
    (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec)
    (cert : List (CertEntry RowTag))
    (h : checkCertFast ctx L0 L1 L2 L3 L4 L5 cert = true) :
    checkCertNat L0 L1 L2 L3 L4 L5
      (eval0 ctx) (eval1 ctx) (eval2 ctx) (eval3 ctx) (eval4 ctx) eval5 (evalS ctx)
      (evalRhs ctx) RowTag.isUb (tagAllowed ctx) cert = true := by
  unfold checkCertFast at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hmr, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hS⟩
  obtain ⟨hall, hrhs⟩ := checkMetaRhsAux_sound ctx cert 0 0 hmr
  unfold checkCertNat dotRhsNeg
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hall, hrhs⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, h5⟩, ?_⟩
  · rw [List.all_eq_true] at h0 ⊢; intro x hx; exact flatNonnegW0_to_dot ctx cert x (h0 x hx)
  · rw [List.all_eq_true] at h1 ⊢; intro x hx; exact flatNonnegW1_to_dot ctx cert x (h1 x hx)
  · rw [List.all_eq_true] at h2 ⊢; intro x hx; exact flatNonnegW2_to_dot ctx cert x (h2 x hx)
  · rwa [dispatchGroupR_eq eval3R eval3 eval3R_eq] at h3
  · rw [List.all_eq_true] at h4 ⊢; intro x hx; exact flatNonnegW4_to_dot ctx cert x (h4 x hx)
  · rw [dispatchGroupR_eq evalSR evalS evalSR_eq] at hS
    exact allFin21_to_list _ hS

end SubA2Farkas

/- === SubA2TreeFast === -/

/- Structural CertTree verifier calling checkCertFast (zero WellFounded.fix). -/

namespace SubA2Farkas

/-- Compact certificate tree for SubA2 c0=1. -/
private inductive CertTree where
  | lf (cert : List (CertEntry RowTag))
  | ef
  | c0 (ch : List CertTree)
  | wS (ch : List CertTree)
  | yS (ch : List CertTree)
  | n1R (ch : List CertTree)
  | n1D (ch : List CertTree)
  | n2M (ch : List CertTree)
  | n2SD (same : Option CertTree) (diff : CertTree)
  | n2SB (ch : List CertTree)
  | n2C (ch : List CertTree)
  | n2CR (ch : List CertTree)
  | n2CD (ch : List CertTree)
  | n2O (ch : List CertTree)
  | n2OR (ch : List CertTree)
  | n3C (ch : List CertTree)
  | n3E (le1 : CertTree) (eq2 : List CertTree)

private def checkZip {α : Type*} (f : α → CertTree → Bool) : List α → List CertTree → Bool
  | [], [] => true
  | x :: xs, t :: ts => f x t && checkZip f xs ts
  | _, _ => false

private lemma checkZip_mem {α : Type*} (f : α → CertTree → Bool) (xs : List α) (ts : List CertTree)
    (h : checkZip f xs ts = true) (x : α) (hx : x ∈ xs) :
    ∃ t, t ∈ ts ∧ f x t = true := by
  induction xs generalizing ts with
  | nil => cases hx
  | cons a tl ih =>
    cases ts with
    | nil => simp [checkZip] at h
    | cons t ttl =>
      simp only [checkZip, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨t, List.mem_cons_self .., h.1⟩
      · obtain ⟨t', ht', hf⟩ := ih ttl h.2 htl
        exact ⟨t', List.mem_cons_of_mem _ ht', hf⟩

mutual
/-- Structural pure-Nat verifier for a `CertTree` using `checkCertFast` (zero WellFounded.fix!). -/
private def checkTree (ctx : Ctx) (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec) : CertTree → Bool
  | .lf cert => checkCertFast ctx L0 L1 L2 L3 L4 L5 cert
  | .ef => L3.isEmpty
  | .c0 ch =>
    !ctx.c0Fixed &&
    checkTreeC0 ctx L1 L3 L4 c0PairsList ch
  | .wS ch =>
    ctx.c0Fixed && !ctx.wFixed &&
    checkTreeListM L0 L1 L2 L3 L4 L5
      ((wSplits ctx.wA0 ctx.nhw).map fun (a, b, c) => { ctx with wFixed := true, nw52c0 := a, nw52c1 := b, nw51 := c }) ch
  | .yS ch =>
    ctx.wFixed && !ctx.yFixed &&
    checkTreeListM L0 L1 L2 L3 L4 L5
      ((ySplits ctx.yA0 ctx.ny).map fun (a, b, c) => { ctx with yFixed := true, n52c0 := a, n52c1 := b, n6 := c }) ch
  | .n1R ch =>
    ctx.yFixed && ctx.nhw == 1 && ctx.br == .none &&
    checkTreeListM L0 L1 L2 L3 L4 L5
      ((n1RSplits ctx.rW012Cap).map fun (r1v, r2v) => { ctx with br := .n1R r1v r2v }) ch
  | .n1D ch =>
    match ctx.br with
    | .n1R r1v r2v =>
      checkTreeListM L0 L1 L2 L3 L4 L5
        ((n1DSplits ctx.nw6 r1v r2v).map fun dYv => { ctx with br := .n1D r1v r2v dYv }) ch
    | _ => false
  | .n2M ch =>
    ctx.yFixed && ctx.nhw == 2 && ctx.br == .none &&
    checkTreeListM L0 L1 L2 L3 L4 L5
      ((n2ModeSplits ctx.nw52c0 ctx.nw52c1).map fun mode => { ctx with br := .n2Mode mode }) ch
  | .n2SD same diff =>
    match ctx.br with
    | .n2Mode mode =>
      let okSame :=
        if ctx.nm2 == 0 then
          match same with
          | some ts => checkTree { ctx with br := .n2SamePre mode } L0 L1 L2 L3 L4 L5 ts
          | none => false
        else true
      okSame && checkTree { ctx with br := .n2DiffPre mode } L0 L1 L2 L3 L4 L5 diff
    | _ => false
  | .n2SB ch =>
    match ctx.br with
    | .n2SamePre mode =>
      ctx.nm2 == 0 &&
      checkTreeListM L0 L1 L2 L3 L4 L5
        (n2SameBCSplits.map fun (bv, cv) => { ctx with br := .n2SameBC mode bv cv }) ch
    | _ => false
  | .n2C ch =>
    match ctx.br with
    | .n2DiffPre mode =>
      Nat.ble 1 ctx.nm2 &&
      checkTreeListM L0 L1 L2 L3 L4 L5
        (co2Splits.map fun co2 => { ctx with br := .n2CO2 mode co2 }) ch
    | _ => false
  | .n2CR ch =>
    match ctx.br with
    | .n2CO2 mode co2 =>
      ctx.nw52c0 == 1 && (ctx.nw52c1 == 1 || ctx.nw51 == 1) &&
      checkTreeListM L0 L1 L2 L3 L4 L5
        ((n2ConnRSplits mode ctx.wA0 ctx.nw51).map fun (r1_0, r1_1, r2_0, r2_1) =>
          { ctx with br := .n2ConnR mode co2 r1_0 r1_1 r2_0 r2_1 }) ch
    | _ => false
  | .n2CD ch =>
    match ctx.br with
    | .n2ConnR mode co2 r1_0 r1_1 r2_0 r2_1 =>
      checkTreeListM L0 L1 L2 L3 L4 L5
        ((n2ConnDSplits ctx.yA0 ctx.nw52c1 ctx.nw51 r1_0 r1_1 r2_0 r2_1).map fun (d0v, d1v) =>
          { ctx with br := .n2ConnD mode co2 r1_0 r1_1 r2_0 r2_1 d0v d1v }) ch
    | _ => false
  | .n2O ch =>
    match ctx.br with
    | .n2DiffPre mode =>
      ctx.nm2 == 0 &&
      checkTreeListM L0 L1 L2 L3 L4 L5
        ([0, 1, 2, 3, 4, 5, 6].map fun mo1 => { ctx with br := .n2MO1 mode mo1 }) ch
    | _ => false
  | .n2OR ch =>
    match ctx.br with
    | .n2MO1 mode mo1 =>
      checkTreeListM L0 L1 L2 L3 L4 L5
        ((n2MO1RSplits mode ctx.rW012Cap).map fun (r1_0, r1_1, r2_0, r2_1) =>
          { ctx with br := .n2MO1R mode mo1 r1_0 r1_1 r2_0 r2_1 }) ch
    | _ => false
  | .n3C ch =>
    ctx.yFixed && ctx.nhw == 3 && ctx.br == .none && Nat.ble 1 ctx.nm2 &&
    checkTreeListM L0 L1 L2 L3 L4 L5
      (co2Splits.map fun co2 => { ctx with br := .n3CO2 co2 }) ch
  | .n3E le1 eq2 =>
    match ctx.br with
    | .n3CO2 co2 =>
      ctx.nw52c0 == 2 && ctx.nw52c1 == 1 &&
      checkTree { ctx with br := .n3E1 co2 } L0 L1 L2 L3 L4 L5 le1 &&
      checkTreeListM L0 L1 L2 L3 L4 L5
        (n3HallSplits.map fun (d0sum, r2v, dYv) => { ctx with br := .n3Hall co2 d0sum r2v dYv }) eq2
    | _ => false

private def checkTreeListM
    (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec) :
    List Ctx → List CertTree → Bool
  | [], [] => true
  | c :: cs, t :: ts =>
    checkTree c L0 L1 L2 L3 L4 L5 t && checkTreeListM L0 L1 L2 L3 L4 L5 cs ts
  | _, _ => false

private def checkTreeC0 (ctx : Ctx) (L1 : List V1Rec) (L3 : List V3Rec) (L4 : List V4Rec) :
    List (Nat × Nat) → List CertTree → Bool
  | [], [] => true
  | (wA0, yA0) :: as, t :: ts =>
    let ctx' := { ctx with c0Fixed := true, wA0 := wA0, yA0 := yA0 }
    let Nc0 := 2 + wA0 + yA0
    let L0' := genV0 ctx.qM Nc0
    let L2' := genV2 ctx.qM Nc0
    let L5' := vC0All.filter (fun x => x.wA == wA0 && x.yA == yA0)
    checkTree ctx' L0' L1 L2' L3 L4 L5' t && checkTreeC0 ctx L1 L3 L4 as ts
  | _, _ => false
end

private lemma checkTreeList_mem {α : Type} (mk : α → Ctx)
    (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec)
    (xs : List α) (ts : List CertTree)
    (h : checkTreeListM L0 L1 L2 L3 L4 L5 (xs.map mk) ts = true) (x : α) (hx : x ∈ xs) :
    ∃ t ∈ ts, checkTree (mk x) L0 L1 L2 L3 L4 L5 t = true := by
  induction xs generalizing ts with
  | nil => cases hx
  | cons a tl ih =>
    cases ts with
    | nil => simp [checkTreeListM] at h
    | cons t ttl =>
      simp only [List.map_cons, checkTreeListM, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨t, List.mem_cons_self .., h.1⟩
      · obtain ⟨t', ht', hf⟩ := ih ttl h.2 htl
        exact ⟨t', List.mem_cons_of_mem _ ht', hf⟩

private lemma checkTreeC0_mem (ctx : Ctx) (L1 : List V1Rec) (L3 : List V3Rec) (L4 : List V4Rec)
    (xs : List (Nat × Nat)) (ts : List CertTree)
    (h : checkTreeC0 ctx L1 L3 L4 xs ts = true) (p : Nat × Nat) (hp : p ∈ xs) :
    ∃ t ∈ ts,
      let ctx' := { ctx with c0Fixed := true, wA0 := p.1, yA0 := p.2 }
      let Nc0 := 2 + p.1 + p.2
      checkTree ctx' (genV0 ctx.qM Nc0) L1 (genV2 ctx.qM Nc0) L3 L4
        (vC0All.filter (fun x => x.wA == p.1 && x.yA == p.2)) t = true := by
  induction xs generalizing ts with
  | nil => cases hp
  | cons a tl ih =>
    cases ts with
    | nil => simp [checkTreeC0] at h
    | cons t ttl =>
      rcases a with ⟨wA0, yA0⟩
      simp only [checkTreeC0, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨t, List.mem_cons_self .., h.1⟩
      · obtain ⟨t', ht', hf⟩ := ih ttl h.2 htl
        exact ⟨t', List.mem_cons_of_mem _ ht', hf⟩

private def checkBucket (qM Lm ny nhw : Nat) (t : CertTree) : Bool :=
  let ctx := initCtx qM Lm ny nhw
  let L0 := genV0 qM 11
  let L1 := genV1 qM
  let L2 := genV2 qM 11
  let L3 := vFAll.filter (fun f => Nat.ble f.py1 nhw && Nat.ble (f.yP - f.py1 - f.py3) ny)
  checkTree ctx L0 L1 L2 L3 vOAll vC0All t

private def checkC0Child (qM Lm ny nhw wA0 yA0 : Nat) (t : CertTree) : Bool :=
  let ctx' := { initCtx qM Lm ny nhw with c0Fixed := true, wA0 := wA0, yA0 := yA0 }
  let Nc0 := 2 + wA0 + yA0
  let L0' := genV0 qM Nc0
  let L1 := genV1 qM
  let L2' := genV2 qM Nc0
  let L3 := vFAll.filter (fun f => Nat.ble f.py1 nhw && Nat.ble (f.yP - f.py1 - f.py3) ny)
  let L5' := vC0All.filter (fun x => x.wA == wA0 && x.yA == yA0)
  checkTree ctx' L0' L1 L2' L3 vOAll L5' t

private lemma checkBucket_c0_14 (qM Lm ny nhw : Nat)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 : CertTree)
    (h0 : checkC0Child qM Lm ny nhw 0 0 t0 = true)
    (h1 : checkC0Child qM Lm ny nhw 0 2 t1 = true)
    (h2 : checkC0Child qM Lm ny nhw 0 4 t2 = true)
    (h3 : checkC0Child qM Lm ny nhw 0 6 t3 = true)
    (h4 : checkC0Child qM Lm ny nhw 1 1 t4 = true)
    (h5 : checkC0Child qM Lm ny nhw 1 3 t5 = true)
    (h6 : checkC0Child qM Lm ny nhw 1 5 t6 = true)
    (h7 : checkC0Child qM Lm ny nhw 2 0 t7 = true)
    (h8 : checkC0Child qM Lm ny nhw 2 2 t8 = true)
    (h9 : checkC0Child qM Lm ny nhw 2 4 t9 = true)
    (h10 : checkC0Child qM Lm ny nhw 2 6 t10 = true)
    (h11 : checkC0Child qM Lm ny nhw 3 1 t11 = true)
    (h12 : checkC0Child qM Lm ny nhw 3 3 t12 = true)
    (h13 : checkC0Child qM Lm ny nhw 3 5 t13 = true) :
    checkBucket qM Lm ny nhw (.c0 [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]) = true := by
  unfold checkC0Child at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  unfold checkBucket checkTree c0PairsList
  simp only [initCtx, Bool.not_false, Bool.true_and, checkTreeC0, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private def checkWSChild (qM Lm ny nhw wA0 yA0 nw52c0 nw52c1 nw51 : Nat) (t : CertTree) : Bool :=
  let ctx' := { initCtx qM Lm ny nhw with
    c0Fixed := true, wA0 := wA0, yA0 := yA0,
    wFixed := true, nw52c0 := nw52c0, nw52c1 := nw52c1, nw51 := nw51 }
  let Nc0 := 2 + wA0 + yA0
  let L0' := genV0 qM Nc0
  let L1 := genV1 qM
  let L2' := genV2 qM Nc0
  let L3 := vFAll.filter (fun f => Nat.ble f.py1 nhw && Nat.ble (f.yP - f.py1 - f.py3) ny)
  let L5' := vC0All.filter (fun x => x.wA == wA0 && x.yA == yA0)
  checkTree ctx' L0' L1 L2' L3 vOAll L5' t

private lemma checkTreeListM_nil (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec) :
    checkTreeListM L0 L1 L2 L3 L4 L5 [] [] = true := rfl

private lemma checkTreeListM_cons (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
    (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec)
    (c : Ctx) (cs : List Ctx) (t : CertTree) (ts : List CertTree)
    (ht : checkTree c L0 L1 L2 L3 L4 L5 t = true)
    (hts : checkTreeListM L0 L1 L2 L3 L4 L5 cs ts = true) :
    checkTreeListM L0 L1 L2 L3 L4 L5 (c :: cs) (t :: ts) = true := by
  simp [checkTreeListM, ht, hts]

private lemma checkC0Child_wS (qM Lm ny nhw wA0 yA0 : Nat)
    (ws : List (Nat × Nat × Nat)) (ts : List CertTree)
    (hws : wSplits wA0 nhw = ws)
    (h : checkTreeListM (genV0 qM (2 + wA0 + yA0)) (genV1 qM) (genV2 qM (2 + wA0 + yA0))
      (vFAll.filter (fun f => Nat.ble f.py1 nhw && Nat.ble (f.yP - f.py1 - f.py3) ny))
      vOAll (vC0All.filter (fun x => x.wA == wA0 && x.yA == yA0))
      (ws.map fun (a, b, c) => { initCtx qM Lm ny nhw with
        c0Fixed := true, wA0 := wA0, yA0 := yA0,
        wFixed := true, nw52c0 := a, nw52c1 := b, nw51 := c }) ts = true) :
    checkC0Child qM Lm ny nhw wA0 yA0 (.wS ts) = true := by
  unfold checkC0Child checkTree
  simpa [initCtx, hws] using h

end SubA2Farkas

/- === SubA2Setup === -/

/- Reusable QuadCore + SubA2 graph-to-Nat bridge lemmas for BASE.H3.R1.H3 (c0=1 and c0=0). -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1

private lemma suba2_block_deg_sum {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (b : B) (hb : b ∈ M) :
    12 + b.card ≤ ∑ v ∈ b, (pd M v + td M v) := by
  have hconf := QuadCore.conflict hM b hb
  have hsub : (M.erase b).filter (fun a => (b ∩ a).Nonempty) ⊆
      b.biUnion fun v => (M.erase b).filter fun a => v ∈ a := by
    intro a ha
    obtain ⟨haE, ⟨v, hv⟩⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨haE, (mem_inter.mp hv).2⟩⟩
  have hle := (hconf.trans (card_le_card hsub)).trans (card_biUnion_le)
  have hterm : ∀ v ∈ b, ((M.erase b).filter fun a => v ∈ a).card + 1 = pd M v + td M v := fun v hv => by
    have heq : (M.erase b).filter (fun a => v ∈ a) = (M.filter fun a => v ∈ a).erase b := by
      ext a; simp only [mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb, hv⟩)]
    have hpos : 1 ≤ (M.filter fun a => v ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hv⟩⟩
    have hinc : (M.filter fun a => v ∈ a).card = pd M v + td M v := by
      have hpart : M.filter (fun a => v ∈ a) =
          (Pairs M).filter (fun a => v ∈ a) ∪ (Triples M).filter (fun a => v ∈ a) := by
        ext a; simp only [mem_filter, mem_union, Pairs, Triples]
        constructor
        · rintro ⟨haM, hva⟩
          have hge2 := QuadFrame.minSize hL a (QuadCore.subset hM haM)
          by_cases h2 : a.card = 2
          · exact Or.inl ⟨⟨haM, h2⟩, hva⟩
          · exact Or.inr ⟨⟨haM, by omega⟩, hva⟩
        · rintro (⟨⟨haM, _⟩, hva⟩ | ⟨⟨haM, _⟩, hva⟩) <;> exact ⟨haM, hva⟩
      have hdisj : Disjoint ((Pairs M).filter fun a => v ∈ a) ((Triples M).filter fun a => v ∈ a) := by
        rw [disjoint_left]; intro a h1 h2
        have c1 := (mem_filter.mp (mem_filter.mp h1).1).2
        have c2 := (mem_filter.mp (mem_filter.mp h2).1).2
        omega
      rw [hpart, card_union_of_disjoint hdisj]
    omega
  have hsum : (∑ v ∈ b, ((M.erase b).filter fun a => v ∈ a).card) + b.card =
      ∑ v ∈ b, (pd M v + td M v) := by
    have hbc : b.card = ∑ _v ∈ b, 1 := by simp
    rw [hbc, ← sum_add_distrib]
    exact sum_congr rfl fun v hv => hterm v hv
  omega

private lemma suba2_pair_deg_ge_14 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {u v : V} (huv : u ≠ v) (he : ({u, v} : B) ∈ Pairs M) :
    14 ≤ (pd M u + td M u) + (pd M v + td M v) := by
  have h := suba2_block_deg_sum hL hM {u, v} (mem_filter.mp he).1
  rw [card_pair huv, sum_pair huv] at h; exact h

private lemma suba2_pair_pd_ge_6 {L M : S} (hM : QuadCore L M)
    {u v : V} (huv : u ≠ v) (he : ({u, v} : B) ∈ Pairs M) :
    6 ≤ pd M u + pd M v := by
  have h := (QuadCore.endpoints hM u v huv (mem_filter.mp he).1).2
  have hu : pd M u = pairDegree M u := by simp only [pd, PairDegree, Pairs, filter_filter]
  have hv : pd M v = pairDegree M v := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma suba2_no_add_contra {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D) {x y : V} {f : I}
    (he : ({x, y} : B) ∈ remaining M A) (hfx : f ∉ used c A x) (hfy : f ∉ used c A y) : False :=
  (mem_union.mp ((no_add hA hmin he).symm ▸ mem_univ f)).elim hfx hfy

private lemma swap_add_of_rdeg5 {M : S} {c : Paint M 7}
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {f col : I} (hrx : rdeg M A x = 6) (hrz : rdeg M A z = 5)
    (hxy : ({x, y} : B) ∈ remaining M A) (hp : (({y, z} : B), f) ∈ A)
    (hfx : f ∉ used c A x) (hcz : col ∉ used c A z) : col ∈ used c A y := by
  by_contra hcy
  have hcolf : col ≠ f := fun h => hcy (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
  obtain ⟨hD, hphi, _, _, _, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx hrz hxy hp hfx
  let D : Assign := insert (({x, y} : B), f) (A.erase (({y, z} : B), f))
  have hDmin : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
  have hremD := mem_remaining_swap hA hp (by rw [Finset.pair_comm]; exact hxy)
  have hyzD : ({y, z} : B) ∈ remaining M D := by
    have : D = insert (({y, x} : B), f) (A.erase (({y, z} : B), f)) := by simp [D, Finset.pair_comm]
    rw [this, hremD]; exact mem_insert_self _ _
  have hczD : col ∉ used c D z := by
    intro h; rcases mem_union.mp h with ht | hp'
    · exact hcz (mem_union_left _ ht)
    · obtain ⟨q, hqD, hzq, hqc⟩ := mem_pc.mp hp'
      rcases mem_insert.mp hqD with rfl | hqA'
      · exact hcolf hqc.symm
      · exact hcz (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqA').2, hzq, hqc⟩))
  have hcyD : col ∉ used c D y := by
    intro h; rcases mem_union.mp h with ht | hp'
    · exact hcy (mem_union_left _ ht)
    · obtain ⟨q, hqD, hyq, hqc⟩ := mem_pc.mp hp'
      rcases mem_insert.mp hqD with rfl | hqA'
      · exact hcolf hqc.symm
      · exact hcy (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqA').2, hyq, hqc⟩))
  exact suba2_no_add_contra hD hDmin hyzD hcyD hczD

private lemma suba2_edge_cov {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D) {u v : V}
    (he : ({u, v} : B) ∈ remaining M A) (j : I) :
    j ∈ used c A u ∨ j ∈ used c A v := by
  by_contra h
  push_neg at h
  exact suba2_no_add_contra hA hmin he h.1 h.2

private lemma suba2_no_r5_td0_wy {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hnoA0 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 0 → False)
    {x w y : V} {f : I} (hxw : x ≠ w) (hwy : w ≠ y) (hxy : x ≠ y)
    (hrx : rdeg M A x = 6) (hrw : rdeg M A w = 5) (hacw : ac A w = 4) (htdw : td M w = 0)
    (hxyE : ({x, y} : B) ∈ remaining M A) (hwyA : (({w, y} : B), f) ∈ A) (hfx : f ∉ used c A x) :
    False := by
  have hpyw : (({y, w} : B), f) ∈ A := by
    have : (({y, w} : B), f) = (({w, y} : B), f) := Prod.ext (Finset.pair_comm y w) rfl
    rw [this]; exact hwyA
  let D : Assign := insert (({x, y} : B), f) (A.erase (({y, w} : B), f))
  obtain ⟨hD, hphi, _, hrwD, hDaz, _, _, _⟩ := swap_tie_of_rdeg6_5 hA hrx hrw hxyE hpyw hfx
  change Valid c D at hD; change phi M D = phi M A at hphi
  change rdeg M D w = 6 at hrwD; change ac D w + 1 = ac A w at hDaz
  have hminD : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi.symm ▸ hmin F hF
  exact hnoA0 D hD hminD w hrwD (by omega) htdw

/-- Every vertex v ≠ x has pdp(v) = number of pairs of M incident to v that do NOT contain x. -/
private def pdpM (M : S) (x v : V) : ℕ :=
  ((Pairs M).filter fun e => x ∉ e ∧ v ∈ e).card

/-- Every vertex v ≠ x has tdp(v) = number of triples of M incident to v that do NOT contain x. -/
private def tdpM (M : S) (x v : V) : ℕ :=
  ((Triples M).filter fun T => x ∉ T ∧ v ∈ T).card

private lemma suba2_sum_pdp_weighted {M : S} {x : V} (f : V → ℤ) :
    ∑ v ∈ (univ : Finset V).erase x, (pdpM M x v : ℤ) * f v =
    ∑ e ∈ (Pairs M).filter (fun e => x ∉ e), ∑ v ∈ e, f v := by
  have h1 : ∀ v ∈ (univ : Finset V).erase x,
      (pdpM M x v : ℤ) * f v =
      ∑ e ∈ (Pairs M).filter (fun e => x ∉ e), if v ∈ e then f v else 0 := fun v _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hfeq : ((Pairs M).filter fun e => x ∉ e ∧ v ∈ e) = ((Pairs M).filter fun e => x ∉ e).filter fun e => v ∈ e := by
      ext e; simp only [mem_filter]; tauto
    unfold pdpM; rw [hfeq]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hxe : x ∉ e := (mem_filter.mp he).2
  have hsub : e ⊆ (univ : Finset V).erase x := fun v hv =>
    mem_erase.mpr ⟨fun h => hxe (h ▸ hv), mem_univ v⟩
  rw [← sum_filter]
  congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

private lemma suba2_pc_sum_nonneg {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) (x : V) :
    0 ≤ ∑ v ∈ (univ : Finset V).erase x,
      (pdpM M x v : ℤ) * ((pd M v + td M v : ℤ) - 7) := by
  rw [suba2_sum_pdp_weighted]
  refine sum_nonneg fun e he => ?_
  have heP : e ∈ Pairs M := (mem_filter.mp he).1
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (pair2 heP)
  rw [sum_pair huv]
  have h14 := suba2_pair_deg_ge_14 hL hM huv heP
  omega

private lemma suba2_ec_sum_nonneg {L M : S} (hM : QuadCore L M) (x : V) :
    0 ≤ ∑ v ∈ (univ : Finset V).erase x,
      (pdpM M x v : ℤ) * ((pd M v : ℤ) - 3) := by
  rw [suba2_sum_pdp_weighted]
  refine sum_nonneg fun e he => ?_
  have heP : e ∈ Pairs M := (mem_filter.mp he).1
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (pair2 heP)
  rw [sum_pair huv]
  have h6 := suba2_pair_pd_ge_6 hM huv heP
  omega

private lemma suba2_tc_sum_ge {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) (x : V) :
    ∑ T ∈ (Triples M).filter (fun T => x ∉ T), (12 + T.card) ≤
    ∑ v ∈ (univ : Finset V).erase x, tdpM M x v * (pd M v + td M v) := by
  have hrew : ∑ v ∈ (univ : Finset V).erase x, tdpM M x v * (pd M v + td M v) =
      ∑ T ∈ (Triples M).filter (fun T => x ∉ T), ∑ v ∈ T, (pd M v + td M v) := by
    have h1 : ∀ v ∈ (univ : Finset V).erase x,
        tdpM M x v * (pd M v + td M v) =
        ∑ T ∈ (Triples M).filter (fun T => x ∉ T), if v ∈ T then pd M v + td M v else 0 := fun v _ => by
      rw [← sum_filter, sum_const, smul_eq_mul]
      have hfeq : ((Triples M).filter fun T => x ∉ T ∧ v ∈ T) = ((Triples M).filter fun T => x ∉ T).filter fun T => v ∈ T := by
        ext T; simp only [mem_filter]; tauto
      unfold tdpM; rw [hfeq]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun T hT => ?_
    have hxT : x ∉ T := (mem_filter.mp hT).2
    have hsub : T ⊆ (univ : Finset V).erase x := fun v hv =>
      mem_erase.mpr ⟨fun h => hxT (h ▸ hv), mem_univ v⟩
    rw [← sum_filter]
    congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [hrew]
  exact sum_le_sum fun T hT => suba2_block_deg_sum hL hM T (mem_filter.mp (mem_filter.mp hT).1).1

private lemma suba2_qcap_sum_ge {L M : S} (hM : QuadCore L M) (x : V)
    (hxnoq : ∀ T ∈ Triples M, x ∈ T → T.card = 3) :
    4 * ((Triples M).filter fun T => T.card = 4).card ≤
    ∑ v ∈ (univ : Finset V).erase x, min (td M v) (11 - pd M v - 2 * td M v) := by
  have h1 : ∀ v ∈ (univ : Finset V).erase x,
      ((Triples M).filter fun T => T.card = 4 ∧ v ∈ T).card ≤
      min (td M v) (11 - pd M v - 2 * td M v) := fun v _ => by
    have hle_td : ((Triples M).filter fun T => T.card = 4 ∧ v ∈ T).card ≤ td M v := by
      unfold td; exact card_le_card fun T hT => by
        obtain ⟨hTM, _, hvT⟩ := mem_filter.mp hT; exact mem_filter.mpr ⟨hTM, hvT⟩
    have hle_q : ((Triples M).filter fun T => T.card = 4 ∧ v ∈ T).card ≤ 11 - pd M v - 2 * td M v := by
      have hq := d_bound_quad hM v
      have hsub : (Triples M).filter (fun T => T.card = 4 ∧ v ∈ T) ⊆ M.filter fun b => b.card = 4 ∧ v ∈ b :=
        fun T hT => by obtain ⟨hTM, h4, hv⟩ := mem_filter.mp hT; exact mem_filter.mpr ⟨(mem_filter.mp hTM).1, h4, hv⟩
      have hc := card_le_card hsub; omega
    exact le_min hle_td hle_q
  calc 4 * ((Triples M).filter fun T => T.card = 4).card
      = ∑ T ∈ (Triples M).filter (fun T => T.card = 4), T.card := by
          symm; exact (sum_const_nat fun T hT => (mem_filter.mp hT).2).trans (mul_comm _ _)
    _ = ∑ T ∈ (Triples M).filter (fun T => T.card = 4),
          ∑ v ∈ (univ : Finset V).erase x, if v ∈ T then 1 else 0 := by
          refine sum_congr rfl fun T hT => ?_
          obtain ⟨hTM, h4⟩ := mem_filter.mp hT
          have hxT : x ∉ T := fun hx => by have := hxnoq T hTM hx; omega
          have hsub : T ⊆ (univ : Finset V).erase x := fun v hv =>
            mem_erase.mpr ⟨fun h => hxT (h ▸ hv), mem_univ v⟩
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    _ = ∑ v ∈ (univ : Finset V).erase x,
          ((Triples M).filter fun T => T.card = 4 ∧ v ∈ T).card := by
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext T; simp only [mem_filter]; tauto
    _ ≤ ∑ v ∈ (univ : Finset V).erase x, min (td M v) (11 - pd M v - 2 * td M v) :=
          sum_le_sum h1

private lemma suba2_lm_le_13 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (Triples M).card ≤ 13 ∧
    2 * (Triples M).card + 3 * ((Triples M).filter fun T => T.card = 4).card ≤ 30 ∧
    (((Triples M).filter fun T => T.card = 4).card = 0 → (Triples M).card ≤ 12) := by
  have hsubT : Triples M ⊆ large L := fun T hT => by
    obtain ⟨hTM, hge3⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨QuadCore.subset hM hTM, hge3⟩
  have hsubQ : (Triples M).filter (fun T => T.card = 4) ⊆ L.filter (fun b => b.card = 4) := fun T hT => by
    obtain ⟨hTM, h4⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp hTM).1, h4⟩
  have hTle : (Triples M).card ≤ (large L).card := card_le_card hsubT
  have hQle : ((Triples M).filter fun T => T.card = 4).card ≤ (L.filter fun b => b.card = 4).card := card_le_card hsubQ
  obtain ⟨q0, hq0L, hq04⟩ := QuadFrame.hasQuad hL
  have hQpos : 1 ≤ (L.filter fun b => b.card = 4).card := card_pos.mpr ⟨q0, mem_filter.mpr ⟨hq0L, hq04⟩⟩
  have hbud : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert QuadFrame.budget hL
  refine ⟨by omega, by omega, fun hq0 => ?_⟩
  have hq0_notM : q0 ∉ Triples M := fun h => by
    have hpos : 0 < ((Triples M).filter fun T => T.card = 4).card := card_pos.mpr ⟨q0, mem_filter.mpr ⟨h, hq04⟩⟩
    omega
  have hq0_inL : q0 ∈ large L := mem_filter.mpr ⟨hq0L, by omega⟩
  have hss : insert q0 (Triples M) ⊆ large L := insert_subset hq0_inL hsubT
  have hcard : (Triples M).card + 1 ≤ (large L).card := by
    have := card_le_card hss; rw [card_insert_of_notMem hq0_notM] at this; exact this
  omega

private lemma suba2_bal_move {M : S} {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {T0 : ↑(Triples M)} {i j : I} (hij : i ≠ j) (hT0c : c T0 = i)
    (hdisj : ∀ U ∈ cblk c j, Disjoint T0.1 U.1) :
    csz c i ≤ csz c j + 1 := by
  let c' : Paint M 7 := Function.update c T0 j
  have hc' : Proper c' := fun a b hab ⟨v, hv⟩ hcol => by
    obtain ⟨hva, hvb⟩ := mem_inter.mp hv
    by_cases ha : a = T0
    · subst ha
      have hb : b ≠ a := hab.symm
      dsimp only [c'] at hcol
      rw [Function.update_self, Function.update_of_ne hb] at hcol
      exact disjoint_left.mp (hdisj b (mem_filter.mpr ⟨mem_attach _ _, hcol.symm⟩)) hva hvb
    · by_cases hb : b = T0
      · subst hb
        dsimp only [c'] at hcol
        rw [Function.update_self, Function.update_of_ne ha] at hcol
        exact disjoint_left.mp (hdisj a (mem_filter.mpr ⟨mem_attach _ _, hcol⟩)) hvb hva
      · simp only [c', Function.update_of_ne ha, Function.update_of_ne hb] at hcol
        exact hc a b hab ⟨v, hv⟩ hcol
  have hT0i : T0 ∈ cblk c i := mem_filter.mpr ⟨mem_attach _ _, hT0c⟩
  have hcsz_i : csz c' i = csz c i - 1 := by
    have heq : cblk c' i = (cblk c i).erase T0 := by
      ext T; simp only [cblk, mem_filter, mem_attach, true_and, mem_erase, c']
      by_cases hT : T = T0
      · subst hT; simp [hij.symm]
      · simp [hT]
    unfold csz; rw [heq, card_erase_of_mem hT0i]
  have hcsz_j : csz c' j = csz c j + 1 := by
    have heq : cblk c' j = insert T0 (cblk c j) := by
      ext T; simp only [cblk, mem_filter, mem_attach, true_and, mem_insert, c']
      by_cases hT : T = T0
      · subst hT; simp
      · simp [hT]
    have hnot : T0 ∉ cblk c j := fun h => hij (hT0c.symm.trans (mem_filter.mp h).2)
    unfold csz; rw [heq, card_insert_of_notMem hnot]
  have hcsz_oth : ∀ k : I, k ≠ i → k ≠ j → csz c' k = csz c k := fun k hki hkj => by
    have heq : cblk c' k = cblk c k := by
      ext T; simp only [cblk, mem_filter, mem_attach, true_and, c']
      by_cases hT : T = T0
      · subst hT; simp [hkj.symm, hT0c, hki.symm]
      · simp [hT]
    unfold csz; rw [heq]
  have hle := hbal c' hc'
  unfold balScore at hle
  have hsplit : ∀ f : I → Nat, ∑ k : I, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := fun f => by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]; omega
  rw [hsplit (fun k => csz c' k * csz c' k), hsplit (fun k => csz c k * csz c k), hcsz_i, hcsz_j] at hle
  have hrest : ∑ k ∈ (univ.erase i).erase j, csz c' k * csz c' k =
      ∑ k ∈ (univ.erase i).erase j, csz c k * csz c k :=
    sum_congr rfl fun k hk => by rw [hcsz_oth k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [hrest] at hle
  have hpos_i : 1 ≤ csz c i := card_pos.mpr ⟨T0, hT0i⟩
  by_contra hgt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show csz c j + 2 ≤ csz c i by omega)
  have h1 : (csz c i - 1) * (csz c i - 1) + (csz c j + 1) * (csz c j + 1) <
      csz c i * csz c i + csz c j * csz c j := by
    rw [hd, show csz c j + 2 + d - 1 = csz c j + 1 + d by omega]
    have : (csz c j + 1 + d) * (csz c j + 1 + d) + (csz c j + 1) * (csz c j + 1) + (2 * d + 2) =
        (csz c j + 2 + d) * (csz c j + 2 + d) + csz c j * csz c j := by ring
    omega
  omega

private lemma suba2_bal_31_hit {M : S} {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {f j : I} (hcf : csz c f = 3) (hcj : csz c j = 1)
    {T : ↑(Triples M)} (hTf : T ∈ cblk c f) {U : ↑(Triples M)} (hUj : U ∈ cblk c j) :
    (T.1 ∩ U.1).Nonempty := by
  have hne : f ≠ j := fun h => by rw [h] at hcf; omega
  have hcblk_j : cblk c j = {U} := by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hcj
    have hUm := hUj; rw [hZ] at hUm; rw [hZ, mem_singleton.mp hUm]
  by_contra hdisj
  have hd : Disjoint T.1 U.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hdisj)
  have hle := suba2_bal_move hc hbal hne (mem_filter.mp hTf).2 (fun V hV => by rw [hcblk_j, mem_singleton] at hV; exact hV ▸ hd)
  omega

private lemma suba2_c01_csz {L M : S} (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {x w3 w4 : V} {i3 : I} {Tx : ↑(Triples M)}
    (hTx_eq : Tx.1 = {x, w3, w4}) (hTxc : c Tx = i3) (hcsz1 : csz c i3 = 1)
    (hx_not : ∀ j : I, j ≠ i3 → ∀ T ∈ cblk c j, x ∉ T.1) :
    3 ≤ td M w3 ∧ 3 ≤ td M w4 ∧ 8 ≤ td M w3 + td M w4 ∧ pd M w3 + pd M w4 ≤ 6 ∧
    ∀ j : I, j ≠ i3 → csz c j ≤ 2 := by
  have hcblk3 : cblk c i3 = {Tx} := by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
    have hTxm : Tx ∈ cblk c i3 := mem_filter.mpr ⟨mem_attach _ _, hTxc⟩
    rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]
  have hcov3 : cover c i3 = Tx.1 := by
    ext v; rw [mem_cover_iff, mem_tc]; constructor
    · rintro ⟨T, hvT, hTc⟩
      have hTm : T ∈ cblk c i3 := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
      rw [hcblk3, mem_singleton] at hTm; exact hTm ▸ hvT
    · intro hv; exact ⟨Tx, hv, hTxc⟩
  have hex_hit : ∀ j ∈ (univ : Finset I).erase i3, ∃ T ∈ cblk c j, w3 ∈ T.1 ∨ w4 ∈ T.1 := fun j hj => by
    have hne : j ≠ i3 := (mem_erase.mp hj).1
    obtain ⟨v, hv⟩ := k7_color_adj_of_no6 hc hno6 j i3 hne
    rw [hcov3] at hv; obtain ⟨hvj, hvTx⟩ := mem_inter.mp hv
    obtain ⟨T, hvT, hTc⟩ := mem_tc.mp (mem_cover_iff.mp hvj)
    have hTm : T ∈ cblk c j := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
    rw [hTx_eq] at hvTx
    rcases (show v = x ∨ v = w3 ∨ v = w4 by simpa using hvTx) with rfl | rfl | rfl
    · exact (hx_not j hne T hTm hvT).elim
    · exact ⟨T, hTm, Or.inl hvT⟩
    · exact ⟨T, hTm, Or.inr hvT⟩
  let g : I → ↑(Triples M) := fun j =>
    if h : j ∈ (univ : Finset I).erase i3 then Classical.choose (hex_hit j h) else Tx
  have hginj : Set.InjOn g ↑((univ : Finset I).erase i3) := fun j1 h1 j2 h2 heq => by
    have h1' : j1 ∈ (univ : Finset I).erase i3 := Finset.mem_coe.mp h1
    have h2' : j2 ∈ (univ : Finset I).erase i3 := Finset.mem_coe.mp h2
    have hg1 : g j1 ∈ cblk c j1 := by simp only [g, dif_pos h1']; exact (Classical.choose_spec (hex_hit j1 h1')).1
    have hg2 : g j2 ∈ cblk c j2 := by simp only [g, dif_pos h2']; exact (Classical.choose_spec (hex_hit j2 h2')).1
    rw [← (mem_filter.mp hg1).2, heq, (mem_filter.mp hg2).2]
  have hgsub : ((univ : Finset I).erase i3).image g ⊆ (ti (M := M) w3).erase Tx ∪ (ti (M := M) w4).erase Tx := by
    intro T hT; obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
    have hspec := Classical.choose_spec (hex_hit j hj)
    have hgT : g j ∈ cblk c j := by simp only [g, dif_pos hj]; exact hspec.1
    have hneTx : g j ≠ Tx := fun h => (mem_erase.mp hj).1 ((mem_filter.mp hgT).2.symm.trans (congrArg c h |>.trans hTxc))
    have hmem : w3 ∈ (g j).1 ∨ w4 ∈ (g j).1 := by simp only [g, dif_pos hj]; exact hspec.2
    rcases hmem with h3 | h4
    · exact mem_union_left _ (mem_erase.mpr ⟨hneTx, mem_filter.mpr ⟨mem_attach _ _, h3⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hneTx, mem_filter.mpr ⟨mem_attach _ _, h4⟩⟩)
  have h6le : 6 ≤ (td M w3 - 1) + (td M w4 - 1) := by
    have hc1 := card_le_card hgsub
    rw [card_image_of_injOn hginj, card_erase_of_mem (mem_univ i3), card_univ, Fintype.card_fin] at hc1
    have hc2 := card_union_le ((ti (M := M) w3).erase Tx) ((ti (M := M) w4).erase Tx)
    rw [card_erase_of_mem (show Tx ∈ ti (M := M) w3 from mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩),
        card_erase_of_mem (show Tx ∈ ti (M := M) w4 from mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩),
        ti_card w3, ti_card w4] at hc2
    omega
  have hdb3 := d_bound hM w3; have hdb4 := d_bound hM w4
  have htd3_pos : 1 ≤ td M w3 := by rw [← ti_card w3]; exact card_pos.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩⟩
  have htd4_pos : 1 ≤ td M w4 := by rw [← ti_card w4]; exact card_pos.mpr ⟨Tx, mem_filter.mpr ⟨mem_attach _ _, by rw [hTx_eq]; simp⟩⟩
  have hcsz_le2 : ∀ j : I, j ≠ i3 → csz c j ≤ 2 := fun j hj => by
    by_contra hgt
    have hhit : ((cblk c j).filter fun T => w3 ∈ T.1 ∨ w4 ∈ T.1).card ≤ 2 := by
      have hsub : (cblk c j).filter (fun T => w3 ∈ T.1 ∨ w4 ∈ T.1) ⊆
          ((cblk c j).filter fun T => w3 ∈ T.1) ∪ ((cblk c j).filter fun T => w4 ∈ T.1) := by
        intro T hT; rcases (mem_filter.mp hT).2 with h3 | h4
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hT).1, h3⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hT).1, h4⟩)
      have h1 : ∀ v : V, ((cblk c j).filter fun T => v ∈ T.1).card ≤ 1 := fun v => by
        rw [card_le_one]; intro T hT U hU
        by_contra hne
        exact hc T U hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp hU).2⟩⟩
          ((mem_filter.mp (mem_filter.mp hT).1).2.trans (mem_filter.mp (mem_filter.mp hU).1).2.symm)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by have := h1 w3; have := h1 w4; omega))
    have hrem : 0 < ((cblk c j).filter fun T => ¬(w3 ∈ T.1 ∨ w4 ∈ T.1)).card := by
      have := card_filter_add_card_filter_not (s := cblk c j) (p := fun T => w3 ∈ T.1 ∨ w4 ∈ T.1)
      change _ + _ = csz c j at this; omega
    obtain ⟨T0, hT0⟩ := card_pos.mp hrem
    obtain ⟨hT0j, hT0no⟩ := mem_filter.mp hT0
    have hT0_disj : Disjoint T0.1 Tx.1 := by
      rw [disjoint_left]; intro v hv0 hvTx; rw [hTx_eq] at hvTx
      rcases (show v = x ∨ v = w3 ∨ v = w4 by simpa using hvTx) with rfl | rfl | rfl
      · exact hx_not j hj T0 hT0j hv0
      · exact hT0no (Or.inl hv0)
      · exact hT0no (Or.inr hv0)
    have hle := suba2_bal_move hc hbal hj (mem_filter.mp hT0j).2 (fun U hU => by rw [hcblk3, mem_singleton] at hU; exact hU ▸ hT0_disj)
    omega
  exact ⟨by omega, by omega, by omega, by omega, hcsz_le2⟩

private structure SubA2Frame (L M : S) (c : Paint M 7) (A : Assign) (x : V) where
  w0 : V
  w1 : V
  w2 : V
  w3 : V
  w4 : V
  i0 : I
  i1 : I
  i2 : I
  i3 : I
  Tx : ↑(Triples M)
  hw01 : w0 ≠ w1
  hw02 : w0 ≠ w2
  hw03 : w0 ≠ w3
  hw04 : w0 ≠ w4
  hw12 : w1 ≠ w2
  hw13 : w1 ≠ w3
  hw14 : w1 ≠ w4
  hw23 : w2 ≠ w3
  hw24 : w2 ≠ w4
  hw34 : w3 ≠ w4
  hw0x : w0 ≠ x
  hw1x : w1 ≠ x
  hw2x : w2 ≠ x
  hw3x : w3 ≠ x
  hw4x : w4 ≠ x
  hi01 : i0 ≠ i1
  hi02 : i0 ≠ i2
  hi03 : i0 ≠ i3
  hi12 : i1 ≠ i2
  hi13 : i1 ≠ i3
  hi23 : i2 ≠ i3
  hp0 : (({x, w0} : B), i0) ∈ A
  hp1 : (({x, w1} : B), i1) ∈ A
  hp2 : (({x, w2} : B), i2) ∈ A
  hTx_eq : Tx.1 = {x, w3, w4}
  hTxc : c Tx = i3
  hWeq : (univ : Finset V) \ insert x (nb (remaining M A) x) = {w0, w1, w2, w3, w4}
  hx_not : ∀ j : I, j ≠ i3 → ∀ T ∈ cblk c j, x ∉ T.1

private lemma suba2_extract_frame {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (T0 : ↑(Triples M)) (hxT0 : x ∈ T0.1) :
    ∃ F : SubA2Frame L M c A x, F.Tx = T0 := by
  let Y := nb (remaining M A) x
  have hY6 : Y.card = 6 := by
    change (nb (remaining M A) x).card = 6
    exact (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hai3 : (ai A x).card = 3 := hacx
  obtain ⟨p, hp_in⟩ := card_pos.mp (show 0 < (ai A x).card by omega)
  have hrem2 : ((ai A x).erase p).card = 2 := by rw [card_erase_of_mem hp_in, hai3]
  obtain ⟨q, r, hqr, hqr_eq⟩ := card_eq_two.mp hrem2
  have hq_in : q ∈ (ai A x).erase p := by rw [hqr_eq]; simp
  have hr_in : r ∈ (ai A x).erase p := by rw [hqr_eq]; simp
  have hqp : q ≠ p := (mem_erase.mp hq_in).1
  have hrp : r ≠ p := (mem_erase.mp hr_in).1
  obtain ⟨hpA, hxp⟩ := mem_filter.mp hp_in
  obtain ⟨hqA, hxq⟩ := mem_filter.mp (mem_erase.mp hq_in).2
  obtain ⟨hrA, hxr⟩ := mem_filter.mp (mem_erase.mp hr_in).2
  obtain ⟨w0, hw0x, hp1⟩ := ends (pair2 (hA.1 p hpA).1) hxp
  obtain ⟨w1, hw1x, hq1⟩ := ends (pair2 (hA.1 q hqA).1) hxq
  obtain ⟨w2, hw2x, hr1⟩ := ends (pair2 (hA.1 r hrA).1) hxr
  let i0 := p.2; let i1 := q.2; let i2 := r.2
  have hp0 : (({x, w0} : B), i0) ∈ A := (Prod.ext hp1.symm rfl : ({x, w0}, i0) = p) ▸ hpA
  have hp1' : (({x, w1} : B), i1) ∈ A := (Prod.ext hq1.symm rfl : ({x, w1}, i1) = q) ▸ hqA
  have hp2' : (({x, w2} : B), i2) ∈ A := (Prod.ext hr1.symm rfl : ({x, w2}, i2) = r) ▸ hrA
  have hw01 : w0 ≠ w1 := fun h => (hA.2 p hpA q hqA hqp.symm).1 (by rw [hp1, hq1, h])
  have hw02 : w0 ≠ w2 := fun h => (hA.2 p hpA r hrA hrp.symm).1 (by rw [hp1, hr1, h])
  have hw12 : w1 ≠ w2 := fun h => (hA.2 q hqA r hrA hqr).1 (by rw [hq1, hr1, h])
  have hi01 : i0 ≠ i1 := fun h => disjoint_left.mp ((hA.2 p hpA q hqA hqp.symm).2 h) hxp hxq
  have hi02 : i0 ≠ i2 := fun h => disjoint_left.mp ((hA.2 p hpA r hrA hrp.symm).2 h) hxp hxr
  have hi12 : i1 ≠ i2 := fun h => disjoint_left.mp ((hA.2 q hqA r hrA hqr).2 h) hxq hxr
  have hti1 : (ti (M := M) x).card = 1 := by rw [ti_card, htdx]
  have hT0_in : T0 ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxT0⟩
  have hT0_uniq : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0 := fun T hxT =>
    card_le_one.mp (Nat.le_of_eq hti1) T (mem_filter.mpr ⟨mem_attach _ _, hxT⟩) T0 hT0_in
  have hTx3 : T0.1.card = 3 := by
    have hge3 : 3 ≤ T0.1.card := (mem_filter.mp T0.2).2
    have hle4 : T0.1.card ≤ 4 := QuadFrame.maxSize hL T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1)
    have hdbq := d_bound_quad hM x; have hsp := residual_split hA x
    by_contra hne
    have h4 : T0.1.card = 4 := by omega
    have hqpos : 1 ≤ (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
      Finset.one_le_card.mpr ⟨T0.1, mem_filter.mpr ⟨(mem_filter.mp T0.2).1, h4, hxT0⟩⟩
    omega
  have hTx_er : (T0.1.erase x).card = 2 := by rw [card_erase_of_mem hxT0, hTx3]
  obtain ⟨w3, w4, hw34, hTx_er_eq⟩ := card_eq_two.mp hTx_er
  have hTx_eq : T0.1 = {x, w3, w4} := by rw [← insert_erase hxT0, hTx_er_eq]
  have hw3x : w3 ≠ x := (mem_erase.mp (by rw [hTx_er_eq]; simp)).1
  have hw4x : w4 ≠ x := (mem_erase.mp (by rw [hTx_er_eq]; simp)).1
  let i3 := c T0
  have hi03 : i0 ≠ i3 := fun h => disjoint_left.mp ((hA.1 _ hp0).2 T0 h.symm) hxT0 (by simp)
  have hi13 : i1 ≠ i3 := fun h => disjoint_left.mp ((hA.1 _ hp1').2 T0 h.symm) hxT0 (by simp)
  have hi23 : i2 ≠ i3 := fun h => disjoint_left.mp ((hA.1 _ hp2').2 T0 h.symm) hxT0 (by simp)
  have hdisj_w : ∀ w, (({x, w} : B) ∈ Pairs M) → w ≠ x → w ∉ T0.1 := fun w hpP hwx hwT =>
    E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM (T := T0) hwx.symm hxT0 hwT hpP
  have hw03 : w0 ≠ w3 := fun h => hdisj_w w0 (hA.1 _ hp0).1 hw0x (by rw [h, hTx_eq]; simp)
  have hw04 : w0 ≠ w4 := fun h => hdisj_w w0 (hA.1 _ hp0).1 hw0x (by rw [h, hTx_eq]; simp)
  have hw13 : w1 ≠ w3 := fun h => hdisj_w w1 (hA.1 _ hp1').1 hw1x (by rw [h, hTx_eq]; simp)
  have hw14 : w1 ≠ w4 := fun h => hdisj_w w1 (hA.1 _ hp1').1 hw1x (by rw [h, hTx_eq]; simp)
  have hw23 : w2 ≠ w3 := fun h => hdisj_w w2 (hA.1 _ hp2').1 hw2x (by rw [h, hTx_eq]; simp)
  have hw24 : w2 ≠ w4 := fun h => hdisj_w w2 (hA.1 _ hp2').1 hw2x (by rw [h, hTx_eq]; simp)
  let W := (univ : Finset V) \ insert x Y
  have hW5 : W.card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hY6]
  have hWeq : W = {w0, w1, w2, w3, w4} := by
    have hsub : ({w0, w1, w2, w3, w4} : B) ⊆ W := fun v hv => by
      refine mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩
      rcases (show v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl
      · rcases mem_insert.mp h with rfl | hY; exact hw0x rfl; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp0, rfl⟩)
      · rcases mem_insert.mp h with rfl | hY; exact hw1x rfl; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp1', rfl⟩)
      · rcases mem_insert.mp h with rfl | hY; exact hw2x rfl; exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_, hp2', rfl⟩)
      · rcases mem_insert.mp h with rfl | hY; exact hw3x rfl; exact hdisj_w v (mem_sdiff.mp (mem_nb.mp hY)).1 hw3x (by rw [hTx_eq]; simp)
      · rcases mem_insert.mp h with rfl | hY; exact hw4x rfl; exact hdisj_w v (mem_sdiff.mp (mem_nb.mp hY)).1 hw4x (by rw [hTx_eq]; simp)
    have hc5 : ({w0, w1, w2, w3, w4} : B).card = 5 := by simp [hw01, hw02, hw03, hw04, hw12, hw13, hw14, hw23, hw24, hw34]
    exact (eq_of_subset_of_card_le hsub (by rw [hc5, hW5])).symm
  have hx_not : ∀ j : I, j ≠ i3 → ∀ T ∈ cblk c j, x ∉ T.1 := fun j hj T hTj hxT =>
    hj ((mem_filter.mp hTj).2.symm.trans (congrArg c (hT0_uniq T hxT)))
  exact ⟨⟨w0, w1, w2, w3, w4, i0, i1, i2, i3, T0,
    hw01, hw02, hw03, hw04, hw12, hw13, hw14, hw23, hw24, hw34,
    hw0x, hw1x, hw2x, hw3x, hw4x, hi01, hi02, hi03, hi12, hi13, hi23,
    hp0, hp1', hp2', hTx_eq, rfl, hWeq, hx_not⟩, rfl⟩

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def c2 (n : Nat) : Nat := n * (n - 1) / 2

private lemma c2_eq_card_powersetCard (s : Finset V) :
    (s.powersetCard 2).card = c2 s.card := by
  rw [Finset.card_powersetCard, Nat.choose_two_right]; rfl

private lemma lin_pack_within {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) (U : Finset V) :
    ∑ b ∈ M, c2 (b ∩ U).card ≤ c2 U.card := by
  have hdisj : Set.PairwiseDisjoint (M : Set B) (fun b => (b ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e hea heb
    have hsubA : e ⊆ a := subset_trans (mem_powersetCard.mp hea).1 inter_subset_left
    have hsubB : e ⊆ b := subset_trans (mem_powersetCard.mp heb).1 inter_subset_left
    have h2 : e.card = 2 := (mem_powersetCard.mp hea).2
    have hlin := QuadFrame.linear hL a (QuadCore.subset hM ha) b (QuadCore.subset hM hb) hab
    have hle : e.card ≤ (a ∩ b).card := card_le_card (subset_inter hsubA hsubB)
    omega
  have hsub : M.biUnion (fun b => (b ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro e he
    obtain ⟨b, _, heb⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨subset_trans (mem_powersetCard.mp heb).1 inter_subset_right, (mem_powersetCard.mp heb).2⟩
  calc ∑ b ∈ M, c2 (b ∩ U).card
      = ∑ b ∈ M, ((b ∩ U).powersetCard 2).card := sum_congr rfl fun b _ => (c2_eq_card_powersetCard _).symm
    _ = (M.biUnion (fun b => (b ∩ U).powersetCard 2)).card := (card_biUnion hdisj).symm
    _ ≤ (U.powersetCard 2).card := card_le_card hsub
    _ = c2 U.card := c2_eq_card_powersetCard U

private lemma lin_pack_cross {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {U1 U2 : Finset V} (hU : Disjoint U1 U2) :
    ∑ b ∈ M, (b ∩ U1).card * (b ∩ U2).card ≤ U1.card * U2.card := by
  have hdisj : Set.PairwiseDisjoint (M : Set B) (fun b => (b ∩ U1) ×ˢ (b ∩ U2)) := by
    intro a ha b hb hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨h1a, h2a⟩ := mem_product.mp hpa
    obtain ⟨h1b, h2b⟩ := mem_product.mp hpb
    have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp hU (mem_inter.mp h1a).2 (h ▸ (mem_inter.mp h2a).2)
    have hsub : ({p.1, p.2} : B) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp h1a).1, (mem_inter.mp h1b).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h2a).1, (mem_inter.mp h2b).1⟩))
    have hlin := QuadFrame.linear hL a (QuadCore.subset hM ha) b (QuadCore.subset hM hb) hab
    have hle := card_le_card hsub; rw [card_pair hne] at hle; omega
  have hsub : M.biUnion (fun b => (b ∩ U1) ×ˢ (b ∩ U2)) ⊆ U1 ×ˢ U2 := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpb
    exact mem_product.mpr ⟨(mem_inter.mp h1).2, (mem_inter.mp h2).2⟩
  calc ∑ b ∈ M, (b ∩ U1).card * (b ∩ U2).card
      = ∑ b ∈ M, ((b ∩ U1) ×ˢ (b ∩ U2)).card := sum_congr rfl fun b _ => (card_product _ _).symm
    _ = (M.biUnion (fun b => (b ∩ U1) ×ˢ (b ∩ U2))).card := (card_biUnion hdisj).symm
    _ ≤ (U1 ×ˢ U2).card := card_le_card hsub
    _ = U1.card * U2.card := card_product U1 U2

private lemma suba2_sum_M_split {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A) (f : B → Nat) :
    ∑ b ∈ M, f b =
      (∑ j : I, ∑ T ∈ cblk c j, f T.1) +
      (∑ j : I, ∑ p ∈ A.filter (fun p => p.2 = j), f p.1) +
      ∑ e ∈ remaining M A, f e := by
  have hM_part : M = Triples M ∪ Pairs M := by
    ext b; simp only [mem_union, Triples, Pairs, mem_filter]
    constructor
    · intro hb
      have hge2 := QuadFrame.minSize hL b (QuadCore.subset hM hb)
      by_cases h2 : b.card = 2
      · exact Or.inr ⟨hb, h2⟩
      · exact Or.inl ⟨hb, by omega⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hdisjTP : Disjoint (Triples M) (Pairs M) := by
    rw [disjoint_left]; intro b hT hP
    have h1 := (mem_filter.mp hT).2; have h2 := (mem_filter.mp hP).2; omega
  have hP_part : Pairs M = A.image Prod.fst ∪ remaining M A := by
    ext e; simp only [remaining, mem_union, mem_sdiff]
    constructor
    · intro he; by_cases h : e ∈ A.image Prod.fst; exact Or.inl h; exact Or.inr ⟨he, h⟩
    · rintro (he | ⟨he, _⟩)
      · obtain ⟨p, hpA, rfl⟩ := mem_image.mp he; exact (hA.1 p hpA).1
      · exact he
  have hdisjAR : Disjoint (A.image Prod.fst) (remaining M A) := disjoint_sdiff_self_right
  have hinjA : Set.InjOn Prod.fst (A : Set Entry) := fun p hp q hq heq => by
    by_contra hne; exact (hA.2 p hp q hq hne).1 heq
  have hsumT : ∑ b ∈ Triples M, f b = ∑ j : I, ∑ T ∈ cblk c j, f T.1 := by
    rw [← sum_attach (Triples M) f]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Triples M).attach) (t := (univ : Finset I))
      (g := c) (fun _ _ => mem_univ _) (fun T : ↑(Triples M) => f T.1)
    rw [← hfib]; rfl
  have hsumA : ∑ b ∈ A.image Prod.fst, f b = ∑ j : I, ∑ p ∈ A.filter (fun p => p.2 = j), f p.1 := by
    rw [sum_image hinjA]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := (univ : Finset I))
      (g := Prod.snd) (fun _ _ => mem_univ _) (fun p => f p.1)
    rw [← hfib]
  conv_lhs => rw [hM_part, sum_union hdisjTP, hP_part, sum_union hdisjAR, hsumT, hsumA, ← Nat.add_assoc]

private lemma suba2_used_x {L M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) {x : V} (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) :
    used c A x = {F.i0, F.i1, F.i2, F.i3} := by
  let Ux : Finset I := {F.i0, F.i1, F.i2, F.i3}
  have hUx4 : Ux.card = 4 := by simp [Ux, F.hi01, F.hi02, F.hi03, F.hi12, F.hi13, F.hi23]
  have hsub : Ux ⊆ used c A x := by
    intro i hi
    rcases (show i = F.i0 ∨ i = F.i1 ∨ i = F.i2 ∨ i = F.i3 by simpa [Ux] using hi) with rfl | rfl | rfl | rfl
    · exact mem_union_right _ (mem_pc.mpr ⟨_, F.hp0, by simp, rfl⟩)
    · exact mem_union_right _ (mem_pc.mpr ⟨_, F.hp1, by simp, rfl⟩)
    · exact mem_union_right _ (mem_pc.mpr ⟨_, F.hp2, by simp, rfl⟩)
    · exact mem_union_left _ (mem_tc.mpr ⟨F.Tx, by rw [F.hTx_eq]; simp, F.hTxc⟩)
  have hcard : (used c A x).card = 4 := by rw [used_card hc hA x, htdx, hacx]
  exact (eq_of_subset_of_card_le hsub (by rw [hUx4, hcard])).symm

private lemma suba2_full_Y {L M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) {y : V} (hy : y ∈ nb (remaining M A) x)
    {f : I} (hf : f ∉ ({F.i0, F.i1, F.i2, F.i3} : Finset I)) :
    f ∈ used c A y := by
  have hfx : f ∉ used c A x := by rw [suba2_used_x hc hA hacx htdx F]; exact hf
  by_contra hfy
  exact suba2_no_add_contra hA hmin (mem_nb.mp hy) hfx hfy

private lemma suba2_full_W012 {L M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hb0 : ∀ (D : Assign), Valid c D → (∀ G, Valid c G → phi M D ≤ phi M G) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v → ∀ f : I, f ∉ used c D v → f ∈ used c D w)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) {w : V} (hw : w ∈ ({F.w0, F.w1, F.w2} : B))
    {f : I} (hf : f ∉ ({F.i0, F.i1, F.i2, F.i3} : Finset I)) :
    f ∈ used c A w := by
  have hfx : f ∉ used c A x := by rw [suba2_used_x hc hA hacx htdx F]; exact hf
  rcases (show w = F.w0 ∨ w = F.w1 ∨ w = F.w2 by simpa using hw) with rfl | rfl | rfl
  · exact hb0 A hA hmin x hrx hacx htdx _ F.hp0 (by simp) F.w0 (by simp) F.hw0x f hfx
  · exact hb0 A hA hmin x hrx hacx htdx _ F.hp1 (by simp) F.w1 (by simp) F.hw1x f hfx
  · exact hb0 A hA hmin x hrx hacx htdx _ F.hp2 (by simp) F.w2 (by simp) F.hw2x f hfx

private lemma suba2_swap_rdeg5_W {L M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) {w y : V} (hy : y ∈ nb (remaining M A) x)
    {f : I} (hf : f ∉ ({F.i0, F.i1, F.i2, F.i3} : Finset I))
    (hwy : (({w, y} : B), f) ∈ A) :
    5 ≤ rdeg M A w := by
  have hfx : f ∉ used c A x := by rw [suba2_used_x hc hA hacx htdx F]; exact hf
  have hpyw : (({y, w} : B), f) ∈ A := by
    have : (({y, w} : B), f) = (({w, y} : B), f) := Prod.ext (Finset.pair_comm y w) rfl
    rw [this]; exact hwy
  obtain ⟨_, hle⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hy) hpyw hfx
  omega

private lemma suba2_swap_add_r5 {L M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) {w y : V} (hy : y ∈ nb (remaining M A) x)
    {f : I} (hf : f ∉ ({F.i0, F.i1, F.i2, F.i3} : Finset I))
    (hr5 : rdeg M A w = 5) (hwy : (({w, y} : B), f) ∈ A)
    {j : I} (hjw : j ∉ used c A w) :
    j ∈ used c A y := by
  have hfx : f ∉ used c A x := by rw [suba2_used_x hc hA hacx htdx F]; exact hf
  have hpyw : (({y, w} : B), f) ∈ A := by
    have : (({y, w} : B), f) = (({w, y} : B), f) := Prod.ext (Finset.pair_comm y w) rfl
    rw [this]; exact hwy
  exact swap_add_of_rdeg5 hA hmin hrx hr5 (mem_nb.mp hy) hpyw hfx hjw

private lemma suba2_deg_ge_4 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) {v : V}
    (hv : v ∈ ({F.w0, F.w1, F.w2} : B) ∪ nb (remaining M A) x) :
    4 ≤ pd M v + td M v := by
  have hpdx : pd M x = 9 := by have hsp := residual_split hA x; omega
  rcases mem_union.mp hv with hw | hy
  · rcases (show v = F.w0 ∨ v = F.w1 ∨ v = F.w2 by simpa using hw) with rfl | rfl | rfl
    · have := suba2_pair_deg_ge_14 hL hM F.hw0x.symm (hA.1 _ F.hp0).1; omega
    · have := suba2_pair_deg_ge_14 hL hM F.hw1x.symm (hA.1 _ F.hp1).1; omega
    · have := suba2_pair_deg_ge_14 hL hM F.hw2x.symm (hA.1 _ F.hp2).1; omega
  · have hxe : ({x, v} : B) ∈ Pairs M := (mem_sdiff.mp (mem_nb.mp hy)).1
    have hxv : x ≠ v := fun h => mem_pair_ne hxe h
    have := suba2_pair_deg_ge_14 hL hM hxv hxe; omega

private lemma suba2_pdp_tdp_W012_Y {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x : V} (htdx : td M x = 1) (F : SubA2Frame L M c A x) {v : V}
    (hv : v ∈ ({F.w0, F.w1, F.w2} : B) ∪ nb (remaining M A) x) :
    pdpM M x v = pd M v - 1 ∧ tdpM M x v = td M v := by
  have hxe : ({x, v} : B) ∈ Pairs M := by
    rcases mem_union.mp hv with hw | hy
    · rcases (show v = F.w0 ∨ v = F.w1 ∨ v = F.w2 by simpa using hw) with rfl | rfl | rfl
      · exact (hA.1 _ F.hp0).1
      · exact (hA.1 _ F.hp1).1
      · exact (hA.1 _ F.hp2).1
    · exact (mem_sdiff.mp (mem_nb.mp hy)).1
  have hxv : x ≠ v := fun h => mem_pair_ne hxe h
  have hp_eq : (Pairs M).filter (fun e => x ∉ e ∧ v ∈ e) =
      ((Pairs M).filter (fun e => v ∈ e)).erase {x, v} := by
    ext e; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨heP, hxe', hve⟩
      exact ⟨fun h => hxe' (h ▸ by simp), heP, hve⟩
    · rintro ⟨hne, heP, hve⟩
      refine ⟨heP, fun hxe' => hne ?_, hve⟩
      have hsub : ({x, v} : B) ⊆ e := insert_subset hxe' (singleton_subset_iff.mpr hve)
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hxv, heP.2])).symm
  have hpdp : pdpM M x v = pd M v - 1 := by
    unfold pdpM; rw [hp_eq, card_erase_of_mem (mem_filter.mpr ⟨hxe, by simp⟩)]
  have hvnTx : v ∉ F.Tx.1 := fun hvTx => E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM (T := F.Tx) hxv (by rw [F.hTx_eq]; simp) hvTx hxe
  have hti1 : (ti (M := M) x).card = 1 := by rw [ti_card, htdx]
  have hTx_in : F.Tx ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, by rw [F.hTx_eq]; simp⟩
  have htd_eq : (Triples M).filter (fun T => x ∉ T ∧ v ∈ T) = (Triples M).filter (fun T => v ∈ T) := by
    ext T; simp only [mem_filter]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hTM, hvT⟩ => ⟨hTM, fun hxT => hvnTx ?_, hvT⟩⟩
    have hTeq : (⟨T, mem_filter.mpr hTM⟩ : ↑(Triples M)) = F.Tx :=
      card_le_one.mp (Nat.le_of_eq hti1) _ (mem_filter.mpr ⟨mem_attach _ _, hxT⟩) _ hTx_in
    exact (congrArg Subtype.val hTeq) ▸ hvT
  exact ⟨hpdp, by unfold tdpM; rw [htd_eq]⟩

private lemma suba2_pdp_tdp_W34 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} {x : V} (htdx : td M x = 1) (F : SubA2Frame L M c A x) {v : V}
    (hv : v ∈ ({F.w3, F.w4} : B)) :
    pdpM M x v = pd M v ∧ tdpM M x v = td M v - 1 := by
  have hvTx : v ∈ F.Tx.1 := by rw [F.hTx_eq]; rcases (show v = F.w3 ∨ v = F.w4 by simpa using hv) with rfl | rfl <;> simp
  have hvx : v ≠ x := by rcases (show v = F.w3 ∨ v = F.w4 by simpa using hv) with rfl | rfl; exact F.hw3x; exact F.hw4x
  have hp_eq : (Pairs M).filter (fun e => x ∉ e ∧ v ∈ e) = (Pairs M).filter (fun e => v ∈ e) := by
    ext e; simp only [mem_filter]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨heP, hve⟩ => ⟨heP, fun hxe => ?_, hve⟩⟩
    have hsub : ({x, v} : B) ⊆ e := insert_subset hxe (singleton_subset_iff.mpr hve)
    have heq : ({x, v} : B) = e := eq_of_subset_of_card_le hsub (by rw [card_pair hvx.symm, heP.2])
    exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM (T := F.Tx) hvx.symm (by rw [F.hTx_eq]; simp) hvTx (heq.symm ▸ mem_filter.mpr heP)
  have hti1 : (ti (M := M) x).card = 1 := by rw [ti_card, htdx]
  have hTx_in : F.Tx ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, by rw [F.hTx_eq]; simp⟩
  have htd_eq : (Triples M).filter (fun T => x ∉ T ∧ v ∈ T) =
      ((Triples M).filter (fun T => v ∈ T)).erase F.Tx.1 := by
    ext T; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hTM, hxT, hvT⟩
      exact ⟨fun h => hxT (h ▸ by rw [F.hTx_eq]; simp), hTM, hvT⟩
    · rintro ⟨hne, hTM, hvT⟩
      refine ⟨hTM, fun hxT => hne ?_, hvT⟩
      have hTeq : (⟨T, mem_filter.mpr hTM⟩ : ↑(Triples M)) = F.Tx :=
        card_le_one.mp (Nat.le_of_eq hti1) _ (mem_filter.mpr ⟨mem_attach _ _, hxT⟩) _ hTx_in
      exact congrArg Subtype.val hTeq
  exact ⟨by unfold pdpM; rw [hp_eq],
    by unfold tdpM; rw [htd_eq, card_erase_of_mem (mem_filter.mpr ⟨F.Tx.2, hvTx⟩)]⟩

private lemma suba2_c01_lm_ge_8 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i) {A : Assign} {x : V}
    (F : SubA2Frame L M c A x) (hcsz1 : csz c F.i3 = 1) :
    8 ≤ (Triples M).card := by
  have hsum_csz : ∑ j : I, csz c j = (Triples M).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Triples M).attach) (t := (univ : Finset I))
      (f := c) (fun _ _ => mem_univ _)
    rw [card_attach] at hfib; exact hfib.symm
  by_contra hlt
  have h7 : (Triples M).card = 7 := by
    have hge7 : 7 ≤ ∑ j : I, csz c j := by
      calc 7 = ∑ _j : I, 1 := by simp
        _ ≤ ∑ j : I, csz c j := sum_le_sum fun j _ => hpos j
    omega
  have hall1 : ∀ j : I, csz c j = 1 := fun j => by
    by_contra hne
    have hge2 : 2 ≤ csz c j := by have := hpos j; omega
    have hsum : 8 ≤ ∑ k : I, csz c k := by
      rw [← add_sum_erase _ _ (mem_univ j)]
      have hrest : 6 ≤ ∑ k ∈ (univ : Finset I).erase j, csz c k := by
        calc 6 = ∑ _k ∈ (univ : Finset I).erase j, 1 := by simp
          _ ≤ ∑ k ∈ (univ : Finset I).erase j, csz c k := sum_le_sum fun k _ => hpos k
      omega
    omega
  have hexU : ∀ j : I, ∃ T : ↑(Triples M), cblk c j = {T} := fun j => card_eq_one.mp (hall1 j)
  let U : I → ↑(Triples M) := fun j => Classical.choose (hexU j)
  have hUcblk : ∀ j : I, cblk c j = {U j} := fun j => Classical.choose_spec (hexU j)
  have hUc : ∀ j : I, c (U j) = j := fun j =>
    (mem_filter.mp (show U j ∈ cblk c j by rw [hUcblk j]; simp)).2
  have hUcov : ∀ j : I, cover c j = (U j).1 := fun j => by
    ext v; rw [mem_cover_iff, mem_tc]; constructor
    · rintro ⟨T, hvT, hTc⟩
      have hTm : T ∈ cblk c j := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
      rw [hUcblk j, mem_singleton] at hTm; exact hTm ▸ hvT
    · intro hv; exact ⟨U j, hv, hUc j⟩
  have hUi3 : U F.i3 = F.Tx := by
    have hTm : F.Tx ∈ cblk c F.i3 := mem_filter.mpr ⟨mem_attach _ _, F.hTxc⟩
    rw [hUcblk F.i3, mem_singleton] at hTm; exact hTm.symm
  have hUhit : ∀ j : I, j ≠ F.i3 → F.w3 ∈ (U j).1 ∨ F.w4 ∈ (U j).1 := fun j hj => by
    obtain ⟨v, hv⟩ := k7_color_adj_of_no6 hc hno6 j F.i3 hj
    rw [hUcov j, hUcov F.i3, hUi3, F.hTx_eq] at hv
    obtain ⟨hvU, hvTx⟩ := mem_inter.mp hv
    rcases (show v = x ∨ v = F.w3 ∨ v = F.w4 by simpa using hvTx) with rfl | rfl | rfl
    · exact (F.hx_not j hj (U j) (by rw [hUcblk j]; simp) hvU).elim
    · exact Or.inl hvU
    · exact Or.inr hvU
  have hUnotboth : ∀ j : I, j ≠ F.i3 → ¬(F.w3 ∈ (U j).1 ∧ F.w4 ∈ (U j).1) := fun j hj ⟨h3, h4⟩ => by
    have hne : (U j).1 ≠ F.Tx.1 := fun h => hj ((hUc j).symm.trans (congrArg c (Subtype.ext h) |>.trans F.hTxc))
    have hlin := QuadFrame.linear hL (U j).1 (QuadCore.subset hM (mem_filter.mp (U j).2).1)
      F.Tx.1 (QuadCore.subset hM (mem_filter.mp F.Tx.2).1) hne
    have hsub : ({F.w3, F.w4} : B) ⊆ (U j).1 ∩ F.Tx.1 :=
      insert_subset (mem_inter.mpr ⟨h3, by rw [F.hTx_eq]; simp⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, by rw [F.hTx_eq]; simp⟩))
    have := (card_le_card hsub).trans hlin; rw [card_pair F.hw34] at this; omega
  let J3 := ((univ : Finset I).erase F.i3).filter fun j => F.w3 ∈ (U j).1
  let J4 := ((univ : Finset I).erase F.i3).filter fun j => F.w4 ∈ (U j).1
  have hJpart : J3.card + J4.card = 6 := by
    have hu : J3 ∪ J4 = (univ : Finset I).erase F.i3 := by
      ext j; simp only [J3, J4, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hUhit j h.1 with h3 | h4; exact Or.inl ⟨h, h3⟩; exact Or.inr ⟨h, h4⟩
    have hd : Disjoint J3 J4 := by
      rw [disjoint_left]; intro j h3 h4
      exact hUnotboth j (mem_erase.mp (mem_filter.mp h3).1).1 ⟨(mem_filter.mp h3).2, (mem_filter.mp h4).2⟩
    rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (mem_univ F.i3), card_univ, Fintype.card_fin]
  have hbound : ∀ (A B' : Finset I) (wa wb : V),
      (∀ j ∈ A, j ≠ F.i3 ∧ wa ∈ (U j).1 ∧ wb ∉ (U j).1) →
      (∀ k ∈ B', k ≠ F.i3 ∧ wb ∈ (U k).1 ∧ wa ∉ (U k).1) →
      ∀ j ∈ A, B'.card ≤ (U j).1.card - 1 := fun A B' wa wb hA' hB' j hj => by
    have hjk_ne : ∀ k ∈ B', j ≠ k := fun k hk h => (hA' j hj).2.2 (h ▸ (hB' k hk).2.1)
    have hex_v : ∀ k ∈ B', ∃ v ∈ (U j).1.erase wa, v ∈ (U k).1 := fun k hk => by
      obtain ⟨v, hv⟩ := k7_color_adj_of_no6 hc hno6 j k (hjk_ne k hk)
      rw [hUcov j, hUcov k] at hv; obtain ⟨hvj, hvk⟩ := mem_inter.mp hv
      exact ⟨v, mem_erase.mpr ⟨fun h => (hB' k hk).2.2 (h ▸ hvk), hvj⟩, hvk⟩
    let φ : I → V := fun k => if hk : k ∈ B' then Classical.choose (hex_v k hk) else wa
    have hφ_inj : Set.InjOn φ (B' : Set I) := fun k1 hk1 k2 hk2 heq => by
      have hk1' : k1 ∈ B' := Finset.mem_coe.mp hk1
      have hk2' : k2 ∈ B' := Finset.mem_coe.mp hk2
      by_contra hne
      have hneU : (U k1).1 ≠ (U k2).1 := fun h => hne ((hUc k1).symm.trans (congrArg c (Subtype.ext h) |>.trans (hUc k2)))
      have hlin := QuadFrame.linear hL (U k1).1 (QuadCore.subset hM (mem_filter.mp (U k1).2).1)
        (U k2).1 (QuadCore.subset hM (mem_filter.mp (U k2).2).1) hneU
      have hv1 := Classical.choose_spec (hex_v k1 hk1')
      have hv2 := Classical.choose_spec (hex_v k2 hk2')
      have hφ1 : φ k1 = Classical.choose (hex_v k1 hk1') := dif_pos hk1'
      have hφ2 : φ k2 = Classical.choose (hex_v k2 hk2') := dif_pos hk2'
      have hne_wb : φ k1 ≠ wb := fun h => (hA' j hj).2.2 (h ▸ (mem_erase.mp (hφ1 ▸ hv1.1)).2)
      have hsub : ({φ k1, wb} : B) ⊆ (U k1).1 ∩ (U k2).1 :=
        insert_subset (mem_inter.mpr ⟨hφ1 ▸ hv1.2, heq ▸ hφ2 ▸ hv2.2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hB' k1 hk1').2.1, (hB' k2 hk2').2.1⟩))
      have := (card_le_card hsub).trans hlin; rw [card_pair hne_wb] at this; omega
    have hφ_sub : B'.image φ ⊆ (U j).1.erase wa := fun v hv => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
      simp only [φ, dif_pos hk]; exact (Classical.choose_spec (hex_v k hk)).1
    have hle := card_le_card hφ_sub
    rw [card_image_of_injOn hφ_inj, card_erase_of_mem (hA' j hj).2.1] at hle
    exact hle
  have hJ3p : ∀ j ∈ J3, j ≠ F.i3 ∧ F.w3 ∈ (U j).1 ∧ F.w4 ∉ (U j).1 := fun j hj => by
    have h1 := mem_filter.mp hj; have hne := (mem_erase.mp h1.1).1
    exact ⟨hne, h1.2, fun h4 => hUnotboth j hne ⟨h1.2, h4⟩⟩
  have hJ4p : ∀ k ∈ J4, k ≠ F.i3 ∧ F.w4 ∈ (U k).1 ∧ F.w3 ∉ (U k).1 := fun k hk => by
    have h1 := mem_filter.mp hk; have hne := (mem_erase.mp h1.1).1
    exact ⟨hne, h1.2, fun h3 => hUnotboth k hne ⟨h3, h1.2⟩⟩
  have hcsz := suba2_c01_csz hM hno6 hc hbal F.hTx_eq F.hTxc hcsz1 F.hx_not
  have hJ3_ne : J3.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have htd3 : td M F.w3 ≤ 1 := by
      rw [← ti_card F.w3]; refine card_le_one.mpr fun T hT T' hT' => ?_
      have h1 : T = F.Tx := by
        by_contra hne
        have hcj : c T ≠ F.i3 := fun hcT => hne (by
          have hTm : T ∈ cblk c F.i3 := mem_filter.mpr ⟨mem_attach _ _, hcT⟩
          rw [hUcblk F.i3, mem_singleton, hUi3] at hTm; exact hTm)
        have hTU : T = U (c T) := by
          have hTm : T ∈ cblk c (c T) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          rw [hUcblk (c T), mem_singleton] at hTm; exact hTm
        have hmem : c T ∈ J3 := mem_filter.mpr ⟨mem_erase.mpr ⟨hcj, mem_univ _⟩, hTU ▸ (mem_filter.mp hT).2⟩
        rw [hemp] at hmem; exact notMem_empty _ hmem
      have h2 : T' = F.Tx := by
        by_contra hne
        have hcj : c T' ≠ F.i3 := fun hcT => hne (by
          have hTm : T' ∈ cblk c F.i3 := mem_filter.mpr ⟨mem_attach _ _, hcT⟩
          rw [hUcblk F.i3, mem_singleton, hUi3] at hTm; exact hTm)
        have hTU : T' = U (c T') := by
          have hTm : T' ∈ cblk c (c T') := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          rw [hUcblk (c T'), mem_singleton] at hTm; exact hTm
        have hmem : c T' ∈ J3 := mem_filter.mpr ⟨mem_erase.mpr ⟨hcj, mem_univ _⟩, hTU ▸ (mem_filter.mp hT').2⟩
        rw [hemp] at hmem; exact notMem_empty _ hmem
      exact h1.trans h2.symm
    omega
  have hJ4_ne : J4.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have htd4 : td M F.w4 ≤ 1 := by
      rw [← ti_card F.w4]; refine card_le_one.mpr fun T hT T' hT' => ?_
      have h1 : T = F.Tx := by
        by_contra hne
        have hcj : c T ≠ F.i3 := fun hcT => hne (by
          have hTm : T ∈ cblk c F.i3 := mem_filter.mpr ⟨mem_attach _ _, hcT⟩
          rw [hUcblk F.i3, mem_singleton, hUi3] at hTm; exact hTm)
        have hTU : T = U (c T) := by
          have hTm : T ∈ cblk c (c T) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          rw [hUcblk (c T), mem_singleton] at hTm; exact hTm
        have hmem : c T ∈ J4 := mem_filter.mpr ⟨mem_erase.mpr ⟨hcj, mem_univ _⟩, hTU ▸ (mem_filter.mp hT).2⟩
        rw [hemp] at hmem; exact notMem_empty _ hmem
      have h2 : T' = F.Tx := by
        by_contra hne
        have hcj : c T' ≠ F.i3 := fun hcT => hne (by
          have hTm : T' ∈ cblk c F.i3 := mem_filter.mpr ⟨mem_attach _ _, hcT⟩
          rw [hUcblk F.i3, mem_singleton, hUi3] at hTm; exact hTm)
        have hTU : T' = U (c T') := by
          have hTm : T' ∈ cblk c (c T') := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          rw [hUcblk (c T'), mem_singleton] at hTm; exact hTm
        have hmem : c T' ∈ J4 := mem_filter.mpr ⟨mem_erase.mpr ⟨hcj, mem_univ _⟩, hTU ▸ (mem_filter.mp hT').2⟩
        rw [hemp] at hmem; exact notMem_empty _ hmem
      exact h1.trans h2.symm
    omega
  obtain ⟨j0, hj0⟩ := hJ3_ne
  obtain ⟨k0, hk0⟩ := hJ4_ne
  have hJ4_le3 : J4.card ≤ 3 := by
    have h1 := hbound J3 J4 F.w3 F.w4 hJ3p hJ4p j0 hj0
    have h2 := QuadFrame.maxSize hL (U j0).1 (QuadCore.subset hM (mem_filter.mp (U j0).2).1)
    omega
  have hJ3_le3 : J3.card ≤ 3 := by
    have h1 := hbound J4 J3 F.w4 F.w3 hJ4p hJ3p k0 hk0
    have h2 := QuadFrame.maxSize hL (U k0).1 (QuadCore.subset hM (mem_filter.mp (U k0).2).1)
    omega
  have hJ3_eq3 : J3.card = 3 := by omega
  have hJ4_eq3 : J4.card = 3 := by omega
  have hq_all : ∀ j ∈ (univ : Finset I).erase F.i3, (U j).1.card = 4 := fun j hj => by
    have hle4 := QuadFrame.maxSize hL (U j).1 (QuadCore.subset hM (mem_filter.mp (U j).2).1)
    rcases hUhit j (mem_erase.mp hj).1 with h3 | h4
    · have h1 := hbound J3 J4 F.w3 F.w4 hJ3p hJ4p j (mem_filter.mpr ⟨hj, h3⟩); omega
    · have h1 := hbound J4 J3 F.w4 F.w3 hJ4p hJ3p j (mem_filter.mpr ⟨hj, h4⟩); omega
  have hUinj : Set.InjOn (fun j => (U j).1) ↑((univ : Finset I).erase F.i3) := fun j1 _ j2 _ heq =>
    (hUc j1).symm.trans (congrArg c (Subtype.ext heq) |>.trans (hUc j2))
  have hqsub : ((univ : Finset I).erase F.i3).image (fun j => (U j).1) ⊆ (Triples M).filter (fun T => T.card = 4) := by
    intro T hT; obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
    exact mem_filter.mpr ⟨(U j).2, hq_all j hj⟩
  have hq6 : 6 ≤ ((Triples M).filter (fun T => T.card = 4)).card := by
    have hc1 := card_le_card hqsub
    rw [card_image_of_injOn hUinj, card_erase_of_mem (mem_univ F.i3), card_univ, Fintype.card_fin] at hc1
    exact hc1
  have hbud := (suba2_lm_le_13 hL hM).2.1
  omega

private lemma suba2_used_Y_sum {L M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) :
    let Y := nb (remaining M A) x
    ∑ y ∈ Y, (ac A y + td M y) =
      18 +
      (Y.filter fun y => F.i0 ∈ used c A y).card +
      (Y.filter fun y => F.i1 ∈ used c A y).card +
      (Y.filter fun y => F.i2 ∈ used c A y).card +
      (Y.filter fun y => F.i3 ∈ used c A y).card := by
  intro Y
  let Ux : Finset I := {F.i0, F.i1, F.i2, F.i3}
  let F0 : Finset I := (univ : Finset I) \ Ux
  have hY6 : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hUx4 : Ux.card = 4 := by simp [Ux, F.hi01, F.hi02, F.hi03, F.hi12, F.hi13, F.hi23]
  have hF0_3 : F0.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hUx4]
  have hterm : ∀ y ∈ Y, ac A y + td M y = 3 + (used c A y ∩ Ux).card := fun y hy => by
    have huc := used_card hc hA y
    have hF0_sub : F0 ⊆ used c A y := fun f hf => suba2_full_Y hc hA hmin hacx htdx F hy (mem_sdiff.mp hf).2
    have hsplit : used c A y = F0 ∪ (used c A y ∩ Ux) := by
      ext j; simp only [mem_union, mem_inter, F0, mem_sdiff, mem_univ, true_and]
      constructor
      · intro hj; by_cases h : j ∈ Ux; exact Or.inr ⟨hj, h⟩; exact Or.inl h
      · rintro (hj | ⟨hj, _⟩); exact hF0_sub (mem_sdiff.mpr ⟨mem_univ j, hj⟩); exact hj
    have hdisj : Disjoint F0 (used c A y ∩ Ux) := by
      rw [disjoint_left]; intro j h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hc1 : (used c A y).card = 3 + (used c A y ∩ Ux).card := by
      conv_lhs => rw [hsplit]
      rw [card_union_of_disjoint hdisj, hF0_3]
    omega
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, smul_eq_mul, hY6]
  have hswap : ∑ y ∈ Y, (used c A y ∩ Ux).card = ∑ j ∈ Ux, (Y.filter fun y => j ∈ used c A y).card := by
    have h1 : ∀ y ∈ Y, (used c A y ∩ Ux).card = ∑ j ∈ Ux, if j ∈ used c A y then 1 else 0 := fun y _ => by
      rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, card_eq_sum_ones]
  rw [hswap]
  simp only [Ux, sum_insert, sum_singleton, mem_insert, mem_singleton,
    F.hi01, F.hi02, F.hi03, F.hi12, F.hi13, F.hi23, or_self, not_false_eq_true]
  omega

private lemma suba2_rY_sum {L M : S} {c : Paint M 7} {A : Assign}
    {x : V} (F : SubA2Frame L M c A x) :
    let E := remaining M A
    let Y := nb E x
    let W : B := {F.w0, F.w1, F.w2, F.w3, F.w4}
    let rY (w : V) : Nat := (E.filter fun e => w ∈ e ∧ (e ∩ Y).Nonempty).card
    let rYY : Nat := (E.filter fun e => e ⊆ Y).card
    ∑ y ∈ Y, (rdeg M A y - 1) = (∑ w ∈ W, rY w) + 2 * rYY := by
  intro E Y W rY rYY
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hdisjYW : Disjoint Y W := by
    rw [disjoint_left]; intro v hvY hvW
    exact (mem_sdiff.mp (by rw [F.hWeq]; exact hvW)).2 (mem_insert_of_mem hvY)
  have hpart : ∀ v : V, v = x ∨ v ∈ Y ∨ v ∈ W := fun v => by
    by_cases hvx : v = x; · exact Or.inl hvx
    · by_cases hvY : v ∈ Y; · exact Or.inr (Or.inl hvY)
      · exact Or.inr (Or.inr (by dsimp only [W]; rw [← F.hWeq]; exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩))
  have hterm : ∀ y ∈ Y, rdeg M A y - 1 = (E.filter fun e => x ∉ e ∧ y ∈ e).card := fun y hy => by
    have hxyE : ({x, y} : B) ∈ E := mem_nb.mp hy
    have hxy : x ≠ y := fun h => hxY (h ▸ hy)
    have heq : E.filter (fun e => x ∉ e ∧ y ∈ e) = (E.filter fun e => y ∈ e).erase {x, y} := by
      ext e; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨heE, hxe, hye⟩; exact ⟨fun h => hxe (h ▸ by simp), heE, hye⟩
      · rintro ⟨hne, heE, hye⟩
        refine ⟨heE, fun hxe => hne ?_, hye⟩
        have hsub : ({x, y} : B) ⊆ e := insert_subset hxe (singleton_subset_iff.mpr hye)
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hxy, pair2 (mem_sdiff.mp heE).1])).symm
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hxyE, by simp⟩)]; rfl
  have hlhs : ∑ y ∈ Y, (rdeg M A y - 1) =
      ∑ e ∈ E.filter (fun e => x ∉ e), (e ∩ Y).card := by
    rw [sum_congr rfl hterm]
    have h1 : ∀ y ∈ Y, (E.filter fun e => x ∉ e ∧ y ∈ e).card =
        ∑ e ∈ E.filter (fun e => x ∉ e), if y ∈ e then 1 else 0 := fun y _ => by
      rw [← sum_filter, card_eq_sum_ones]; congr 1; ext e; simp only [mem_filter]; tauto
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]
  have hrW : ∑ w ∈ W, rY w = ∑ e ∈ E.filter (fun e => x ∉ e), if (e ∩ Y).card = 1 then 1 else 0 := by
    have h1 : ∀ w ∈ W, rY w = ∑ e ∈ E.filter (fun e => x ∉ e), if w ∈ e ∧ (e ∩ Y).Nonempty then 1 else 0 := fun w hw => by
      dsimp only [rY]; rw [← sum_filter, card_eq_sum_ones]; congr 1; ext e; simp only [mem_filter]
      refine ⟨fun ⟨heE, hwe, hY⟩ => ⟨⟨heE, fun hxe => ?_⟩, hwe, hY⟩, fun ⟨⟨heE, _⟩, hwe, hY⟩ => ⟨heE, hwe, hY⟩⟩
      have hwx : w ≠ x := fun h => by
        rw [h] at hw; simp only [W, mem_insert, mem_singleton] at hw
        rcases hw with h0 | h1 | h2 | h3 | h4
        · exact F.hw0x h0.symm
        · exact F.hw1x h1.symm
        · exact F.hw2x h2.symm
        · exact F.hw3x h3.symm
        · exact F.hw4x h4.symm
      have hsub : ({x, w} : B) ⊆ e := insert_subset hxe (singleton_subset_iff.mpr hwe)
      have heq : ({x, w} : B) = e := eq_of_subset_of_card_le hsub (by rw [card_pair hwx.symm, pair2 (mem_sdiff.mp heE).1])
      exact disjoint_left.mp hdisjYW (mem_nb.mpr (heq.symm ▸ heE)) hw
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨heE, hxe⟩ := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp heE).1)
    have hux : u ≠ x := fun h => hxe (h ▸ by simp)
    have hvx : v ≠ x := fun h => hxe (h ▸ by simp)
    have huYW : u ∈ Y ∨ u ∈ W := (hpart u).resolve_left hux
    have hvYW : v ∈ Y ∨ v ∈ W := (hpart v).resolve_left hvx
    rcases huYW with huY | huW <;> rcases hvYW with hvY | hvW
    · have huW : u ∉ W := disjoint_left.mp hdisjYW huY
      have hvW : v ∉ W := disjoint_left.mp hdisjYW hvY
      have hcard : (({u, v} : B) ∩ Y).card = 2 := by
        rw [show ({u, v} : B) ∩ Y = {u, v} by ext z; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h.elim (· ▸ huY) (· ▸ hvY)⟩⟩, card_pair huv]
      rw [hcard]; simp only [show (2 = 1) = False by decide, ite_false]
      exact sum_eq_zero fun w hw => by
        rw [if_neg]; intro ⟨hwuv, _⟩
        rcases (show w = u ∨ w = v by simpa using hwuv) with rfl | rfl; exact huW hw; exact hvW hw
    · have hvY : v ∉ Y := disjoint_right.mp hdisjYW hvW
      have huW : u ∉ W := disjoint_left.mp hdisjYW huY
      have hcard : (({u, v} : B) ∩ Y).card = 1 := by
        rw [show ({u, v} : B) ∩ Y = {u} by ext z; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨by rintro ⟨rfl|rfl, h⟩; rfl; exact (hvY h).elim, by rintro rfl; exact ⟨Or.inl rfl, huY⟩⟩, card_singleton]
      rw [hcard]; simp only [ite_true]
      rw [← sum_filter, show (W.filter fun w => w ∈ ({u, v} : B) ∧ (({u, v} : B) ∩ Y).Nonempty) = {v} by
        ext w; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl, _⟩; exact (huW hw).elim; rfl
        · rintro rfl; exact ⟨hvW, Or.inr rfl, ⟨u, mem_inter.mpr ⟨by simp, huY⟩⟩⟩, sum_singleton]
    · have huY : u ∉ Y := disjoint_right.mp hdisjYW huW
      have hvW : v ∉ W := disjoint_left.mp hdisjYW hvY
      have hcard : (({u, v} : B) ∩ Y).card = 1 := by
        rw [show ({u, v} : B) ∩ Y = {v} by ext z; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨by rintro ⟨rfl|rfl, h⟩; exact (huY h).elim; rfl, by rintro rfl; exact ⟨Or.inr rfl, hvY⟩⟩, card_singleton]
      rw [hcard]; simp only [ite_true]
      rw [← sum_filter, show (W.filter fun w => w ∈ ({u, v} : B) ∧ (({u, v} : B) ∩ Y).Nonempty) = {u} by
        ext w; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl, _⟩; rfl; exact (hvW hw).elim
        · rintro rfl; exact ⟨huW, Or.inl rfl, ⟨v, mem_inter.mpr ⟨by simp, hvY⟩⟩⟩, sum_singleton]
    · have huY : u ∉ Y := disjoint_right.mp hdisjYW huW
      have hvY : v ∉ Y := disjoint_right.mp hdisjYW hvW
      have hne : ¬(({u, v} : B) ∩ Y).Nonempty := fun ⟨z, hz⟩ => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hz
        rcases (show z = u ∨ z = v by simpa using h1) with rfl | rfl; exact huY h2; exact hvY h2
      have hcard : (({u, v} : B) ∩ Y).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
      rw [hcard]; simp only [show (0 = 1) = False by decide, ite_false]
      exact sum_eq_zero fun w _ => by rw [if_neg]; exact fun h => hne h.2
  have hrYY_eq : 2 * rYY = ∑ e ∈ E.filter (fun e => x ∉ e), if (e ∩ Y).card = 2 then 2 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have hfeq : E.filter (fun e => e ⊆ Y) = (E.filter fun e => x ∉ e).filter fun e => (e ∩ Y).card = 2 := by
      ext e; simp only [mem_filter]
      constructor
      · intro ⟨heE, hsub⟩
        have hxe : x ∉ e := fun h => hxY (hsub h)
        have h2 : (e ∩ Y).card = 2 := by rw [inter_eq_left.mpr hsub, pair2 (mem_sdiff.mp heE).1]
        exact ⟨⟨heE, hxe⟩, h2⟩
      · intro ⟨⟨heE, _⟩, h2⟩
        have he2 : e.card = 2 := pair2 (mem_sdiff.mp heE).1
        have heq : e ∩ Y = e := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact ⟨heE, heq ▸ inter_subset_right⟩
    dsimp only [rYY]; rw [hfeq]
  rw [hlhs, hrW, hrYY_eq, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hle : (e ∩ Y).card ≤ 2 := (card_le_card inter_subset_left).trans (Nat.le_of_eq (pair2 (mem_sdiff.mp (mem_filter.mp he).1).1))
  split_ifs <;> omega

private lemma suba2_block_le1_W34 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} {x : V} (F : SubA2Frame L M c A x)
    {b : B} (hbM : b ∈ M) (hxb : x ∉ b) :
    (b ∩ ({F.w3, F.w4} : B)).card ≤ 1 := by
  have hne : b ≠ F.Tx.1 := fun h => hxb (h ▸ by rw [F.hTx_eq]; simp)
  have hlin := QuadFrame.linear hL b (QuadCore.subset hM hbM) F.Tx.1
    (QuadCore.subset hM (mem_filter.mp F.Tx.2).1) hne
  have hsub : b ∩ ({F.w3, F.w4} : B) ⊆ b ∩ F.Tx.1 := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨h1, by rw [F.hTx_eq]; rcases (show v = F.w3 ∨ v = F.w4 by simpa using h2) with rfl | rfl <;> simp⟩
  exact (card_le_card hsub).trans hlin

private lemma suba2_block_card_split {L M : S} {c : Paint M 7} {A : Assign} {x : V}
    (F : SubA2Frame L M c A x) {b : B} (hxb : x ∉ b) :
    let W012 : B := {F.w0, F.w1, F.w2}
    let W34 : B := {F.w3, F.w4}
    let Y := nb (remaining M A) x
    b.card = (b ∩ W012).card + (b ∩ W34).card + (b ∩ Y).card := by
  intro W012 W34 Y
  have hdisjYW : Disjoint Y (W012 ∪ W34) := by
    rw [disjoint_left]; intro v hvY hvW
    have hvW' : v ∈ ({F.w0, F.w1, F.w2, F.w3, F.w4} : B) := by
      simp only [W012, W34, mem_union, mem_insert, mem_singleton] at hvW ⊢; tauto
    exact (mem_sdiff.mp (by rw [F.hWeq]; exact hvW')).2 (mem_insert_of_mem hvY)
  have hdisj012_34 : Disjoint W012 W34 := by
    rw [disjoint_left]; intro v h1 h2
    simp only [W012, W34, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
    · exact F.hw03 h
    · exact F.hw04 h
    · exact F.hw13 h
    · exact F.hw14 h
    · exact F.hw23 h
    · exact F.hw24 h
  have hcov : b = (b ∩ W012) ∪ (b ∩ W34) ∪ (b ∩ Y) := by
    ext v; simp only [mem_union, mem_inter]
    constructor
    · intro hv
      have hvx : v ≠ x := fun h => hxb (h ▸ hv)
      by_cases hvY : v ∈ Y
      · exact Or.inr ⟨hv, hvY⟩
      · have hvW : v ∈ ({F.w0, F.w1, F.w2, F.w3, F.w4} : B) := by
          rw [← F.hWeq]; exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩
        simp only [mem_insert, mem_singleton] at hvW
        rcases hvW with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨hv, by simp [W012]⟩)
        · exact Or.inl (Or.inl ⟨hv, by simp [W012]⟩)
        · exact Or.inl (Or.inl ⟨hv, by simp [W012]⟩)
        · exact Or.inl (Or.inr ⟨hv, by simp [W34]⟩)
        · exact Or.inl (Or.inr ⟨hv, by simp [W34]⟩)
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hd1 : Disjoint (b ∩ W012) (b ∩ W34) := Disjoint.mono inter_subset_right inter_subset_right hdisj012_34
  have hd2 : Disjoint ((b ∩ W012) ∪ (b ∩ W34)) (b ∩ Y) := by
    rw [disjoint_left]; intro v h1 h2
    have h1' : v ∈ W012 ∪ W34 := by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_inter.mp h).2; exact mem_union_right _ (mem_inter.mp h).2
    exact disjoint_left.mp hdisjYW (mem_inter.mp h2).2 h1'
  conv_lhs => rw [hcov]
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]

private lemma suba2_pairs_summary {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A) {x : V} (F : SubA2Frame L M c A x)
    (Ps : Finset Entry) (hPsA : Ps ⊆ A) (hPsx : ∀ p ∈ Ps, x ∉ p.1) :
    let W012 : B := {F.w0, F.w1, F.w2}
    let W34 : B := {F.w3, F.w4}
    let Y := nb (remaining M A) x
    let p012 := (Ps.filter fun p => (p.1 ∩ W012).card = 2).card
    let pCr  := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card
    let py1  := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card
    let py3  := (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card
    let pyy  := (Ps.filter fun p => (p.1 ∩ Y).card = 2).card
    (∑ p ∈ Ps, (p.1 ∩ W012).card = 2 * p012 + pCr + py1) ∧
    (∑ p ∈ Ps, (p.1 ∩ W34).card = pCr + py3) ∧
    (∑ p ∈ Ps, (p.1 ∩ Y).card = py1 + py3 + 2 * pyy) ∧
    (∑ p ∈ Ps, c2 (p.1 ∩ W012).card = p012) ∧
    (∑ p ∈ Ps, (p.1 ∩ W012).card * (p.1 ∩ W34).card = pCr) ∧
    (∑ p ∈ Ps, c2 (p.1 ∩ Y).card = pyy) ∧
    (∑ p ∈ Ps, (p.1 ∩ W012).card * (p.1 ∩ Y).card = py1) ∧
    (∑ p ∈ Ps, (p.1 ∩ W34).card * (p.1 ∩ Y).card = py3) := by
  intro W012 W34 Y p012 pCr py1 py3 pyy
  have hspec : ∀ p ∈ Ps,
      (p.1 ∩ W012).card + (p.1 ∩ W34).card + (p.1 ∩ Y).card = 2 ∧
      (p.1 ∩ W34).card ≤ 1 := fun p hp => by
    have hpP : p.1 ∈ Pairs M := (hA.1 p (hPsA hp)).1
    have h2 : p.1.card = 2 := pair2 hpP
    have hsp : p.1.card = (p.1 ∩ W012).card + (p.1 ∩ W34).card + (p.1 ∩ Y).card := suba2_block_card_split F (hPsx p hp)
    have hle1 : (p.1 ∩ W34).card ≤ 1 := suba2_block_le1_W34 hL hM F (mem_filter.mp hpP).1 (hPsx p hp)
    exact ⟨by omega, hle1⟩
  have hsum_ite : ∀ (q : Entry → Prop) [DecidablePred q] (k : Nat),
      k * (Ps.filter q).card = ∑ p ∈ Ps, if q p then k else 0 := fun q _ k => by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have h1 : ∑ p ∈ Ps, (p.1 ∩ W012).card = 2 * p012 + pCr + py1 := by
    dsimp only [p012, pCr, py1]
    rw [hsum_ite _ 2, ← one_mul (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card,
        hsum_ite _ 1, ← one_mul (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card,
        hsum_ite _ 1, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, hl⟩ := hspec p hp; split_ifs <;> omega
  have h2 : ∑ p ∈ Ps, (p.1 ∩ W34).card = pCr + py3 := by
    dsimp only [pCr, py3]
    rw [← one_mul (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card, hsum_ite _ 1,
        ← one_mul (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card, hsum_ite _ 1,
        ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, hl⟩ := hspec p hp; split_ifs <;> omega
  have h3 : ∑ p ∈ Ps, (p.1 ∩ Y).card = py1 + py3 + 2 * pyy := by
    dsimp only [py1, py3, pyy]
    rw [← one_mul (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card, hsum_ite _ 1,
        ← one_mul (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card, hsum_ite _ 1,
        hsum_ite _ 2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, hl⟩ := hspec p hp; split_ifs <;> omega
  have h4 : ∑ p ∈ Ps, c2 (p.1 ∩ W012).card = p012 := by
    dsimp only [p012]; rw [← one_mul (Ps.filter _).card, hsum_ite _ 1]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, _⟩ := hspec p hp; unfold c2
    have hle : (p.1 ∩ W012).card ≤ 2 := by omega
    interval_cases (p.1 ∩ W012).card <;> simp
  have h5 : ∑ p ∈ Ps, (p.1 ∩ W012).card * (p.1 ∩ W34).card = pCr := by
    dsimp only [pCr]; rw [← one_mul (Ps.filter _).card, hsum_ite _ 1]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, hl⟩ := hspec p hp
    have hle : (p.1 ∩ W012).card ≤ 2 := by omega
    interval_cases (p.1 ∩ W012).card <;> interval_cases (p.1 ∩ W34).card <;> simp_all <;> omega
  have h6 : ∑ p ∈ Ps, c2 (p.1 ∩ Y).card = pyy := by
    dsimp only [pyy]; rw [← one_mul (Ps.filter _).card, hsum_ite _ 1]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, _⟩ := hspec p hp; unfold c2
    have hle : (p.1 ∩ Y).card ≤ 2 := by omega
    interval_cases (p.1 ∩ Y).card <;> simp
  have h7 : ∑ p ∈ Ps, (p.1 ∩ W012).card * (p.1 ∩ Y).card = py1 := by
    dsimp only [py1]; rw [← one_mul (Ps.filter _).card, hsum_ite _ 1]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, _⟩ := hspec p hp
    have hle1 : (p.1 ∩ W012).card ≤ 2 := by omega
    have hle2 : (p.1 ∩ Y).card ≤ 2 := by omega
    interval_cases (p.1 ∩ W012).card <;> interval_cases (p.1 ∩ Y).card <;> simp_all <;> omega
  have h8 : ∑ p ∈ Ps, (p.1 ∩ W34).card * (p.1 ∩ Y).card = py3 := by
    dsimp only [py3]; rw [← one_mul (Ps.filter _).card, hsum_ite _ 1]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs, hl⟩ := hspec p hp
    have hle2 : (p.1 ∩ Y).card ≤ 2 := by omega
    interval_cases (p.1 ∩ W34).card <;> interval_cases (p.1 ∩ Y).card <;> simp_all <;> omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma suba2_color_cover_card {M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (j : I)
    (Ts : Finset ↑(Triples M)) (hTs : ∀ T ∈ Ts, c T = j)
    (Ps : Finset Entry) (hPs : ∀ p ∈ Ps, p ∈ A ∧ p.2 = j) (U : Finset V) :
    (Ts.biUnion (fun T => T.1 ∩ U) ∪ Ps.biUnion (fun p => p.1 ∩ U)).card =
      (∑ T ∈ Ts, (T.1 ∩ U).card) + (∑ p ∈ Ps, (p.1 ∩ U).card) := by
  have hdTT : Set.PairwiseDisjoint (Ts : Set ↑(Triples M)) (fun T => T.1 ∩ U) := fun T1 h1 T2 h2 hne => by
    change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
    exact hc T1 T2 hne ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv1).1, (mem_inter.mp hv2).1⟩⟩
      ((hTs T1 h1).trans (hTs T2 h2).symm)
  have hdPP : Set.PairwiseDisjoint (Ps : Set Entry) (fun p => p.1 ∩ U) := fun p1 h1 p2 h2 hne => by
    change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
    have hdisj := (hA.2 p1 (hPs p1 h1).1 p2 (hPs p2 h2).1 hne).2 ((hPs p1 h1).2.trans (hPs p2 h2).2.symm)
    exact disjoint_left.mp hdisj (mem_inter.mp hv1).1 (mem_inter.mp hv2).1
  have hdTP : Disjoint (Ts.biUnion (fun T => T.1 ∩ U)) (Ps.biUnion (fun p => p.1 ∩ U)) := by
    rw [disjoint_left]; intro v hvT hvP
    obtain ⟨T, hTm, hvT'⟩ := mem_biUnion.mp hvT
    obtain ⟨p, hPm, hvP'⟩ := mem_biUnion.mp hvP
    have hdisj := (hA.1 p (hPs p hPm).1).2 T ((hTs T hTm).trans (hPs p hPm).2.symm)
    exact disjoint_left.mp hdisj (mem_inter.mp hvT').1 (mem_inter.mp hvP').1
  rw [card_union_of_disjoint hdTP, card_biUnion hdTT, card_biUnion hdPP]

end SubA2Setup

/- === SubA2BridgeExtra === -/

/- Extra graph-to-Nat bridge lemmas for SubA2 Farkas proofs (hb0 recoloring, Y-swap, K6 triple/quad packing). -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1

/-- Recoloring `{w, u}` from `f ∈ F` to `col ∉ used(w)` contradicts `hb0` if `col ∉ used(u)`. -/
private lemma suba2_hb0_pair_cov {L M : S} {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hb0 : ∀ (D : Assign), Valid c D → (∀ E, Valid c E → phi M D ≤ phi M E) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
      ∀ f : I, f ∉ used c D v → f ∈ used c D w)
    {x w u : V} {iw f col : I}
    (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (hxw : x ≠ w) (hxu : x ≠ u) (hwu : w ≠ u)
    (hpw : (({x, w} : B), iw) ∈ A)
    (hpu : (({w, u} : B), f) ∈ A)
    (hfx : f ∉ used c A x) (hcw : col ∉ used c A w) :
    col ∈ used c A u := by
  by_contra hcu
  have hcolf : col ≠ f := fun h => hcw (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hpu, by simp, rfl⟩))
  let D : Assign := insert (({w, u} : B), col) (A.erase (({w, u} : B), f))
  have hnot_mem : (({w, u} : B), col) ∉ A.erase (({w, u} : B), f) := fun h =>
    hcw (mem_union_right _ (mem_pc.mpr ⟨_, (mem_erase.mp h).2, by simp, rfl⟩))
  have hD : Valid c D := by
    refine ⟨fun p hp => ?_, fun p1 hp1 p2 hp2 hne => ?_⟩
    · rcases mem_insert.mp hp with rfl | hp'
      · refine ⟨(hA.1 _ hpu).1, fun T hTc => ?_⟩
        rw [disjoint_left]; intro v hvT hv
        rcases (show v = w ∨ v = u by simpa using hv) with rfl | rfl
        · exact hcw (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
        · exact hcu (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
      · exact hA.1 p (mem_erase.mp hp').2
    · rcases mem_insert.mp hp1 with rfl | hp1' <;> rcases mem_insert.mp hp2 with rfl | hp2'
      · exact (hne rfl).elim
      · have hp2A := (mem_erase.mp hp2').2
        refine ⟨fun heq => (mem_erase.mp hp2').1 ?_, fun hc => ?_⟩
        · by_contra hne2
          exact (hA.2 p2 hp2A _ hpu hne2).1 heq.symm
        · rw [disjoint_left]; intro v hv1 hv2
          rcases (show v = w ∨ v = u by simpa using hv1) with rfl | rfl
          · exact hcw (mem_union_right _ (mem_pc.mpr ⟨p2, hp2A, hv2, hc.symm⟩))
          · exact hcu (mem_union_right _ (mem_pc.mpr ⟨p2, hp2A, hv2, hc.symm⟩))
      · have hp1A := (mem_erase.mp hp1').2
        refine ⟨fun heq => (mem_erase.mp hp1').1 ?_, fun hc => ?_⟩
        · by_contra hne1
          exact (hA.2 p1 hp1A _ hpu hne1).1 heq
        · rw [disjoint_left]; intro v hv1 hv2
          rcases (show v = w ∨ v = u by simpa using hv2) with rfl | rfl
          · exact hcw (mem_union_right _ (mem_pc.mpr ⟨p1, hp1A, hv1, hc⟩))
          · exact hcu (mem_union_right _ (mem_pc.mpr ⟨p1, hp1A, hv1, hc⟩))
      · exact hA.2 p1 (mem_erase.mp hp1').2 p2 (mem_erase.mp hp2').2 hne
  have himg : D.image Prod.fst = A.image Prod.fst := by
    ext e; simp only [D, mem_image, mem_insert, mem_erase]
    constructor
    · rintro ⟨p, rfl | ⟨_, hpA⟩, rfl⟩
      · exact ⟨_, hpu, rfl⟩
      · exact ⟨p, hpA, rfl⟩
    · rintro ⟨p, hpA, rfl⟩
      by_cases hpe : p = (({w, u} : B), f)
      · exact ⟨(({w, u} : B), col), Or.inl rfl, by simp [hpe]⟩
      · exact ⟨p, Or.inr ⟨hpe, hpA⟩, rfl⟩
  have hrem : remaining M D = remaining M A := by simp only [remaining, himg]
  have hrdeg : ∀ v, rdeg M D v = rdeg M A v := fun v => by simp only [rdeg, hrem]
  have hphi : phi M D = phi M A := by simp only [phi, hrdeg]
  have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hphi.symm ▸ hmin E hE
  have hrxD : rdeg M D x = 6 := by rw [hrdeg, hrx]
  have hx_not_wu : x ∉ ({w, u} : B) := by simp [hxw, hxu]
  have hacxD : ac D x = 3 := by
    have h1 := insert_card_inc hnot_mem x
    rw [if_neg hx_not_wu] at h1
    have h2 := erase_card_inc hpu x
    rw [if_neg hx_not_wu] at h2
    dsimp only [D]; omega
  have hpwD : (({x, w} : B), iw) ∈ D := by
    refine mem_insert_of_mem (mem_erase.mpr ⟨fun heq => ?_, hpw⟩)
    have h1 : ({x, w} : B) = ({w, u} : B) := congrArg Prod.fst heq
    have hx_in : x ∈ ({w, u} : B) := h1 ▸ by simp
    exact hx_not_wu hx_in
  have hfxD : f ∉ used c D x := by
    intro h; rcases mem_union.mp h with ht | hp
    · exact hfx (mem_union_left _ ht)
    · obtain ⟨q, hqD, hxq, hqc⟩ := mem_pc.mp hp
      rcases mem_insert.mp hqD with rfl | hqA'
      · exact hx_not_wu hxq
      · exact hfx (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqA').2, hxq, hqc⟩))
  have hfwD := hb0 D hD hminD x hrxD hacxD htdx _ hpwD (by simp) w (by simp) hxw.symm f hfxD
  rcases mem_union.mp hfwD with ht | hp
  · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 _ hpu).2 T hTc) hwT (by simp)
  · obtain ⟨q, hqD, hwq, hqc⟩ := mem_pc.mp hp
    rcases mem_insert.mp hqD with rfl | hqA'
    · exact hcolf hqc
    · exact disjoint_left.mp ((hA.2 q (mem_erase.mp hqA').2 _ hpu (mem_erase.mp hqA').1).2 hqc) hwq (by simp)

/-- Swapping `({x, w}, iw)` to `({x, y}, iw)` proves `rdeg y ≤ min 6 (rdeg w + 1)` when `iw ∉ used y`. -/
private lemma suba2_y_swap_rdeg {M : S} {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hr6 : ∀ v, rdeg M A v ≤ 6)
    {x w y : V} {iw : I} (hxw : x ≠ w) (hxy : x ≠ y) (hwy : w ≠ y)
    (hpw : (({x, w} : B), iw) ∈ A) (hxyR : ({x, y} : B) ∈ remaining M A)
    (hiwy : iw ∉ used c A y) :
    rdeg M A y ≤ min 6 (rdeg M A w + 1) := by
  have hle6 : rdeg M A y ≤ 6 := hr6 y
  suffices h : rdeg M A y ≤ rdeg M A w + 1 by omega
  let D : Assign := insert (({x, y} : B), iw) (A.erase (({x, w} : B), iw))
  have hD : Valid c D := by
    refine ⟨fun p hp => ?_, fun p1 hp1 p2 hp2 hne => ?_⟩
    · rcases mem_insert.mp hp with rfl | hp'
      · refine ⟨(mem_sdiff.mp hxyR).1, fun T hTc => ?_⟩
        rw [disjoint_left]; intro v hvT hv
        rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
        · exact disjoint_left.mp ((hA.1 _ hpw).2 T hTc) hvT (by simp)
        · exact hiwy (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
      · exact hA.1 p (mem_erase.mp hp').2
    · rcases mem_insert.mp hp1 with rfl | hp1' <;> rcases mem_insert.mp hp2 with rfl | hp2'
      · exact (hne rfl).elim
      · have hp2A := (mem_erase.mp hp2').2
        refine ⟨fun heq => (mem_sdiff.mp hxyR).2 (mem_image.mpr ⟨p2, hp2A, heq.symm⟩), fun hc => ?_⟩
        rw [disjoint_left]; intro v hv1 hv2
        rcases (show v = x ∨ v = y by simpa using hv1) with rfl | rfl
        · exact disjoint_left.mp ((hA.2 _ hpw p2 hp2A (Ne.symm (mem_erase.mp hp2').1)).2 hc) (by simp) hv2
        · exact hiwy (mem_union_right _ (mem_pc.mpr ⟨p2, hp2A, hv2, hc.symm⟩))
      · have hp1A := (mem_erase.mp hp1').2
        refine ⟨fun heq => (mem_sdiff.mp hxyR).2 (mem_image.mpr ⟨p1, hp1A, heq⟩), fun hc => ?_⟩
        rw [disjoint_left]; intro v hv1 hv2
        rcases (show v = x ∨ v = y by simpa using hv2) with rfl | rfl
        · exact disjoint_left.mp ((hA.2 p1 hp1A _ hpw (mem_erase.mp hp1').1).2 hc) hv1 (by simp)
        · exact hiwy (mem_union_right _ (mem_pc.mpr ⟨p1, hp1A, hv1, hc⟩))
      · exact hA.2 p1 (mem_erase.mp hp1').2 p2 (mem_erase.mp hp2').2 hne
  have hremD := mem_remaining_swap hA hpw hxyR
  have hnot : ({x, w} : B) ∉ (remaining M A).erase ({x, y} : B) := fun h =>
    (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_image.mpr ⟨_, hpw, rfl⟩)
  have hr_step : ∀ v : V, rdeg M D v =
      (if v ∈ ({x, w} : B) then 1 else 0) + (((remaining M A).filter (v ∈ ·)).card - if v ∈ ({x, y} : B) then 1 else 0) := fun v => by
    change ((remaining M D).filter (v ∈ ·)).card = _
    rw [hremD, filter_insert]
    have her : ((remaining M A).erase ({x, y} : B)).filter (v ∈ ·) = ((remaining M A).filter (v ∈ ·)).erase ({x, y} : B) := by
      ext e; simp only [mem_filter, mem_erase]; tauto
    rw [her]
    have h1 : (((remaining M A).filter (v ∈ ·)).erase ({x, y} : B)).card =
        ((remaining M A).filter (v ∈ ·)).card - if v ∈ ({x, y} : B) then 1 else 0 := by
      by_cases hvy : v ∈ ({x, y} : B)
      · rw [if_pos hvy, card_erase_of_mem (mem_filter.mpr ⟨hxyR, hvy⟩)]
      · rw [if_neg hvy, erase_eq_of_notMem (s := (remaining M A).filter (v ∈ ·)) (a := ({x, y} : B)) (fun h => hvy (mem_filter.mp h).2), Nat.sub_zero]
    by_cases hvw : v ∈ ({x, w} : B)
    · rw [if_pos hvw, if_pos hvw, card_insert_of_notMem (fun h => hnot (by rw [← her] at h; exact (mem_filter.mp h).1)), h1]; omega
    · rw [if_neg hvw, if_neg hvw, h1, zero_add]
  have hrw : rdeg M D w = rdeg M A w + 1 := by
    have h := hr_step w; have hw_not_xy : w ∉ ({x, y} : B) := by simp [hxw.symm, hwy]
    rw [if_pos (by simp), if_neg hw_not_xy] at h; dsimp only [rdeg, PairDegree] at h ⊢; omega
  have hry_pos : 1 ≤ rdeg M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨hxyR, by simp⟩⟩
  have hry : rdeg M D y = rdeg M A y - 1 := by
    have h := hr_step y; have hy_not_xw : y ∉ ({x, w} : B) := by simp [hxy.symm, hwy.symm]
    rw [if_neg hy_not_xw, if_pos (by simp)] at h; dsimp only [rdeg, PairDegree] at h ⊢; omega
  have hro : ∀ v : V, v ≠ w → v ≠ y → rdeg M D v = rdeg M A v := fun v hvw hvy => by
    have h := hr_step v
    by_cases hvx : v = x
    · subst hvx; rw [if_pos (by simp), if_pos (by simp)] at h
      have hpos : 1 ≤ ((remaining M A).filter (v ∈ ·)).card := card_pos.mpr ⟨{v, y}, mem_filter.mpr ⟨hxyR, by simp⟩⟩
      dsimp only [rdeg, PairDegree] at h ⊢; omega
    · rw [if_neg (by simp [hvx, hvw]), if_neg (by simp [hvx, hvy])] at h; dsimp only [rdeg, PairDegree] at h ⊢; omega
  have hphi_le := hmin D hD
  have hphi_eq := phi_swap_eq hwy hro
  rw [hrw, hry] at hphi_eq
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hry_pos
  have hk' : rdeg M A y = k + 1 := by omega
  rw [hk', Nat.add_sub_cancel] at hphi_eq
  rw [hk']
  nlinarith

/-- K6 triple/quad packing bound (`UB_K6`): on any 6-vertex set `Y`, `∑ j, k6_wt j ≤ 4`. -/
private lemma suba2_k6_wt_bound {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {Y : B} (hY : Y.card = 6) :
    let ny4 : I → ℕ := fun j => ((cblk c j).filter fun T => (T.1 ∩ Y).card = 4).card
    let ny3 : I → ℕ := fun j => ((cblk c j).filter fun T => (T.1 ∩ Y).card = 3).card
    let k6wt : I → ℕ := fun j => if ny4 j = 1 then 3 else if 2 ≤ ny3 j then 4 else ny3 j
    (∀ j, ny4 j ≤ 1 ∧ ¬(ny4 j = 1 ∧ 1 ≤ ny3 j) ∧ ny3 j ≤ 2) ∧
    (∑ j : I, k6wt j ≤ 4) := by
  intro ny4 ny3 k6wt
  have hlinY : ∀ a ∈ Triples M, ∀ b ∈ Triples M, a ≠ b → ((a ∩ Y) ∩ (b ∩ Y)).card ≤ 1 := fun a ha b hb hab => by
    have hle : ((a ∩ Y) ∩ (b ∩ Y)).card ≤ (a ∩ b).card :=
      card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩
    exact hle.trans (QuadFrame.linear hL a (QuadCore.subset hM (mem_filter.mp ha).1) b (QuadCore.subset hM (mem_filter.mp hb).1) hab)
  have hper_j : ∀ j : I, 4 * ny4 j + 3 * ny3 j ≤ 6 := fun j => by
    let S4 := (cblk c j).filter fun T => (T.1 ∩ Y).card = 4
    let S3 := (cblk c j).filter fun T => (T.1 ∩ Y).card = 3
    have hdisj : Disjoint S4 S3 := by
      rw [disjoint_left]; intro T h4 h3
      have c4 := (mem_filter.mp h4).2; have c3 := (mem_filter.mp h3).2; omega
    have hpd : Set.PairwiseDisjoint ((S4 ∪ S3 : Finset ↑(Triples M)) : Set ↑(Triples M)) (fun T => T.1 ∩ Y) := by
      intro a ha b hb hab
      change Disjoint _ _; rw [disjoint_left]; intro v hva hvb
      have hca : c a = j := by
        rcases mem_union.mp ha with h | h <;> exact (mem_filter.mp (mem_filter.mp h).1).2
      have hcb : c b = j := by
        rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp (mem_filter.mp h).1).2
      exact hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp hva).1, (mem_inter.mp hvb).1⟩⟩ (hca.trans hcb.symm)
    have hsub : (S4 ∪ S3).biUnion (fun T => T.1 ∩ Y) ⊆ Y := by
      intro v hv; obtain ⟨T, _, hvT⟩ := mem_biUnion.mp hv; exact (mem_inter.mp hvT).2
    have hle := card_le_card hsub
    rw [hY, card_biUnion hpd, sum_union hdisj] at hle
    have hs4 : ∑ T ∈ S4, (T.1 ∩ Y).card = 4 * ny4 j := by
      rw [sum_congr rfl fun T hT => (mem_filter.mp hT).2, sum_const, smul_eq_mul, mul_comm]
    have hs3 : ∑ T ∈ S3, (T.1 ∩ Y).card = 3 * ny3 j := by
      rw [sum_congr rfl fun T hT => (mem_filter.mp hT).2, sum_const, smul_eq_mul, mul_comm]
    omega
  have hbounds : ∀ j, ny4 j ≤ 1 ∧ ¬(ny4 j = 1 ∧ 1 ≤ ny3 j) ∧ ny3 j ≤ 2 := fun j => by
    have h := hper_j j; exact ⟨by omega, by omega, by omega⟩
  refine ⟨hbounds, ?_⟩
  let Q4 := (Triples M).filter fun T => (T ∩ Y).card = 4
  let T3 := (Triples M).filter fun T => (T ∩ Y).card = 3
  have hsum4 : ∑ j : I, ny4 j = Q4.card := by
    have hpart : (univ : Finset I).biUnion (fun j => ((cblk c j).filter fun T => (T.1 ∩ Y).card = 4).image Subtype.val) = Q4 := by
      ext T; simp only [Q4, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, cblk, mem_attach]
      constructor
      · rintro ⟨j, ⟨T', ⟨_, h4⟩, rfl⟩⟩; exact ⟨mem_filter.mp T'.2, h4⟩
      · rintro ⟨hT, h4⟩; exact ⟨c ⟨T, mem_filter.mpr hT⟩, ⟨⟨T, mem_filter.mpr hT⟩, ⟨rfl, h4⟩, rfl⟩⟩
    rw [← hpart, card_biUnion]
    · refine sum_congr rfl fun j _ => (card_image_of_injective _ Subtype.val_injective).symm
    · intro j1 _ j2 _ hne; change Disjoint _ _; rw [disjoint_left]; intro T h1 h2
      obtain ⟨T1, hT1, rfl⟩ := mem_image.mp h1; obtain ⟨T2, hT2, heq⟩ := mem_image.mp h2
      have hTeq : T1 = T2 := Subtype.ext heq.symm
      exact hne ((mem_filter.mp (mem_filter.mp hT1).1).2.symm.trans (hTeq ▸ (mem_filter.mp (mem_filter.mp hT2).1).2))
  have hsum3 : ∑ j : I, ny3 j = T3.card := by
    have hpart : (univ : Finset I).biUnion (fun j => ((cblk c j).filter fun T => (T.1 ∩ Y).card = 3).image Subtype.val) = T3 := by
      ext T; simp only [T3, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, cblk, mem_attach]
      constructor
      · rintro ⟨j, ⟨T', ⟨_, h3⟩, rfl⟩⟩; exact ⟨mem_filter.mp T'.2, h3⟩
      · rintro ⟨hT, h3⟩; exact ⟨c ⟨T, mem_filter.mpr hT⟩, ⟨⟨T, mem_filter.mpr hT⟩, ⟨rfl, h3⟩, rfl⟩⟩
    rw [← hpart, card_biUnion]
    · refine sum_congr rfl fun j _ => (card_image_of_injective _ Subtype.val_injective).symm
    · intro j1 _ j2 _ hne; change Disjoint _ _; rw [disjoint_left]; intro T h1 h2
      obtain ⟨T1, hT1, rfl⟩ := mem_image.mp h1; obtain ⟨T2, hT2, heq⟩ := mem_image.mp h2
      have hTeq : T1 = T2 := Subtype.ext heq.symm
      exact hne ((mem_filter.mp (mem_filter.mp hT1).1).2.symm.trans (hTeq ▸ (mem_filter.mp (mem_filter.mp hT2).1).2))
  by_cases hQ : Q4.Nonempty
  · obtain ⟨q, hq⟩ := hQ
    have hqT := (mem_filter.mp hq).1; have hq4 := (mem_filter.mp hq).2
    have hQ1 : Q4.card = 1 := by
      rw [card_eq_one]; refine ⟨q, ?_⟩; ext b; simp only [mem_singleton]
      refine ⟨fun hb => ?_, fun h => h ▸ hq⟩
      by_contra hne
      have hbT := (mem_filter.mp hb).1; have hb4 := (mem_filter.mp hb).2
      have hle1 := hlinY b hbT q hqT hne
      have hu := card_union_add_card_inter (b ∩ Y) (q ∩ Y)
      have hsub : (b ∩ Y) ∪ (q ∩ Y) ⊆ Y := union_subset inter_subset_right inter_subset_right
      have hle6 := card_le_card hsub; rw [hY] at hle6; omega
    have hT3_le1 : T3.card ≤ 1 := by
      by_contra hgt
      obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp (by omega : 1 < T3.card)
      have hsubY : ∀ t ∈ T3, Y \ (q ∩ Y) ⊆ t ∩ Y := fun t ht => by
        have htT := (mem_filter.mp ht).1; have ht3 := (mem_filter.mp ht).2
        have hneq : t ≠ q := fun h => by rw [h] at ht3; omega
        have hle1 := hlinY t htT q hqT hneq
        have hsd_card : (Y \ (q ∩ Y)).card = 2 := by
          rw [card_sdiff_of_subset inter_subset_right, hY, hq4]
        have hpart_t : (t ∩ Y).card = ((t ∩ Y) ∩ (q ∩ Y)).card + ((t ∩ Y) ∩ (Y \ (q ∩ Y))).card := by
          rw [← card_union_of_disjoint]
          · congr 1; ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          · rw [disjoint_left]; intro v h1 h2
            exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have hge2 : 2 ≤ ((t ∩ Y) ∩ (Y \ (q ∩ Y))).card := by omega
        have heq : (t ∩ Y) ∩ (Y \ (q ∩ Y)) = Y \ (q ∩ Y) := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact heq ▸ inter_subset_left
      have hle1 := hlinY t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne
      have hsd_sub : Y \ (q ∩ Y) ⊆ (t1 ∩ Y) ∩ (t2 ∩ Y) := subset_inter (hsubY t1 ht1) (hsubY t2 ht2)
      have hsd_card : (Y \ (q ∩ Y)).card = 2 := by rw [card_sdiff_of_subset inter_subset_right, hY, hq4]
      have := card_le_card hsd_sub; omega
    have hle_sum : ∑ j : I, k6wt j ≤ 3 * (∑ j : I, ny4 j) + ∑ j : I, ny3 j := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have hb := hbounds j; dsimp only [k6wt]
      have h3le : ny3 j ≤ 1 := by
        have h1 : ny3 j ≤ ∑ i : I, ny3 i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
        omega
      split_ifs <;> omega
    omega
  · have hQ0 : Q4.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hQ)
    have hny4_0 : ∀ j : I, ny4 j = 0 := fun j => by
      have h1 : ny4 j ≤ ∑ i : I, ny4 i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    by_cases hex2 : ∃ j0 : I, 2 ≤ ny3 j0
    · obtain ⟨j0, hj0⟩ := hex2
      have hj0' : 1 < ((cblk c j0).filter fun T => (T.1 ∩ Y).card = 3).card := by dsimp only [ny3] at hj0; omega
      obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp hj0'
      have hc1 := (mem_filter.mp (mem_filter.mp ht1).1).2
      have hc2 := (mem_filter.mp (mem_filter.mp ht2).1).2
      have h3_1 := (mem_filter.mp ht1).2; have h3_2 := (mem_filter.mp ht2).2
      have hd12 : Disjoint (t1.1 ∩ Y) (t2.1 ∩ Y) := by
        rw [disjoint_left]; intro v h1 h2
        exact hc t1 t2 hne ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩ (hc1.trans hc2.symm)
      have hcovY : (t1.1 ∩ Y) ∪ (t2.1 ∩ Y) = Y :=
        eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
          (by rw [card_union_of_disjoint hd12, h3_1, h3_2, hY])
      have hT3_eq2 : T3.card ≤ 2 := by
        have hsub : T3 ⊆ {t1.1, t2.1} := fun t ht => by
          have htT := (mem_filter.mp ht).1; have ht3 := (mem_filter.mp ht).2
          by_contra hnot
          have hne1 : t ≠ t1.1 := fun h => hnot (by simp [h])
          have hne2 : t ≠ t2.1 := fun h => hnot (by simp [h])
          have hl1 := hlinY t htT t1.1 t1.2 hne1
          have hl2 := hlinY t htT t2.1 t2.2 hne2
          have hsplit : t ∩ Y = ((t ∩ Y) ∩ (t1.1 ∩ Y)) ∪ ((t ∩ Y) ∩ (t2.1 ∩ Y)) := by
            rw [← inter_union_distrib_left, hcovY, inter_assoc, inter_self]
          have hle := card_union_le ((t ∩ Y) ∩ (t1.1 ∩ Y)) ((t ∩ Y) ∩ (t2.1 ∩ Y))
          rw [← hsplit, ht3] at hle; omega
        exact (card_le_card hsub).trans (card_le_two)
      have hother : ∀ j : I, j ≠ j0 → ny3 j = 0 := fun j hj => by
        have hle := Finset.add_le_sum (f := ny3) (fun _ _ => Nat.zero_le _) (mem_univ j0) (mem_univ j) hj.symm
        omega
      have hsumk : ∑ j : I, k6wt j = k6wt j0 :=
        sum_eq_single j0 (fun j _ hj => by dsimp only [k6wt]; rw [if_neg (by rw [hny4_0]; omega), if_neg (by rw [hother j hj]; omega), hother j hj])
          (fun h => (h (mem_univ j0)).elim)
      rw [hsumk]; dsimp only [k6wt]; rw [if_neg (by rw [hny4_0]; omega), if_pos hj0]
    · push_neg at hex2
      have hT3_le4 : T3.card ≤ 4 := by
        have hdeg : ∀ v ∈ Y, (T3.filter fun t => v ∈ t).card ≤ 2 := fun v hv => by
          let Tv := T3.filter fun t => v ∈ t
          have hpd : Set.PairwiseDisjoint (Tv : Set B) (fun t => (t ∩ Y).erase v) := by
            intro a ha b hb hab
            change Disjoint _ _; rw [disjoint_left]; intro u hua hub
            have hav : v ∈ a := (mem_filter.mp ha).2; have hbv : v ∈ b := (mem_filter.mp hb).2
            have huv : u ≠ v := (mem_erase.mp hua).1
            have haY := (mem_erase.mp hua).2; have hbY := (mem_erase.mp hub).2
            have hsub2 : ({u, v} : B) ⊆ (a ∩ Y) ∩ (b ∩ Y) :=
              insert_subset (mem_inter.mpr ⟨haY, hbY⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inter.mpr ⟨hav, hv⟩, mem_inter.mpr ⟨hbv, hv⟩⟩))
            have hle1 := hlinY a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab
            have := card_le_card hsub2; rw [card_pair huv] at this; omega
          have hsub : Tv.biUnion (fun t => (t ∩ Y).erase v) ⊆ Y.erase v := by
            intro u hu; obtain ⟨t, _, hut⟩ := mem_biUnion.mp hu
            exact mem_erase.mpr ⟨(mem_erase.mp hut).1, (mem_inter.mp (mem_erase.mp hut).2).2⟩
          have hle := card_le_card hsub
          rw [card_biUnion hpd, card_erase_of_mem hv, hY] at hle
          have hsum2 : ∑ t ∈ Tv, ((t ∩ Y).erase v).card = 2 * Tv.card := by
            rw [sum_congr rfl fun t ht => ?_, sum_const, smul_eq_mul, mul_comm]
            have htv : v ∈ t ∩ Y := mem_inter.mpr ⟨(mem_filter.mp ht).2, hv⟩
            rw [card_erase_of_mem htv, (mem_filter.mp (mem_filter.mp ht).1).2]
          dsimp only [Tv] at hsum2 hle; omega
        have hdbl : 3 * T3.card = ∑ v ∈ Y, (T3.filter fun t => v ∈ t).card := by
          have h1 : ∀ v ∈ Y, (T3.filter fun t => v ∈ t).card = ∑ t ∈ T3, if v ∈ t then 1 else 0 := fun v _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          rw [sum_congr rfl h1, sum_comm]
          have h2 : ∀ t ∈ T3, (∑ v ∈ Y, if v ∈ t then 1 else 0) = 3 := fun t ht => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            have heq : Y.filter (fun v => v ∈ t) = t ∩ Y := by ext v; simp only [mem_filter, mem_inter]; tauto
            rw [heq, (mem_filter.mp ht).2]
          rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
        have hsum_le : ∑ v ∈ Y, (T3.filter fun t => v ∈ t).card ≤ 12 := by
          calc ∑ v ∈ Y, (T3.filter fun t => v ∈ t).card
              ≤ ∑ _v ∈ Y, 2 := sum_le_sum fun v hv => hdeg v hv
            _ = 12 := by rw [sum_const, hY]; rfl
        omega
      have heqk : ∑ j : I, k6wt j = ∑ j : I, ny3 j := by
        refine sum_congr rfl fun j _ => ?_
        have hj := hex2 j; dsimp only [k6wt]
        rw [if_neg (by rw [hny4_0]; omega), if_neg (by omega)]
      omega

end SubA2Setup

/- === SubA2Extract === -/

/- Graph-to-LP extraction for SubA2 c0=1: constructs the 6 tuple arrays (g0..g5),
    21 scalar counts (sc), proves membership hg0..hg5 and bucketValid. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

/-- Swapping `({y, z}, f)` to `({x, y}, f)` when `rdeg x = 6`, `{x, y} ∈ R`, `f ∉ used x` forces `5 ≤ rdeg z`. -/
private lemma suba2_f_pair_rdeg_ge5 {M : S} {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {f : I} (hxz : x ≠ z) (hrx : rdeg M A x = 6)
    (hxy : ({x, y} : B) ∈ remaining M A) (hp : (({y, z} : B), f) ∈ A)
    (hfx : f ∉ used c A x) : 5 ≤ rdeg M A z := by
  have := (swap_rdeg_ge hA hmin hxy hp hfx).2; omega

/-- Any `F`-pair `({y, z}, f) ∈ A` with `{x, y} ∈ R`, `f ∉ used x`, `x ∉ {y, z}` forces `used y ∪ used z = univ`. -/
private lemma suba2_f_pair_cov_all {M : S} {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {f col : I} (hxy_ne : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy : ({x, y} : B) ∈ remaining M A) (hp : (({y, z} : B), f) ∈ A)
    (hfx : f ∉ used c A x) (hcy : col ∉ used c A y) : col ∈ used c A z := by
  by_contra hcz
  have hcolf : col ≠ f := fun h => hcy (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
  let D1 : Assign := insert (({y, z} : B), col) (A.erase (({y, z} : B), f))
  let D : Assign := insert (({x, y} : B), f) D1
  have hne_pair : ({x, y} : B) ≠ ({y, z} : B) := fun h => by
    have hx_in : x ∈ ({y, z} : B) := h ▸ by simp
    simp [hxy_ne, hxz] at hx_in
  have hD : Valid c D := by
    refine ⟨fun p hpD => ?_, fun p1 hp1 p2 hp2 hne => ?_⟩
    · rcases mem_insert.mp hpD with rfl | hp1
      · refine ⟨(mem_sdiff.mp hxy).1, fun T hTc => ?_⟩
        rw [disjoint_left]; intro v hvT hv
        rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
        · exact hfx (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
        · exact disjoint_left.mp ((hA.1 _ hp).2 T hTc) hvT (by simp)
      · rcases mem_insert.mp hp1 with rfl | hp2
        · refine ⟨(hA.1 _ hp).1, fun T hTc => ?_⟩
          rw [disjoint_left]; intro v hvT hv
          rcases (show v = y ∨ v = z by simpa using hv) with rfl | rfl
          · exact hcy (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
          · exact hcz (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
        · exact hA.1 p (mem_erase.mp hp2).2
    · rcases mem_insert.mp hp1 with rfl | hp1' <;> rcases mem_insert.mp hp2 with rfl | hp2'
      · exact (hne rfl).elim
      · rcases mem_insert.mp hp2' with rfl | hp2A
        · exact ⟨hne_pair, fun hc => (hcolf hc.symm).elim⟩
        · have h2A := (mem_erase.mp hp2A).2
          refine ⟨fun heq => (mem_sdiff.mp hxy).2 (mem_image.mpr ⟨p2, h2A, heq.symm⟩), fun hc => ?_⟩
          rw [disjoint_left]; intro v hv1 hv2
          rcases (show v = x ∨ v = y by simpa using hv1) with rfl | rfl
          · exact hfx (mem_union_right _ (mem_pc.mpr ⟨p2, h2A, hv2, hc.symm⟩))
          · exact disjoint_left.mp ((hA.2 _ hp p2 h2A (Ne.symm (mem_erase.mp hp2A).1)).2 hc) (by simp) hv2
      · rcases mem_insert.mp hp1' with rfl | hp1A
        · exact ⟨hne_pair.symm, fun hc => (hcolf hc).elim⟩
        · have h1A := (mem_erase.mp hp1A).2
          refine ⟨fun heq => (mem_sdiff.mp hxy).2 (mem_image.mpr ⟨p1, h1A, heq⟩), fun hc => ?_⟩
          rw [disjoint_left]; intro v hv1 hv2
          rcases (show v = x ∨ v = y by simpa using hv2) with rfl | rfl
          · exact hfx (mem_union_right _ (mem_pc.mpr ⟨p1, h1A, hv1, hc⟩))
          · exact disjoint_left.mp ((hA.2 p1 h1A _ hp (mem_erase.mp hp1A).1).2 hc) hv1 (by simp)
      · rcases mem_insert.mp hp1' with rfl | hp1A <;> rcases mem_insert.mp hp2' with rfl | hp2A
        · exact (hne rfl).elim
        · have h2A := (mem_erase.mp hp2A).2
          refine ⟨fun heq => (hA.2 p2 h2A _ hp (mem_erase.mp hp2A).1).1 heq.symm, fun hc => ?_⟩
          rw [disjoint_left]; intro v hv1 hv2
          rcases (show v = y ∨ v = z by simpa using hv1) with rfl | rfl
          · exact hcy (mem_union_right _ (mem_pc.mpr ⟨p2, h2A, hv2, hc.symm⟩))
          · exact hcz (mem_union_right _ (mem_pc.mpr ⟨p2, h2A, hv2, hc.symm⟩))
        · have h1A := (mem_erase.mp hp1A).2
          refine ⟨fun heq => (hA.2 p1 h1A _ hp (mem_erase.mp hp1A).1).1 heq, fun hc => ?_⟩
          rw [disjoint_left]; intro v hv1 hv2
          rcases (show v = y ∨ v = z by simpa using hv2) with rfl | rfl
          · exact hcy (mem_union_right _ (mem_pc.mpr ⟨p1, h1A, hv1, hc⟩))
          · exact hcz (mem_union_right _ (mem_pc.mpr ⟨p1, h1A, hv1, hc⟩))
        · exact hA.2 p1 (mem_erase.mp hp1A).2 p2 (mem_erase.mp hp2A).2 hne
  have hremD : remaining M D = (remaining M A).erase ({x, y} : B) := by
    have himg : D.image Prod.fst = insert ({x, y} : B) (A.image Prod.fst) := by
      ext e; simp only [D, D1, mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨p, rfl | rfl | ⟨_, hpA⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨_, hp, rfl⟩
        · exact Or.inr ⟨p, hpA, rfl⟩
      · rintro (rfl | ⟨p, hpA, rfl⟩)
        · exact ⟨(({x, y} : B), f), Or.inl rfl, rfl⟩
        · by_cases hpe : p = (({y, z} : B), f)
          · exact ⟨(({y, z} : B), col), Or.inr (Or.inl rfl), by simp [hpe]⟩
          · exact ⟨p, Or.inr (Or.inr ⟨hpe, hpA⟩), rfl⟩
    unfold remaining; rw [himg]
    ext e; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
  have hlt : phi M D < phi M A := by
    have hle_all : ∀ v : V, rdeg M D v ≤ rdeg M A v := fun v => by
      change ((remaining M D).filter (fun e => v ∈ e)).card ≤ _
      rw [hremD]; exact card_le_card fun e he => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩
    have hlt_x : rdeg M D x < rdeg M A x := by
      change ((remaining M D).filter (fun e => x ∈ e)).card < ((remaining M A).filter (fun e => x ∈ e)).card
      rw [hremD]
      have h1 : (((remaining M A).erase ({x, y} : B)).filter (fun e => x ∈ e)).card =
          ((remaining M A).filter (fun e => x ∈ e)).card - 1 := by
        have her : ((remaining M A).erase ({x, y} : B)).filter (fun e => x ∈ e) =
            ((remaining M A).filter (fun e => x ∈ e)).erase ({x, y} : B) := by
          ext e; simp only [mem_filter, mem_erase]; tauto
        rw [her, card_erase_of_mem (mem_filter.mpr ⟨hxy, by simp⟩)]
      have hpos : 1 ≤ ((remaining M A).filter (fun e => x ∈ e)).card :=
        card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨hxy, by simp⟩⟩
      omega
    have hsq_le : ∀ v : V, rdeg M D v * rdeg M D v ≤ rdeg M A v * rdeg M A v := fun v =>
      Nat.mul_le_mul (hle_all v) (hle_all v)
    have hsq_lt : rdeg M D x * rdeg M D x < rdeg M A x * rdeg M A x := by nlinarith
    unfold phi
    exact sum_lt_sum (fun v _ => hsq_le v) ⟨x, mem_univ x, hsq_lt⟩
  have := hmin D hD; omega

/-- No `F`-color pair can connect `W34` and `Y` when `c0 = 1`. -/
private lemma suba2_w34_y_f_false {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w y : V} {f : I} (hxw : x ≠ w) (hrx : rdeg M A x = 6)
    (htdw : 3 ≤ td M w) (hxy : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, w} : B), f) ∈ A) (hfx : f ∉ used c A x) : False := by
  have hr5 := suba2_f_pair_rdeg_ge5 hA hmin hxw hrx hxy hp hfx
  have hac1 : 1 ≤ ac A w := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp, by simp⟩⟩
  have hsp := residual_split hA w
  have hdb := d_bound hM w
  omega

/-- Quad degree of a vertex `v` in `M`. -/
private def qdM (M : S) (v : V) : ℕ :=
  ((Triples M).filter fun T => T.card = 4 ∧ v ∈ T).card

/-- Number of `F`-colors used at `v`. -/
private def uFOf (F_cols : Finset I) {M : S} (c : Paint M 7) (A : Assign) (v : V) : ℕ :=
  (used c A v ∩ F_cols).card

/-- Number of non-`F` colors (`O ∪ {c0}`) used at `v`. -/
private def uOOf (F_cols : Finset I) {M : S} (c : Paint M 7) (A : Assign) (v : V) : ℕ :=
  (used c A v \ F_cols).card

private lemma used_card_eq_ac_add_td {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hc : Proper c) (v : V) : (used c A v).card = ac A v + td M v := by
  have hdisj : Disjoint (tc c v) (pc A v) := by
    rw [disjoint_left]; intro j h1 h2
    obtain ⟨T, hvT, hTc⟩ := mem_tc.mp h1
    obtain ⟨p, hpA, hvp, hpc⟩ := mem_pc.mp h2
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hTc.trans hpc.symm)) hvT hvp
  unfold used; rw [card_union_of_disjoint hdisj]
  have htc : (tc c v).card = td M v := by
    have heq : tc c v = (ti (M := M) v).image c := by
      ext j; rw [mem_tc]; simp only [mem_image, ti, mem_filter, mem_attach, true_and]
    rw [heq, card_image_of_injOn, ti_card]
    intro T1 h1 T2 h2 heq_c
    by_contra hne
    exact hc T1 T2 hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq_c
  have hpc : (pc A v).card = ac A v := by
    have heq : pc A v = (ai A v).image Prod.snd := by
      ext j; rw [mem_pc]; simp only [mem_image, ai, mem_filter]
      constructor
      · rintro ⟨p, hpA, hvp, rfl⟩; exact ⟨p, ⟨hpA, hvp⟩, rfl⟩
      · rintro ⟨p, ⟨hpA, hvp⟩, rfl⟩; exact ⟨p, hpA, hvp, rfl⟩
    rw [heq, card_image_of_injOn]; rfl
    intro p1 h1 p2 h2 heq_c
    by_contra hne
    exact disjoint_left.mp ((hA.2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).2 heq_c)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  omega

private lemma uF_add_uO {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (hc : Proper c)
    (F_cols : Finset I) (v : V) :
    uFOf F_cols c A v + uOOf F_cols c A v = ac A v + td M v := by
  unfold uFOf uOOf
  rw [card_inter_add_card_sdiff, used_card_eq_ac_add_td hA hc v]

/-- Sum of `qdM M v` over all vertices equals `4 * qM` where `qM = #(size-4 blocks in M)`. -/
private lemma suba2_sum_qdM {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    ∑ v : V, qdM M v = 4 * ((Triples M).filter fun T => T.card = 4).card := by
  have h1 : ∀ v : V, qdM M v = ∑ T ∈ (Triples M).filter (fun T => T.card = 4), if v ∈ T then 1 else 0 := fun v => by
    unfold qdM; rw [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext T; simp only [mem_filter]; tauto
  rw [sum_congr rfl fun v _ => h1 v, sum_comm]
  have h2 : ∀ T ∈ (Triples M).filter (fun T => T.card = 4), (∑ v : V, if v ∈ T then 1 else 0) = 4 := fun T hT => by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have : (univ : Finset V).filter (fun v => v ∈ T) = T := by ext v; simp
    rw [this, (mem_filter.mp hT).2]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- Pairs of size-4 blocks at each vertex satisfy `∑ v, c2 (qdM M v) ≤ c2 qM` by linearity of `L`. -/
private lemma suba2_sum_c2_qdM {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    ∑ v : V, c2n (qdM M v) ≤ c2n ((Triples M).filter fun T => T.card = 4).card := by
  let Q := (Triples M).filter fun T => T.card = 4
  have hcard : ∀ v : V, c2n (qdM M v) = ((Q.powersetCard 2).filter fun P => ∀ T ∈ P, v ∈ T).card := fun v => by
    let Qv := Q.filter fun T => v ∈ T
    have hqv : Qv.card = qdM M v := by
      unfold qdM Qv Q; rw [filter_filter]
    rw [← hqv]
    have hc2 : c2n Qv.card = (Qv.powersetCard 2).card := by
      rw [card_powersetCard, Nat.choose_two_right]; rfl
    rw [hc2]; congr 1; ext P
    simp only [mem_powersetCard, mem_filter, subset_iff, Qv]
    constructor
    · rintro ⟨hsub, h2⟩; exact ⟨⟨fun T hT => (hsub hT).1, h2⟩, fun T hT => (hsub hT).2⟩
    · rintro ⟨⟨hsub, h2⟩, hall⟩; exact ⟨fun T hT => ⟨hsub hT, hall T hT⟩, h2⟩
  rw [sum_congr rfl fun v _ => hcard v]
  have hsum_eq : ∑ v : V, ((Q.powersetCard 2).filter fun P => ∀ T ∈ P, v ∈ T).card =
      ∑ P ∈ Q.powersetCard 2, ((univ : Finset V).filter fun v => ∀ T ∈ P, v ∈ T).card := by
    have h1 : ∀ v : V, ((Q.powersetCard 2).filter fun P => ∀ T ∈ P, v ∈ T).card =
        ∑ P ∈ Q.powersetCard 2, if (∀ T ∈ P, v ∈ T) then 1 else 0 := fun v => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [sum_congr rfl fun v _ => h1 v, sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq]
  have hle1 : ∀ P ∈ Q.powersetCard 2, ((univ : Finset V).filter fun v => ∀ T ∈ P, v ∈ T).card ≤ 1 := fun P hP => by
    obtain ⟨hsub, h2⟩ := mem_powersetCard.mp hP
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have haM : a ∈ M := (mem_filter.mp (mem_filter.mp (hsub (by simp))).1).1
    have hbM : b ∈ M := (mem_filter.mp (mem_filter.mp (hsub (by simp))).1).1
    have hlin := QuadFrame.linear hL a (QuadCore.subset hM haM) b (QuadCore.subset hM hbM) hab
    have hsub_ab : ((univ : Finset V).filter fun v => ∀ T ∈ ({a, b} : Finset B), v ∈ T) ⊆ a ∩ b := fun v hv => by
      have hall := (mem_filter.mp hv).2
      exact mem_inter.mpr ⟨hall a (by simp), hall b (by simp)⟩
    exact (card_le_card hsub_ab).trans hlin
  calc ∑ P ∈ Q.powersetCard 2, ((univ : Finset V).filter fun v => ∀ T ∈ P, v ∈ T).card
      ≤ ∑ _P ∈ Q.powersetCard 2, 1 := sum_le_sum hle1
    _ = (Q.powersetCard 2).card := by rw [sum_const, smul_eq_mul, mul_one]
    _ = c2n Q.card := by rw [card_powersetCard, Nat.choose_two_right]; rfl

/-- Total number of `Y` vertices covered by pairs of color `f ∈ F_cols` plus `td_F` etc.
    Wait: every `v ∈ W012` has `uc0 = 0 → rdeg v ≤ Nc0`, and every `y ∈ Y` has `uc0 = 0 → rdeg y - 1 ≤ Nc0`. -/
private lemma suba2_rdeg_le_Nc0_of_not_c0 {M : S} {c : Paint M 7} {A : Assign}
    (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {c0 : I} (hx_c0 : c0 ∈ used c A x) {v : V} (hv_no : c0 ∉ used c A v) :
    (nb (remaining M A) v \ {x}).card ≤ ((univ : Finset V).filter (fun u => u ≠ x ∧ c0 ∈ used c A u)).card := by
  refine card_le_card fun u hu => ?_
  obtain ⟨hunb, hux⟩ := mem_sdiff.mp hu
  have hux' : u ≠ x := by simpa using hux
  have he : ({v, u} : B) ∈ remaining M A := mem_nb.mp hunb
  have hcu : c0 ∈ used c A u := (suba2_edge_cov hA hmin he c0).resolve_left hv_no
  exact mem_filter.mpr ⟨mem_univ u, hux', hcu⟩

end SubA2Setup

/- === SubA2Data === -/

/- SubA2Data bundle: extracts g0..g5, sc (Fin 21), and proves hg0..hg5 + bucketValid. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

/-- Helper: extract a Finset's elements as a Fin n → α bijection. -/
private noncomputable def finEnum {α : Type*} (s : Finset α) {n : Nat} (hc : s.card = n) : Fin n ≃ s :=
  (s.equivFinOfCardEq hc).symm

private lemma finEnum_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) {n : Nat}
    (hc : s.card = n) (f : α → β) :
    ∑ i : Fin n, f (finEnum s hc i).1 = ∑ a ∈ s, f a := by
  let e := finEnum s hc
  calc ∑ i : Fin n, f (e i).1
      = ∑ x : s, f x.1 := Equiv.sum_comp e (fun x : s => f x.1)
    _ = ∑ a ∈ s, f a := Finset.sum_attach s f

/-- Helper: unpack `hitVF x = true` into `∃ v ∈ vFAll, sameKey ∧ v.cyt ≤ x.cyt`. -/
private lemma exists_of_hitVF {x : V3Rec} (h : hitVF x = true) :
    ∃ v ∈ vFAll,
      v.b = x.b ∧ v.Lf = x.Lf ∧ v.qf = x.qf ∧ v.wT = x.wT ∧ v.w34t = x.w34t ∧
      v.qW012 = x.qW012 ∧ v.qW34 = x.qW34 ∧ v.pWW = x.pWW ∧ v.cw012 = x.cw012 ∧
      v.cwCr = x.cwCr ∧ v.k6wt = x.k6wt ∧ v.ewy012 = x.ewy012 ∧ v.ewy34 = x.ewy34 ∧
      v.py1 = x.py1 ∧ v.py3 = x.py3 ∧ v.cw012t = x.cw012t ∧ v.cwCrt = x.cwCrt ∧
      v.cyt ≤ x.cyt := by
  cases x; unfold hitVF at h
  obtain ⟨v, hv, hcond⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩
  exact ⟨v, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-- Helper: unpack `hitVO x = true` into `∃ v ∈ vOAll, sameKey ∧ v.cy ≤ x.cy`. -/
private lemma exists_of_hitVO {x : V4Rec} (h : hitVO x = true) :
    ∃ v ∈ vOAll,
      v.k = x.k ∧ v.q = x.q ∧ v.wT = x.wT ∧ v.qW012 = x.qW012 ∧ v.qW34 = x.qW34 ∧
      v.wA = x.wA ∧ v.yA = x.yA ∧ v.cw012 = x.cw012 ∧ v.cwCr = x.cwCr ∧
      v.w34t = x.w34t ∧ v.wA34 = x.wA34 ∧ v.ewy012 = x.ewy012 ∧ v.ewy34 = x.ewy34 ∧
      v.k6wt = x.k6wt ∧ v.cw012t = x.cw012t ∧ v.cwCrt = x.cwCrt ∧ v.cy ≤ x.cy := by
  cases x; unfold hitVO at h
  obtain ⟨v, hv, hcond⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  exact ⟨v, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-- Helper: unpack `hitVC0 x = true` into `∃ v ∈ vC0All, sameKey ∧ v.cy ≤ x.cy`. -/
private lemma exists_of_hitVC0 {x : V5Rec} (h : hitVC0 x = true) :
    ∃ v ∈ vC0All,
      v.wA = x.wA ∧ v.yA = x.yA ∧ v.cw012 = x.cw012 ∧ v.cwCr = x.cwCr ∧
      v.ewy012 = x.ewy012 ∧ v.cy ≤ x.cy := by
  cases x; unfold hitVC0 at h
  obtain ⟨v, hv, hcond⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨v, hv, h1, h2, h3, h4, h5, h6⟩

/-- Helper: unpack `chkVF1_ok` for a single-block `F`-color. -/
private lemma hitVF_of_1 {b s1 w1 a1 p012 : Nat}
    (hb : b = 1 ∨ b = 2) (hs1 : s1 = 3 ∨ s1 = 4) (hw1 : w1 ≤ 3) (ha1 : a1 = 0 ∨ a1 = 1)
    (hwa : w1 + a1 ≤ s1) (ha1_pos : 1 ≤ a1) (ha1_b : a1 ≤ b) (hy1 : s1 - w1 - a1 ≤ 6)
    (hp012 : 2 * p012 + (b - a1) ≤ 3 - w1)
    (hpy1 : (3 - w1) - 2 * p012 - (b - a1) ≤ 6 - (s1 - w1 - a1))
    (hpar : ((6 - (s1 - w1 - a1)) - ((3 - w1) - 2 * p012 - (b - a1))) % 2 = 0)
    (hcw1 : (mkV3_1 b s1 w1 a1 p012).cw012 ≤ 3)
    (hcw2 : (mkV3_1 b s1 w1 a1 p012).cwCr ≤ 6)
    (hcyt : (mkV3_1 b s1 w1 a1 p012).cyt ≤ 15) :
    hitVF (mkV3_1 b s1 w1 a1 p012) = true := by
  have h := chkVF1_ok
  unfold chkVF1 at h
  simp only [List.all_eq_true] at h
  have h1 := h b (by simp [hb]) s1 (by simp [hs1]) w1 (List.mem_range.mpr (by omega)) a1 (by simp [ha1])
  rw [if_neg (by simp [Nat.ble_eq, hwa])] at h1
  rw [if_neg (by simp [Nat.ble_eq, ha1_pos, ha1_b, hy1])] at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 p012 (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [Nat.ble_eq, hp012])] at h2
  rw [if_neg (by simp [Nat.ble_eq, hpy1, hpar])] at h2
  rw [if_neg (by simp [Nat.ble_eq, hcw1, hcw2, hcyt])] at h2
  exact h2

/-- Helper: unpack `chkVF2_ok` for a 2-block `F`-color. -/
private lemma hitVF_of_2 {b s1 w1 a1 s2 w2 a2 p012 : Nat}
    (hb : b = 1 ∨ b = 2) (hs1 : s1 = 3 ∨ s1 = 4) (hw1 : w1 ≤ 3) (ha1 : a1 = 0 ∨ a1 = 1)
    (hwa1 : w1 + a1 ≤ s1) (hs2 : s2 = 3 ∨ s2 = 4) (hw12 : w1 + w2 ≤ 3) (ha2 : a2 = 0 ∨ a2 = 1)
    (hwa2 : w2 + a2 ≤ s2)
    (ha_pos : 1 ≤ a1 + a2) (ha_b : a1 + a2 ≤ b)
    (hyT : (s1 - w1 - a1) + (s2 - w2 - a2) ≤ 6)
    (hk6 : let ny4 := (if s1 - w1 - a1 == 4 then 1 else 0) + (if s2 - w2 - a2 == 4 then 1 else 0)
           let ny3 := (if s1 - w1 - a1 == 3 then 1 else 0) + (if s2 - w2 - a2 == 3 then 1 else 0)
           ny4 ≤ 1 ∧ ¬(ny4 = 1 ∧ 1 ≤ ny3))
    (hp012 : 2 * p012 + (b - (a1 + a2)) ≤ 3 - (w1 + w2))
    (hpy1 : (3 - (w1 + w2)) - 2 * p012 - (b - (a1 + a2)) ≤ 6 - ((s1 - w1 - a1) + (s2 - w2 - a2)))
    (hpar : ((6 - ((s1 - w1 - a1) + (s2 - w2 - a2))) - ((3 - (w1 + w2)) - 2 * p012 - (b - (a1 + a2)))) % 2 = 0)
    (hcw1 : (mkV3_2 b s1 w1 a1 s2 w2 a2 p012).cw012 ≤ 3)
    (hcw2 : (mkV3_2 b s1 w1 a1 s2 w2 a2 p012).cwCr ≤ 6)
    (hcyt : (mkV3_2 b s1 w1 a1 s2 w2 a2 p012).cyt ≤ 15) :
    hitVF (mkV3_2 b s1 w1 a1 s2 w2 a2 p012) = true := by
  have h := chkVF2_ok
  unfold chkVF2 at h
  simp only [List.all_eq_true] at h
  have h1 := h b (by simp [hb]) s1 (by simp [hs1]) w1 (List.mem_range.mpr (by omega)) a1 (by simp [ha1])
  rw [if_neg (by simp [Nat.ble_eq, hwa1])] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 s2 (by simp [hs2]) w2 (List.mem_range.mpr (by omega)) a2 (by simp [ha2])
  rw [if_neg (by simp [Nat.ble_eq, hwa2])] at h2
  rw [if_neg (by simp [Nat.ble_eq, ha_pos, ha_b, hyT])] at h2
  rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hk6 ⊢; omega)] at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 p012 (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [Nat.ble_eq, hp012])] at h3
  rw [if_neg (by simp [Nat.ble_eq, hpy1, hpar])] at h3
  rw [if_neg (by simp [Nat.ble_eq, hcw1, hcw2, hcyt])] at h3
  exact h3

/-- Helper: unpack `chkVO1_ok` for a single-block `O`-color. -/
private lemma hitVO_of_1 {s1 w1 a1 wA012 wA34 yA p012 pCr : Nat}
    (hs1 : s1 = 3 ∨ s1 = 4) (hw1 : w1 ≤ 2) (ha1 : a1 = 0 ∨ a1 = 1)
    (hwa1 : w1 + a1 ≤ s1) (ha_pos : 1 ≤ a1) (hy1 : s1 - w1 - a1 ≤ 6)
    (hwA0 : w1 + wA012 ≤ 2) (hwA3 : a1 + wA34 ≤ 2) (hyA : (s1 - w1 - a1) + yA ≤ 6)
    (hpar : (wA012 + wA34 + yA) % 2 = 0)
    (hp012 : 2 * p012 + pCr ≤ wA012) (hpCr : pCr ≤ wA34)
    (hrem : (wA012 - 2 * p012 - pCr) + (wA34 - pCr) ≤ yA)
    (hcw1 : (mkV4_1 s1 w1 a1 wA012 wA34 yA p012 pCr).cw012 ≤ 3)
    (hcw2 : (mkV4_1 s1 w1 a1 wA012 wA34 yA p012 pCr).cwCr ≤ 6)
    (hcy : (mkV4_1 s1 w1 a1 wA012 wA34 yA p012 pCr).cy ≤ 15) :
    hitVO (mkV4_1 s1 w1 a1 wA012 wA34 yA p012 pCr) = true := by
  have h := chkVO1_ok
  unfold chkVO1 at h
  simp only [List.all_eq_true] at h
  have h1 := h s1 (by simp [hs1]) w1 (List.mem_range.mpr (by omega)) a1 (by simp [ha1])
  rw [if_neg (by simp [Nat.ble_eq, hwa1])] at h1
  rw [if_neg (by simp [Nat.ble_eq, ha_pos, hy1])] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 wA012 (List.mem_range.mpr (by omega)) wA34 (List.mem_range.mpr (by omega)) yA (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [hpar])] at h2
  simp only [List.all_eq_true] at h2
  have h3 := h2 p012 (List.mem_range.mpr (by omega)) pCr (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [Nat.ble_eq, hrem])] at h3
  rw [if_neg (by simp [Nat.ble_eq, hcw1, hcw2, hcy])] at h3
  exact h3

/-- Helper: unpack `chkVO2_ok` for a 2-block `O`-color. -/
private lemma hitVO_of_2 {s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr : Nat}
    (hs1 : s1 = 3 ∨ s1 = 4) (hw1 : w1 ≤ 2) (ha1 : a1 = 0 ∨ a1 = 1) (hwa1 : w1 + a1 ≤ s1)
    (hs2 : s2 = 3 ∨ s2 = 4) (hw12 : w1 + w2 ≤ 2) (ha2 : a2 = 0 ∨ a2 = 1) (hwa2 : w2 + a2 ≤ s2)
    (ha_pos : 1 ≤ a1 + a2) (ha_le2 : a1 + a2 ≤ 2)
    (hyT : (s1 - w1 - a1) + (s2 - w2 - a2) ≤ 6)
    (hk6 : let ny4 := (if s1 - w1 - a1 == 4 then 1 else 0) + (if s2 - w2 - a2 == 4 then 1 else 0)
           let ny3 := (if s1 - w1 - a1 == 3 then 1 else 0) + (if s2 - w2 - a2 == 3 then 1 else 0)
           ny4 ≤ 1 ∧ ¬(ny4 = 1 ∧ 1 ≤ ny3))
    (hwA0 : w1 + w2 + wA012 ≤ 2) (hwA3 : a1 + a2 + wA34 ≤ 2)
    (hyA : (s1 - w1 - a1) + (s2 - w2 - a2) + yA ≤ 6)
    (hpar : (wA012 + wA34 + yA) % 2 = 0)
    (hp012 : 2 * p012 + pCr ≤ wA012) (hpCr : pCr ≤ wA34)
    (hrem : (wA012 - 2 * p012 - pCr) + (wA34 - pCr) ≤ yA)
    (hcw1 : (mkV4_2 s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr).cw012 ≤ 3)
    (hcw2 : (mkV4_2 s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr).cwCr ≤ 6)
    (hcy : (mkV4_2 s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr).cy ≤ 15) :
    hitVO (mkV4_2 s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr) = true := by
  have h := chkVO2_ok
  unfold chkVO2 at h
  simp only [List.all_eq_true] at h
  have h1 := h s1 (by simp [hs1]) w1 (List.mem_range.mpr (by omega)) a1 (by simp [ha1])
  rw [if_neg (by simp [Nat.ble_eq, hwa1])] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 s2 (by simp [hs2]) w2 (List.mem_range.mpr (by omega)) a2 (by simp [ha2])
  rw [if_neg (by simp [Nat.ble_eq, hwa2])] at h2
  rw [if_neg (by simp [Nat.ble_eq, ha_pos, ha_le2, hyT])] at h2
  rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hk6 ⊢; omega)] at h2
  simp only [List.all_eq_true] at h2
  have h3 := h2 wA012 (List.mem_range.mpr (by omega)) wA34 (List.mem_range.mpr (by omega)) yA (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [hpar])] at h3
  simp only [List.all_eq_true] at h3
  have h4 := h3 p012 (List.mem_range.mpr (by omega)) pCr (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [Nat.ble_eq, hrem])] at h4
  rw [if_neg (by simp [Nat.ble_eq, hcw1, hcw2, hcy])] at h4
  exact h4

/-- Helper: unpack `chkVC0_ok` for `c0`. -/
private lemma hitVC0_of {wA yA p012 : Nat}
    (hwA : wA ≤ 3) (hyA : yA ≤ 6) (hpar : (wA + yA) % 2 = 0)
    (hp012 : 2 * p012 ≤ wA) (hrem : wA - 2 * p012 ≤ yA) :
    hitVC0 (mkV5 wA yA p012) = true := by
  have h := chkVC0_ok
  unfold chkVC0 at h
  simp only [List.all_eq_true] at h
  have h1 := h wA (List.mem_range.mpr (by omega)) yA (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [hpar])] at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 p012 (List.mem_range.mpr (by omega))
  rw [if_neg (by simp [Nat.ble_eq, hrem])] at h2
  exact h2

/-- Core `Y-Y` `F`-pair characterization: every `({y1, y2}, f) ∈ A` with `y1, y2 ∈ Y, f ∈ F_cols`
    has `rdeg y1 = 5, rdeg y2 = 5, uO y1 = 2, uO y2 = 2, td y1 ≥ 1, td y2 ≥ 1`, and opposite `uc0`. -/
private lemma suba2_yy_f_pair_props {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x)
    {y1 y2 : V} {f : I} (hy1 : y1 ∈ nb (remaining M A) x) (hy2 : y2 ∈ nb (remaining M A) x)
    (hy12 : y1 ≠ y2) (hf : f ∉ ({F.i0, F.i1, F.i2, F.i3} : Finset I))
    (hp : (({y1, y2} : B), f) ∈ A) :
    let F_cols : Finset I := univ \ {F.i0, F.i1, F.i2, F.i3}
    rdeg M A y1 = 5 ∧ rdeg M A y2 = 5 ∧
    uOOf F_cols c A y1 = 2 ∧ uOOf F_cols c A y2 = 2 ∧
    1 ≤ td M y1 ∧ 1 ≤ td M y2 ∧
    (F.i3 ∈ used c A y1 ↔ F.i3 ∉ used c A y2) ∧
    (∀ col : I, col ∈ used c A y1 ∨ col ∈ used c A y2) := by
  intro F_cols
  have hxy1 : ({x, y1} : B) ∈ remaining M A := mem_nb.mp hy1
  have hxy2 : ({x, y2} : B) ∈ remaining M A := mem_nb.mp hy2
  have hne1 : x ≠ y1 := mem_pair_ne (mem_sdiff.mp hxy1).1
  have hne2 : x ≠ y2 := mem_pair_ne (mem_sdiff.mp hxy2).1
  have hfx : f ∉ used c A x := by rw [suba2_used_x hc hA hacx htdx F]; exact hf
  have hp21 : (({y2, y1} : B), f) ∈ A := by
    have : (({y2, y1} : B), f) = (({y1, y2} : B), f) := Prod.ext (Finset.pair_comm y2 y1) rfl
    rw [this]; exact hp
  have hr2 : 5 ≤ rdeg M A y2 := suba2_f_pair_rdeg_ge5 hA hmin hne2 hrx hxy1 hp hfx
  have hr1 : 5 ≤ rdeg M A y1 := suba2_f_pair_rdeg_ge5 hA hmin hne1 hrx hxy2 hp21 hfx
  have hcov : ∀ col : I, col ∈ used c A y1 ∨ col ∈ used c A y2 := fun col => by
    by_cases h1 : col ∈ used c A y1
    · exact Or.inl h1
    · exact Or.inr (suba2_f_pair_cov_all hA hmin hne1 hne2 hy12 hxy1 hp hfx h1)
  have hFsub : ∀ y ∈ nb (remaining M A) x, F_cols ⊆ used c A y := fun y hy j hj =>
    suba2_full_Y hc hA hmin hacx htdx F hy (mem_sdiff.mp hj).2
  have huF3 : ∀ y ∈ nb (remaining M A) x, uFOf F_cols c A y = 3 := fun y hy => by
    unfold uFOf
    rw [inter_eq_right.mpr (hFsub y hy)]
    have h4 : ({F.i0, F.i1, F.i2, F.i3} : Finset I).card = 4 := by
      simp [F.hi01, F.hi02, F.hi03, F.hi12, F.hi13, F.hi23]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  have hru_le7 : ∀ y ∈ nb (remaining M A) x, rdeg M A y + uOOf F_cols c A y + td M y ≤ 8 := fun y hy => by
    have hsp := residual_split hA y
    have hdb := d_bound hM y
    have hu := uF_add_uO hA hc F_cols y
    have hf3 := huF3 y hy
    omega
  have huO_sum : 4 ≤ uOOf F_cols c A y1 + uOOf F_cols c A y2 := by
    have hun : ({F.i0, F.i1, F.i2, F.i3} : Finset I) ⊆ (used c A y1 \ F_cols) ∪ (used c A y2 \ F_cols) := by
      intro j hj
      have hjF : j ∉ F_cols := fun h => (mem_sdiff.mp h).2 hj
      rcases hcov j with h1 | h2
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, hjF⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, hjF⟩)
    have h4 : ({F.i0, F.i1, F.i2, F.i3} : Finset I).card = 4 := by
      simp [F.hi01, F.hi02, F.hi03, F.hi12, F.hi13, F.hi23]
    have hle := (card_le_card hun).trans (card_union_le _ _)
    rw [h4] at hle; exact hle
  have hpd_le9 : ∀ y, rdeg M A y + ac A y ≤ 9 := fun y => by
    have := residual_split hA y
    have hpe : pd M y = pairDegree M y := by simp only [pd, PairDegree, Pairs, filter_filter]
    have := QuadCore.upper hM y; omega
  have hb1 := hru_le7 y1 hy1; have hb2 := hru_le7 y2 hy2
  have hu1 := uF_add_uO hA hc F_cols y1; have hu2 := uF_add_uO hA hc F_cols y2
  have hf1 := huF3 y1 hy1; have hf2 := huF3 y2 hy2
  have hp1 := hpd_le9 y1; have hp2 := hpd_le9 y2
  have htd1_pos : 1 ≤ td M y1 := by omega
  have htd2_pos : 1 ≤ td M y2 := by omega
  have hr1_eq : rdeg M A y1 = 5 := by omega
  have hr2_eq : rdeg M A y2 = 5 := by omega
  have huO1_eq : uOOf F_cols c A y1 = 2 := by omega
  have huO2_eq : uOOf F_cols c A y2 = 2 := by omega
  have hdisj : Disjoint (used c A y1 \ F_cols) (used c A y2 \ F_cols) := by
    have hun_sub : (used c A y1 \ F_cols) ∪ (used c A y2 \ F_cols) ⊆ {F.i0, F.i1, F.i2, F.i3} := by
      intro j hj; by_contra hnot
      have hjF : j ∈ F_cols := mem_sdiff.mpr ⟨mem_univ j, hnot⟩
      rcases mem_union.mp hj with h | h <;> exact (mem_sdiff.mp h).2 hjF
    have h4 : ({F.i0, F.i1, F.i2, F.i3} : Finset I).card = 4 := by
      simp [F.hi01, F.hi02, F.hi03, F.hi12, F.hi13, F.hi23]
    have hle4 : ((used c A y1 \ F_cols) ∪ (used c A y2 \ F_cols)).card ≤ 4 :=
      (card_le_card hun_sub).trans (Nat.le_of_eq h4)
    have hge4 : 4 ≤ ((used c A y1 \ F_cols) ∪ (used c A y2 \ F_cols)).card := by
      have hun : ({F.i0, F.i1, F.i2, F.i3} : Finset I) ⊆ (used c A y1 \ F_cols) ∪ (used c A y2 \ F_cols) := by
        intro j hj
        have hjF : j ∉ F_cols := fun h => (mem_sdiff.mp h).2 hj
        rcases hcov j with h1 | h2
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, hjF⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, hjF⟩)
      exact (Nat.le_of_eq h4.symm).trans (card_le_card hun)
    have hiu := card_union_add_card_inter (used c A y1 \ F_cols) (used c A y2 \ F_cols)
    have hinter0 : ((used c A y1 \ F_cols) ∩ (used c A y2 \ F_cols)).card = 0 := by
      change _ = uOOf F_cols c A y1 + uOOf F_cols c A y2 at hiu; omega
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hinter0)
  have hc0_iff : F.i3 ∈ used c A y1 ↔ F.i3 ∉ used c A y2 := by
    have h3notF : F.i3 ∉ F_cols := fun h => (mem_sdiff.mp h).2 (by simp)
    constructor
    · intro h1 h2
      exact disjoint_left.mp hdisj (mem_sdiff.mpr ⟨h1, h3notF⟩) (mem_sdiff.mpr ⟨h2, h3notF⟩)
    · intro h2; exact (hcov F.i3).resolve_right h2
  exact ⟨hr1_eq, hr2_eq, huO1_eq, huO2_eq, htd1_pos, htd2_pos, hc0_iff, hcov⟩

end SubA2Setup

/- === SubA2Bundle === -/

/- Graph-to-VRec/scalar bundle for SubA2 c0=1: extracts `v3, v4, v5`, `sc : Fin 21 → Nat`,
    proves `hg0..hg5` and `bucketValid`. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

/-- Helper: color-specific assigned pairs NOT containing `x`. -/
private def ApNoX (A : Assign) (x : V) (j : I) : Finset Entry :=
  A.filter fun p => p.2 = j ∧ x ∉ p.1

/-- Helper: exact graph-derived specification for an `F`-color `f ∈ F_cols`. -/
private def v3Spec {L M : S} {c : Paint M 7} {A : Assign} {x : V}
    (F : SubA2Frame L M c A x) (f : I) (r : V3Rec) : Prop :=
  let W012 : B := {F.w0, F.w1, F.w2}
  let W34 : B := {F.w3, F.w4}
  let Y := nb (remaining M A) x
  let Ts := cblk c f
  let Ps := ApNoX A x f
  let ny4 := (Ts.filter fun T => (T.1 ∩ Y).card = 4).card
  let ny3 := (Ts.filter fun T => (T.1 ∩ Y).card = 3).card
  r.b = (W34.filter fun w => f ∈ used c A w).card ∧
  r.Lf = csz c f ∧
  r.qf = (Ts.filter fun T => T.1.card = 4).card ∧
  r.wT = (∑ T ∈ Ts, (T.1 ∩ W012).card) + (∑ T ∈ Ts, (T.1 ∩ W34).card) ∧
  r.w34t = ∑ T ∈ Ts, (T.1 ∩ W34).card ∧
  r.qW012 = ∑ T ∈ Ts.filter (fun T => T.1.card = 4), (T.1 ∩ W012).card ∧
  r.qW34 = ∑ T ∈ Ts.filter (fun T => T.1.card = 4), (T.1 ∩ W34).card ∧
  r.pWW = (Ps.filter fun p => (p.1 ∩ W012).card = 2).card +
          (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card ∧
  r.cw012 = (∑ T ∈ Ts, c2n (T.1 ∩ W012).card) + (Ps.filter fun p => (p.1 ∩ W012).card = 2).card ∧
  r.cwCr = (∑ T ∈ Ts, (T.1 ∩ W012).card * (T.1 ∩ W34).card) +
           (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card ∧
  r.k6wt = (if ny4 = 1 then 3 else if 2 ≤ ny3 then 4 else ny3) ∧
  r.ewy012 = (∑ T ∈ Ts, (T.1 ∩ W012).card * (T.1 ∩ Y).card) +
             (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card ∧
  r.ewy34 = (∑ T ∈ Ts, (T.1 ∩ W34).card * (T.1 ∩ Y).card) ∧
  r.py1 = (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card ∧
  r.py3 = 0 ∧
  r.cw012t = ∑ T ∈ Ts, c2n (T.1 ∩ W012).card ∧
  r.cwCrt = ∑ T ∈ Ts, (T.1 ∩ W012).card * (T.1 ∩ W34).card ∧
  r.cyt ≤ ∑ T ∈ Ts, c2n (T.1 ∩ Y).card

/-- Helper: exact graph-derived specification for an `O`-color `o ∈ O_cols`. -/
private def v4Spec {L M : S} {c : Paint M 7} {A : Assign} {x : V}
    (F : SubA2Frame L M c A x) (o : I) (r : V4Rec) : Prop :=
  let W012 : B := {F.w0, F.w1, F.w2}
  let W34 : B := {F.w3, F.w4}
  let Y := nb (remaining M A) x
  let Ts := cblk c o
  let Ps := ApNoX A x o
  let ny4 := (Ts.filter fun T => (T.1 ∩ Y).card = 4).card
  let ny3 := (Ts.filter fun T => (T.1 ∩ Y).card = 3).card
  r.k = csz c o ∧
  r.q = (Ts.filter fun T => T.1.card = 4).card ∧
  r.wT = (∑ T ∈ Ts, (T.1 ∩ W012).card) + (∑ T ∈ Ts, (T.1 ∩ W34).card) ∧
  r.qW012 = ∑ T ∈ Ts.filter (fun T => T.1.card = 4), (T.1 ∩ W012).card ∧
  r.qW34 = ∑ T ∈ Ts.filter (fun T => T.1.card = 4), (T.1 ∩ W34).card ∧
  r.wA = (∑ p ∈ Ps, (p.1 ∩ W012).card) + (∑ p ∈ Ps, (p.1 ∩ W34).card) ∧
  r.yA = ∑ p ∈ Ps, (p.1 ∩ Y).card ∧
  r.cw012 = (∑ T ∈ Ts, c2n (T.1 ∩ W012).card) + (Ps.filter fun p => (p.1 ∩ W012).card = 2).card ∧
  r.cwCr = (∑ T ∈ Ts, (T.1 ∩ W012).card * (T.1 ∩ W34).card) +
           (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card ∧
  r.w34t = ∑ T ∈ Ts, (T.1 ∩ W34).card ∧
  r.wA34 = ∑ p ∈ Ps, (p.1 ∩ W34).card ∧
  r.ewy012 = (∑ T ∈ Ts, (T.1 ∩ W012).card * (T.1 ∩ Y).card) +
             (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card ∧
  r.ewy34 = (∑ T ∈ Ts, (T.1 ∩ W34).card * (T.1 ∩ Y).card) +
            (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card ∧
  r.k6wt = (if ny4 = 1 then 3 else if 2 ≤ ny3 then 4 else ny3) ∧
  r.cw012t = ∑ T ∈ Ts, c2n (T.1 ∩ W012).card ∧
  r.cwCrt = ∑ T ∈ Ts, (T.1 ∩ W012).card * (T.1 ∩ W34).card ∧
  r.cy ≤ (∑ T ∈ Ts, c2n (T.1 ∩ Y).card) + (Ps.filter fun p => (p.1 ∩ Y).card = 2).card

/-- Helper: exact graph-derived specification for `c0 = F.i3`. -/
private def v5Spec {L M : S} {c : Paint M 7} {A : Assign} {x : V}
    (F : SubA2Frame L M c A x) (r : V5Rec) : Prop :=
  let W012 : B := {F.w0, F.w1, F.w2}
  let Y := nb (remaining M A) x
  let Ps := ApNoX A x F.i3
  r.wA = ∑ p ∈ Ps, (p.1 ∩ W012).card ∧
  r.yA = ∑ p ∈ Ps, (p.1 ∩ Y).card ∧
  r.cw012 = (Ps.filter fun p => (p.1 ∩ W012).card = 2).card ∧
  r.cwCr = 0 ∧
  r.ewy012 = (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card ∧
  r.cy ≤ (Ps.filter fun p => (p.1 ∩ Y).card = 2).card

/-- Helper: `cblk c j` hits `W34` at least once for any `j ≠ F.i3` when `csz c F.i3 = 1`. -/
private lemma suba2_c01_hit_W34 {L M : S} (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) {c : Paint M 7} (hc : Proper c)
    {A : Assign} {x : V} (F : SubA2Frame L M c A x) (hcsz1 : csz c F.i3 = 1)
    {j : I} (hj : j ≠ F.i3) :
    1 ≤ ∑ T ∈ cblk c j, (T.1 ∩ ({F.w3, F.w4} : B)).card := by
  have hcblk3 : cblk c F.i3 = {F.Tx} := by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
    have hTxm : F.Tx ∈ cblk c F.i3 := mem_filter.mpr ⟨mem_attach _ _, F.hTxc⟩
    rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]
  obtain ⟨v, hv⟩ := k7_color_adj_of_no6 hc hno6 j F.i3 hj
  obtain ⟨hvj, hv3⟩ := mem_inter.mp hv
  obtain ⟨T, hvT, hTc⟩ := mem_tc.mp (mem_cover_iff.mp hvj)
  obtain ⟨U, hvU, hUc⟩ := mem_tc.mp (mem_cover_iff.mp hv3)
  have hUm : U ∈ cblk c F.i3 := mem_filter.mpr ⟨mem_attach _ _, hUc⟩
  rw [hcblk3, mem_singleton] at hUm; subst hUm
  have hTm : T ∈ cblk c j := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
  rw [F.hTx_eq] at hvU
  have hvW34 : v ∈ ({F.w3, F.w4} : B) := by
    rcases (show v = x ∨ v = F.w3 ∨ v = F.w4 by simpa using hvU) with rfl | rfl | rfl
    · exact (F.hx_not j hj T hTm hvT).elim
    · simp
    · simp
  have hpos : 1 ≤ (T.1 ∩ ({F.w3, F.w4} : B)).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvT, hvW34⟩⟩
  exact hpos.trans (single_le_sum (f := fun T : ↑(Triples M) => (T.1 ∩ ({F.w3, F.w4} : B)).card) (fun _ _ => Nat.zero_le _) hTm)

/-- Helper: every `j` covers `(U.filter (fun v => j ∈ used c A v)).card` vertices of `U`. -/
private lemma suba2_color_used_card {M : S} {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (j : I) (U : Finset V) :
    (U.filter fun v => j ∈ used c A v).card =
      (∑ T ∈ cblk c j, (T.1 ∩ U).card) + (∑ p ∈ A.filter (fun p => p.2 = j), (p.1 ∩ U).card) := by
  have heq : U.filter (fun v => j ∈ used c A v) =
      (cblk c j).biUnion (fun T => T.1 ∩ U) ∪ (A.filter fun p => p.2 = j).biUnion (fun p => p.1 ∩ U) := by
    ext v; simp only [mem_filter, mem_union, mem_biUnion, mem_inter, used, mem_tc, mem_pc, cblk, mem_attach, true_and]
    constructor
    · rintro ⟨hvU, ⟨T, hvT, hTc⟩ | ⟨p, hpA, hvp, hpc⟩⟩
      · exact Or.inl ⟨T, hTc, hvT, hvU⟩
      · exact Or.inr ⟨p, ⟨hpA, hpc⟩, hvp, hvU⟩
    · rintro (⟨T, hTc, hvT, hvU⟩ | ⟨p, ⟨hpA, hpc⟩, hvp, hvU⟩)
      · exact ⟨hvU, Or.inl ⟨T, hvT, hTc⟩⟩
      · exact ⟨hvU, Or.inr ⟨p, hpA, hvp, hpc⟩⟩
  rw [heq]
  exact suba2_color_cover_card hc hA j (cblk c j) (fun T hT => (mem_filter.mp hT).2)
    (A.filter fun p => p.2 = j) (fun p hp => mem_filter.mp hp) U

/-- Helper: linear packing bounds for a single color `j`. -/
private lemma suba2_cblk_pack_bounds {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A) {x : V} (hrx : rdeg M A x = 6)
    (F : SubA2Frame L M c A x) (j : I) :
    let W012 : B := {F.w0, F.w1, F.w2}
    let W34 : B := {F.w3, F.w4}
    let Y := nb (remaining M A) x
    let Ts := cblk c j
    let Ps := ApNoX A x j
    (∑ T ∈ Ts, c2n (T.1 ∩ W012).card) + (Ps.filter fun p => (p.1 ∩ W012).card = 2).card ≤ 3 ∧
    (∑ T ∈ Ts, (T.1 ∩ W012).card * (T.1 ∩ W34).card) +
      (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card ≤ 6 ∧
    (∑ T ∈ Ts, c2n (T.1 ∩ Y).card) + (Ps.filter fun p => (p.1 ∩ Y).card = 2).card ≤ 15 := by
  intro W012 W34 Y Ts Ps
  have hPsA : Ps ⊆ A := fun p hp => (mem_filter.mp hp).1
  have hPsx : ∀ p ∈ Ps, x ∉ p.1 := fun p hp => (mem_filter.mp hp).2.2
  have hPsub : Ps ⊆ A.filter (fun p => p.2 = j) := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hps := suba2_pairs_summary hL hM hA F Ps hPsA hPsx
  have hdisj012_34 : Disjoint W012 W34 := by
    rw [disjoint_left]; intro v h1 h2
    simp only [W012, W34, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
    · exact F.hw03 h
    · exact F.hw04 h
    · exact F.hw13 h
    · exact F.hw14 h
    · exact F.hw23 h
    · exact F.hw24 h
  have hW012_c : W012.card = 3 := by simp [W012, F.hw01, F.hw02, F.hw12]
  have hW34_c : W34.card = 2 := by simp [W34, F.hw34]
  have hY_c : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hbound : ∀ (fn : B → Nat) (ub : Nat), (∑ b ∈ M, fn b ≤ ub) →
      (∑ T ∈ Ts, fn T.1) + (∑ p ∈ Ps, fn p.1) ≤ ub := fun fn ub hub => by
    have hsp := suba2_sum_M_split hL hM hA fn
    have h1 : ∑ T ∈ Ts, fn T.1 ≤ ∑ k : I, ∑ T ∈ cblk c k, fn T.1 :=
      single_le_sum (f := fun k : I => ∑ T ∈ cblk c k, fn T.1) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 : ∑ p ∈ Ps, fn p.1 ≤ ∑ k : I, ∑ p ∈ A.filter (fun p => p.2 = k), fn p.1 :=
      (sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => Nat.zero_le _).trans
        (single_le_sum (f := fun k : I => ∑ p ∈ A.filter (fun p => p.2 = k), fn p.1) (fun _ _ => Nat.zero_le _) (mem_univ j))
    omega
  have hb1 := hbound (fun b => c2 (b ∩ W012).card) 3 (by simpa [hW012_c, c2] using lin_pack_within hL hM W012)
  have hb2 := hbound (fun b => (b ∩ W012).card * (b ∩ W34).card) 6 (by simpa [hW012_c, hW34_c] using lin_pack_cross hL hM hdisj012_34)
  have hb3 := hbound (fun b => c2 (b ∩ Y).card) 15 (by simpa [hY_c, c2] using lin_pack_within hL hM Y)
  have hc2eq : ∀ n, c2n n = c2 n := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [W012, Ts, Ps] at hb1 ⊢; rw [← hps.2.2.2.1]; simpa only [hc2eq] using hb1
  · dsimp only [W012, W34, Ts, Ps] at hb2 ⊢; rw [← hps.2.2.2.2.1]; exact hb2
  · dsimp only [Y, Ts, Ps] at hb3 ⊢; rw [← hps.2.2.2.2.2.1]; simpa only [hc2eq] using hb3

/-- Extract a witness `r ∈ vFAll` satisfying `v3Spec F f r` for any `f ∈ F_cols`. -/
private lemma extract_v3 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hb0 : ∀ (D : Assign), Valid c D → (∀ G, Valid c G → phi M D ≤ phi M G) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v → ∀ f : I, f ∉ used c D v → f ∈ used c D w)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (F : SubA2Frame L M c A x) (hcsz1 : csz c F.i3 = 1)
    {f : I} (hf : f ∉ ({F.i0, F.i1, F.i2, F.i3} : Finset I)) :
    ∃ r ∈ vFAll, v3Spec F f r := by
  let W012 : B := {F.w0, F.w1, F.w2}
  let W34 : B := {F.w3, F.w4}
  let Y := nb (remaining M A) x
  let Ts := cblk c f
  let Ps := ApNoX A x f
  have hf3 : f ≠ F.i3 := fun h => hf (by simp [h])
  have hfx : f ∉ used c A x := by rw [suba2_used_x hc hA hacx htdx F]; exact hf
  have hPs_eq : Ps = A.filter (fun p => p.2 = f) := by
    ext p; simp only [Ps, ApNoX, mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
  have hPsA : Ps ⊆ A := fun p hp => (mem_filter.mp hp).1
  have hPsx : ∀ p ∈ Ps, x ∉ p.1 := fun p hp => (mem_filter.mp hp).2.2
  have hps := suba2_pairs_summary hL hM hA F Ps hPsA hPsx
  have hcsz_ge1 : 1 ≤ csz c f := hpos f
  have hcsz_info := suba2_c01_csz hM hno6 hc hbal F.hTx_eq F.hTxc hcsz1 F.hx_not
  have hcsz_le2 : csz c f ≤ 2 := hcsz_info.2.2.2.2 f hf3
  have hhitW34 := suba2_c01_hit_W34 hM hno6 hc F hcsz1 hf3
  have hpack := suba2_cblk_pack_bounds hL hM hA hrx F f
  have hY6 : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hk6_all := suba2_k6_wt_bound hL hM hc hY6
  have hk6_f := hk6_all.1 f
  have hcovW012 : (∑ T ∈ Ts, (T.1 ∩ W012).card) + (∑ p ∈ Ps, (p.1 ∩ W012).card) = 3 := by
    have h1 := suba2_color_used_card hc hA f W012
    rw [← hPs_eq] at h1
    have hall : W012.filter (fun w => f ∈ used c A w) = W012 := filter_true_of_mem fun w hw =>
      suba2_full_W012 hc hA hmin hb0 hrx hacx htdx F hw hf
    rw [hall] at h1; have hW3 : W012.card = 3 := by simp [W012, F.hw01, F.hw02, F.hw12]
    dsimp only [Ts] at *; omega
  have hcovY : (∑ T ∈ Ts, (T.1 ∩ Y).card) + (∑ p ∈ Ps, (p.1 ∩ Y).card) = 6 := by
    have h1 := suba2_color_used_card hc hA f Y
    rw [← hPs_eq] at h1
    have hall : Y.filter (fun y => f ∈ used c A y) = Y := filter_true_of_mem fun y hy =>
      suba2_full_Y hc hA hmin hacx htdx F hy hf
    rw [hall, hY6] at h1; dsimp only [Ts] at *; omega
  let b := (W34.filter fun w => f ∈ used c A w).card
  have hcovW34 : (∑ T ∈ Ts, (T.1 ∩ W34).card) + (∑ p ∈ Ps, (p.1 ∩ W34).card) = b := by
    have h1 := suba2_color_used_card hc hA f W34; rw [← hPs_eq] at h1; exact h1.symm
  have hb_le2 : b ≤ 2 := (card_filter_le _ _).trans (by simp [W34, F.hw34])
  have hpy3_0 : (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro p hp ⟨h34, hY1⟩
    obtain ⟨w, hw⟩ := card_eq_one.mp h34
    obtain ⟨y, hy⟩ := card_eq_one.mp hY1
    have hwP : w ∈ p.1 := (mem_inter.mp (hw ▸ mem_singleton_self w)).1
    have hw34 : w ∈ W34 := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
    have hyP : y ∈ p.1 := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
    have hyY : y ∈ Y := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
    have hwy : w ≠ y := fun h => by
      have hW : w ∈ (univ : Finset V) \ insert x (nb (remaining M A) x) := by
        rw [F.hWeq]
        simp only [W34, mem_insert, mem_singleton] at hw34 ⊢
        rcases hw34 with h3 | h4
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
      exact (mem_sdiff.mp hW).2 (mem_insert_of_mem (h ▸ hyY))
    have hp_eq : p.1 = {y, w} := by
      have hsub : ({y, w} : B) ⊆ p.1 := insert_subset hyP (singleton_subset_iff.mpr hwP)
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwy.symm, pair2 (hA.1 p (hPsA hp)).1])).symm
    have hpA' : (({y, w} : B), f) ∈ A := by
      have heq : (({y, w} : B), f) = p := Prod.ext hp_eq.symm (mem_filter.mp hp).2.1.symm
      rw [heq]; exact hPsA hp
    have hxw : x ≠ w := by
      rcases (show w = F.w3 ∨ w = F.w4 by simpa [W34] using hw34) with rfl | rfl
      · exact F.hw3x.symm
      · exact F.hw4x.symm
    have htdw : 3 ≤ td M w := by
      rcases (show w = F.w3 ∨ w = F.w4 by simpa [W34] using hw34) with rfl | rfl
      · exact hcsz_info.1
      · exact hcsz_info.2.1
    exact suba2_w34_y_f_false hM hA hmin hxw hrx htdw (mem_nb.mp hyY) hpA' hfx
  have hT_props : ∀ T ∈ Ts, (T.1.card = 3 ∨ T.1.card = 4) ∧ (T.1 ∩ W34).card ≤ 1 ∧
      T.1.card = (T.1 ∩ W012).card + (T.1 ∩ W34).card + (T.1 ∩ Y).card := fun T hT => by
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hxT : x ∉ T.1 := F.hx_not f hf3 T hT
    exact ⟨by omega, suba2_block_le1_W34 hL hM F (mem_filter.mp T.2).1 hxT, suba2_block_card_split F hxT⟩
  let p012 := (Ps.filter fun p => (p.1 ∩ W012).card = 2).card
  let pCr := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card
  let py1 := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card
  let pyy := (Ps.filter fun p => (p.1 ∩ Y).card = 2).card
  have hsum_w012 : ∑ p ∈ Ps, (p.1 ∩ W012).card = 2 * p012 + pCr + py1 := hps.1
  have hsum_w34 : ∑ p ∈ Ps, (p.1 ∩ W34).card = pCr := by
    have h1 : ∑ p ∈ Ps, (p.1 ∩ W34).card = pCr + (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card := hps.2.1
    omega
  have hsum_y : ∑ p ∈ Ps, (p.1 ∩ Y).card = py1 + 2 * pyy := by
    have h1 : ∑ p ∈ Ps, (p.1 ∩ Y).card = py1 + (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card + 2 * pyy := hps.2.2.1
    omega
  have hcsz_cases : csz c f = 1 ∨ csz c f = 2 := by omega
  rcases hcsz_cases with h1 | h2
  · obtain ⟨T1, hT1_eq⟩ := card_eq_one.mp h1
    have hTs_eq : cblk c f = {T1} := hT1_eq
    have hT1m : T1 ∈ Ts := by rw [show Ts = {T1} from hT1_eq]; simp
    obtain ⟨hs1, ha1_le, hsp1⟩ := hT_props T1 hT1m
    let s1 := T1.1.card; let w1 := (T1.1 ∩ W012).card; let a1 := (T1.1 ∩ W34).card; let y1 := (T1.1 ∩ Y).card
    have hy1_eq : y1 = s1 - w1 - a1 := by omega
    have hhitW34' : 1 ≤ a1 := by simpa [hTs_eq, a1, W34] using hhitW34
    have hcovW012' : w1 + (∑ p ∈ Ps, (p.1 ∩ W012).card) = 3 := by simpa [Ts, hTs_eq, w1] using hcovW012
    have hcovW34' : a1 + (∑ p ∈ Ps, (p.1 ∩ W34).card) = b := by simpa [Ts, hTs_eq, a1] using hcovW34
    have hcovY' : y1 + (∑ p ∈ Ps, (p.1 ∩ Y).card) = 6 := by simpa [Ts, hTs_eq, y1] using hcovY
    have hhit : hitVF (mkV3_1 b s1 w1 a1 p012) = true := by
      refine hitVF_of_1 (by omega) hs1 (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (by omega) (by omega)
        (by simpa [mkV3_1, hTs_eq, w1, W012, Ps, p012] using hpack.1)
        (by have hpcr_eq : pCr = b - a1 := by omega
            simpa [mkV3_1, hTs_eq, w1, a1, W012, W34, Ps, pCr, hpcr_eq] using hpack.2.1)
        (by have hle := hpack.2.2; simp only [hTs_eq, sum_singleton] at hle
            change c2n y1 + pyy ≤ 15 at hle
            simp only [mkV3_1, ← hy1_eq]; omega)
    obtain ⟨r, hr_mem, hr⟩ := exists_of_hitVF hhit
    refine ⟨r, hr_mem, ?_⟩
    have hpcr_eq : pCr = b - a1 := by omega
    have hpy1_eq : py1 = (3 - w1) - 2 * p012 - (b - a1) := by omega
    have hq_eq : ((cblk c f).filter fun T => T.1.card = 4).card = if s1 == 4 then 1 else 0 := by
      rw [hTs_eq, card_filter, sum_singleton]; by_cases h4 : T1.1.card = 4 <;> simp [s1, h4]
    have hq0_eq : (∑ T ∈ (cblk c f).filter (fun T => T.1.card = 4), (T.1 ∩ W012).card) = if s1 == 4 then w1 else 0 := by
      rw [hTs_eq, sum_filter, sum_singleton]; by_cases h4 : T1.1.card = 4 <;> simp [s1, w1, h4]
    have hq3_eq : (∑ T ∈ (cblk c f).filter (fun T => T.1.card = 4), (T.1 ∩ W34).card) = if s1 == 4 then a1 else 0 := by
      rw [hTs_eq, sum_filter, sum_singleton]; by_cases h4 : T1.1.card = 4 <;> simp [s1, a1, h4]
    have hny4_eq : ((cblk c f).filter fun T => (T.1 ∩ Y).card = 4).card = if y1 == 4 then 1 else 0 := by
      rw [hTs_eq, card_filter, sum_singleton]; by_cases h4 : (T1.1 ∩ Y).card = 4 <;> simp [y1, h4]
    have hny3_eq : ((cblk c f).filter fun T => (T.1 ∩ Y).card = 3).card = if y1 == 3 then 1 else 0 := by
      rw [hTs_eq, card_filter, sum_singleton]; by_cases h3 : (T1.1 ∩ Y).card = 3 <;> simp [y1, h3]
    refine ⟨hr.1, by rw [hr.2.1, h1]; rfl, by rw [hr.2.2.1, hq_eq]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hr.2.2.2.1, mkV3_1, hTs_eq, w1, a1, W012, W34]
    · simp [hr.2.2.2.2.1, mkV3_1, hTs_eq, a1, W34]
    · rw [hr.2.2.2.2.2.1, hq0_eq]; rfl
    · rw [hr.2.2.2.2.2.2.1, hq3_eq]; rfl
    · simp [hr.2.2.2.2.2.2.2.1, mkV3_1, ← hpcr_eq]; rfl
    · simp [hr.2.2.2.2.2.2.2.2.1, mkV3_1, hTs_eq, w1, W012]; rfl
    · simp [hr.2.2.2.2.2.2.2.2.2.1, mkV3_1, hTs_eq, w1, a1, W012, W34, ← hpcr_eq]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.2.1, hny4_eq, hny3_eq]; simp [mkV3_1, ← hy1_eq]
      by_cases h4 : y1 = 4 <;> by_cases h3 : y1 = 3 <;> simp [h4, h3] <;> omega
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.1, mkV3_1, hTs_eq, w1, W012, ← hy1_eq, ← hpy1_eq]; rfl
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV3_1, hTs_eq, a1, W34, ← hy1_eq]; exact Or.inl rfl
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV3_1, ← hpy1_eq]; rfl
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV3_1, hTs_eq, w1, W012]
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV3_1, hTs_eq, w1, a1, W012, W34]
    · simpa [mkV3_1, hTs_eq, ← hy1_eq, Y, Ps, pyy] using hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · obtain ⟨T1, T2, hne12, hT12_eq⟩ := card_eq_two.mp h2
    have hTs_eq : cblk c f = {T1, T2} := hT12_eq
    have hT1m : T1 ∈ Ts := by rw [show Ts = {T1, T2} from hT12_eq]; simp
    have hT2m : T2 ∈ Ts := by rw [show Ts = {T1, T2} from hT12_eq]; simp
    obtain ⟨hs1, ha1_le, hsp1⟩ := hT_props T1 hT1m
    obtain ⟨hs2, ha2_le, hsp2⟩ := hT_props T2 hT2m
    let s1 := T1.1.card; let w1 := (T1.1 ∩ W012).card; let a1 := (T1.1 ∩ W34).card; let y1 := (T1.1 ∩ Y).card
    let s2 := T2.1.card; let w2 := (T2.1 ∩ W012).card; let a2 := (T2.1 ∩ W34).card; let y2 := (T2.1 ∩ Y).card
    have hy1_eq : y1 = s1 - w1 - a1 := by omega
    have hy2_eq : y2 = s2 - w2 - a2 := by omega
    have hny4_eq : ((cblk c f).filter fun T => (T.1 ∩ Y).card = 4).card =
        (if y1 == 4 then 1 else 0) + (if y2 == 4 then 1 else 0) := by
      rw [card_filter, hTs_eq, sum_pair hne12]; simp [y1, y2]
    have hny3_eq : ((cblk c f).filter fun T => (T.1 ∩ Y).card = 3).card =
        (if y1 == 3 then 1 else 0) + (if y2 == 3 then 1 else 0) := by
      rw [card_filter, hTs_eq, sum_pair hne12]; simp [y1, y2]
    have hsw0 : ∑ T ∈ cblk c f, (T.1 ∩ W012).card = w1 + w2 := by rw [hTs_eq, sum_pair hne12]
    have hsw3 : ∑ T ∈ cblk c f, (T.1 ∩ W34).card = a1 + a2 := by rw [hTs_eq, sum_pair hne12]
    have hsy : ∑ T ∈ cblk c f, (T.1 ∩ Y).card = y1 + y2 := by rw [hTs_eq, sum_pair hne12]
    have hhitW34' : 1 ≤ a1 + a2 := by rw [← hsw3]; exact hhitW34
    have hcovW012' : w1 + w2 + (∑ p ∈ Ps, (p.1 ∩ W012).card) = 3 := by rw [← hsw0]; exact hcovW012
    have hcovW34' : a1 + a2 + (∑ p ∈ Ps, (p.1 ∩ W34).card) = b := by rw [← hsw3]; exact hcovW34
    have hcovY' : y1 + y2 + (∑ p ∈ Ps, (p.1 ∩ Y).card) = 6 := by rw [← hsy]; exact hcovY
    have hpcr_eq : pCr = b - (a1 + a2) := by omega
    have hpy1_eq : py1 = (3 - (w1 + w2)) - 2 * p012 - (b - (a1 + a2)) := by omega
    have hhit : hitVF (mkV3_2 b s1 w1 a1 s2 w2 a2 p012) = true := by
      refine hitVF_of_2 (by omega) hs1 (by omega) (by omega) (by omega) hs2 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [← hy1_eq, ← hy2_eq, ← hny4_eq, ← hny3_eq]; exact ⟨hk6_f.1, hk6_f.2.1⟩)
        (by omega) (by omega) (by omega)
        (by have h := hpack.1; rw [hTs_eq, sum_pair hne12] at h; simpa [mkV3_2, w1, w2, W012, Ps, p012] using h)
        (by have h := hpack.2.1; rw [hTs_eq, sum_pair hne12] at h; simpa [mkV3_2, w1, w2, a1, a2, W012, W34, Ps, pCr, ← hpcr_eq] using h)
        (by have h := hpack.2.2; rw [hTs_eq, sum_pair hne12] at h
            change c2n y1 + c2n y2 + pyy ≤ 15 at h
            simp only [mkV3_2, ← hy1_eq, ← hy2_eq]; omega)
    obtain ⟨r, hr_mem, hr⟩ := exists_of_hitVF hhit
    refine ⟨r, hr_mem, ?_⟩
    have hq_eq : ((cblk c f).filter fun T => T.1.card = 4).card =
        (if s1 == 4 then 1 else 0) + (if s2 == 4 then 1 else 0) := by
      rw [card_filter, hTs_eq, sum_pair hne12]; simp [s1, s2]
    have hq0_eq : (∑ T ∈ (cblk c f).filter (fun T => T.1.card = 4), (T.1 ∩ W012).card) =
        (if s1 == 4 then w1 else 0) + (if s2 == 4 then w2 else 0) := by
      rw [sum_filter, hTs_eq, sum_pair hne12]; simp [s1, s2, w1, w2]
    have hq3_eq : (∑ T ∈ (cblk c f).filter (fun T => T.1.card = 4), (T.1 ∩ W34).card) =
        (if s1 == 4 then a1 else 0) + (if s2 == 4 then a2 else 0) := by
      rw [sum_filter, hTs_eq, sum_pair hne12]; simp [s1, s2, a1, a2]
    refine ⟨hr.1, by rw [hr.2.1, h2]; rfl, by rw [hr.2.2.1, hq_eq]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr.2.2.2.1, hsw0, hsw3]; rfl
    · rw [hr.2.2.2.2.1, hsw3]; rfl
    · rw [hr.2.2.2.2.2.1, hq0_eq]; rfl
    · rw [hr.2.2.2.2.2.2.1, hq3_eq]; rfl
    · simp [hr.2.2.2.2.2.2.2.1, mkV3_2, ← hpcr_eq]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; simp [mkV3_2, w1, w2, a1, a2, W012, W34, ← hpcr_eq]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.2.1, hny4_eq, hny3_eq]; simp [mkV3_2, ← hy1_eq, ← hy2_eq, Nat.ble_eq]
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; simp [mkV3_2, w1, w2, W012, ← hy1_eq, ← hy2_eq, ← hpy1_eq]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; simp [mkV3_2, a1, a2, W34, ← hy1_eq, ← hy2_eq]; rfl
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV3_2, ← hpy1_eq]; rfl
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; rfl
    · rw [hTs_eq, sum_pair hne12]; simpa [mkV3_2, ← hy1_eq, ← hy2_eq, Y, Ps, pyy] using hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Extract a witness `r ∈ vOAll` satisfying `v4Spec F o r` for any `o ∈ O_cols`. -/
private lemma extract_v4 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    (hpos : ∀ i : I, 1 ≤ csz c i) {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6)
    (F : SubA2Frame L M c A x) (hcsz1 : csz c F.i3 = 1)
    {o : I} (ho : o ∈ ({F.i0, F.i1, F.i2} : Finset I)) :
    ∃ r ∈ vOAll, v4Spec F o r := by
  let W012 : B := {F.w0, F.w1, F.w2}
  let W34 : B := {F.w3, F.w4}
  let Y := nb (remaining M A) x
  let Ts := cblk c o
  let Ps := ApNoX A x o
  have ho3 : o ≠ F.i3 := by
    rcases (show o = F.i0 ∨ o = F.i1 ∨ o = F.i2 by simpa using ho) with rfl | rfl | rfl
    · exact F.hi03
    · exact F.hi13
    · exact F.hi23
  have hPsA : Ps ⊆ A := fun p hp => (mem_filter.mp hp).1
  have hPsx : ∀ p ∈ Ps, x ∉ p.1 := fun p hp => (mem_filter.mp hp).2.2
  have hps := suba2_pairs_summary hL hM hA F Ps hPsA hPsx
  have hcsz_ge1 : 1 ≤ csz c o := hpos o
  have hcsz_info := suba2_c01_csz hM hno6 hc hbal F.hTx_eq F.hTxc hcsz1 F.hx_not
  have hcsz_le2 : csz c o ≤ 2 := hcsz_info.2.2.2.2 o ho3
  have hhitW34 := suba2_c01_hit_W34 hM hno6 hc F hcsz1 ho3
  have hpack := suba2_cblk_pack_bounds hL hM hA hrx F o
  have hY6 : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hk6_o := (suba2_k6_wt_bound hL hM hc hY6).1 o
  -- o covers 1 vertex of W012 via its x-pair, so Ts ∪ Ps covers ≤ 2 vertices of W012!
  have hex_xp : ∃ w_o ∈ W012, (({x, w_o} : B), o) ∈ A := by
    rcases (show o = F.i0 ∨ o = F.i1 ∨ o = F.i2 by simpa using ho) with rfl | rfl | rfl
    · exact ⟨F.w0, by simp [W012], F.hp0⟩
    · exact ⟨F.w1, by simp [W012], F.hp1⟩
    · exact ⟨F.w2, by simp [W012], F.hp2⟩
  obtain ⟨w_o, hw_o, hxp⟩ := hex_xp
  have hxp_in : (({x, w_o} : B), o) ∈ A.filter (fun p => p.2 = o) := mem_filter.mpr ⟨hxp, rfl⟩
  have hxp_not_Ps : (({x, w_o} : B), o) ∉ Ps := fun h => (mem_filter.mp h).2.2 (by simp)
  have hcov_W012_le2 : (∑ T ∈ Ts, (T.1 ∩ W012).card) + (∑ p ∈ Ps, (p.1 ∩ W012).card) ≤ 2 := by
    have h1 := suba2_color_used_card hc hA o W012
    have hle3 : (W012.filter fun v => o ∈ used c A v).card ≤ 3 :=
      (card_filter_le _ _).trans (by simp [W012, F.hw01, F.hw02, F.hw12])
    have hsub : insert (({x, w_o} : B), o) Ps ⊆ A.filter (fun p => p.2 = o) :=
      insert_subset hxp_in (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
    have hsum_ge : 1 + (∑ p ∈ Ps, (p.1 ∩ W012).card) ≤ ∑ p ∈ A.filter (fun p => p.2 = o), (p.1 ∩ W012).card := by
      have hs := sum_le_sum_of_subset_of_nonneg (f := fun p : Entry => (p.1 ∩ W012).card) hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hxp_not_Ps] at hs
      dsimp only at hs
      have hpos1 : 1 ≤ (({x, w_o} : B) ∩ W012).card := card_pos.mpr ⟨w_o, mem_inter.mpr ⟨by simp, hw_o⟩⟩
      exact (Nat.add_le_add_right hpos1 _).trans hs
    dsimp only [Ts] at *; omega
  have hcov_W34_le2 : (∑ T ∈ Ts, (T.1 ∩ W34).card) + (∑ p ∈ Ps, (p.1 ∩ W34).card) ≤ 2 := by
    have h1 := suba2_color_used_card hc hA o W34
    have hle2 : (W34.filter fun v => o ∈ used c A v).card ≤ 2 :=
      (card_filter_le _ _).trans (by simp [W34, F.hw34])
    have hsub : Ps ⊆ A.filter (fun p => p.2 = o) := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun p : Entry => (p.1 ∩ W34).card) hsub (fun _ _ _ => Nat.zero_le _)
    dsimp only [Ts] at *; omega
  have hcov_Y_le6 : (∑ T ∈ Ts, (T.1 ∩ Y).card) + (∑ p ∈ Ps, (p.1 ∩ Y).card) ≤ 6 := by
    have h1 := suba2_color_used_card hc hA o Y
    have hle6 : (Y.filter fun v => o ∈ used c A v).card ≤ 6 := (card_filter_le _ _).trans (Nat.le_of_eq hY6)
    have hsub : Ps ⊆ A.filter (fun p => p.2 = o) := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun p : Entry => (p.1 ∩ Y).card) hsub (fun _ _ _ => Nat.zero_le _)
    dsimp only [Ts] at *; omega
  let wA012 := ∑ p ∈ Ps, (p.1 ∩ W012).card
  let wA34 := ∑ p ∈ Ps, (p.1 ∩ W34).card
  let yA := ∑ p ∈ Ps, (p.1 ∩ Y).card
  let p012 := (Ps.filter fun p => (p.1 ∩ W012).card = 2).card
  let pCr := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card
  let py1 := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card
  let py3 := (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card
  let pyy := (Ps.filter fun p => (p.1 ∩ Y).card = 2).card
  have hwA0_eq : wA012 = 2 * p012 + pCr + py1 := hps.1
  have hwA3_eq : wA34 = pCr + py3 := hps.2.1
  have hyA_eq : yA = py1 + py3 + 2 * pyy := hps.2.2.1
  have hpar : (wA012 + wA34 + yA) % 2 = 0 := by omega
  have hpyy_eq : (yA - (wA012 - 2 * p012 - pCr) - (wA34 - pCr)) / 2 = pyy := by omega
  have hT_props : ∀ T ∈ Ts, (T.1.card = 3 ∨ T.1.card = 4) ∧ (T.1 ∩ W34).card ≤ 1 ∧
      T.1.card = (T.1 ∩ W012).card + (T.1 ∩ W34).card + (T.1 ∩ Y).card := fun T hT => by
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hxT : x ∉ T.1 := F.hx_not o ho3 T hT
    exact ⟨by omega, suba2_block_le1_W34 hL hM F (mem_filter.mp T.2).1 hxT, suba2_block_card_split F hxT⟩
  have hcsz_cases : csz c o = 1 ∨ csz c o = 2 := by omega
  rcases hcsz_cases with h1 | h2
  · obtain ⟨T1, hT1_eq⟩ := card_eq_one.mp h1
    have hTs_eq : cblk c o = {T1} := hT1_eq
    obtain ⟨hs1, ha1_le, hsp1⟩ := hT_props T1 (by rw [show Ts = {T1} from hT1_eq]; simp)
    let s1 := T1.1.card; let w1 := (T1.1 ∩ W012).card; let a1 := (T1.1 ∩ W34).card; let y1 := (T1.1 ∩ Y).card
    have hy1_eq : y1 = s1 - w1 - a1 := by omega
    have hhitW34' : 1 ≤ a1 := by simpa [hTs_eq, a1, W34] using hhitW34
    have hcov_W012' : w1 + wA012 ≤ 2 := by simpa [Ts, hTs_eq, w1, wA012] using hcov_W012_le2
    have hcov_W34' : a1 + wA34 ≤ 2 := by simpa [Ts, hTs_eq, a1, wA34] using hcov_W34_le2
    have hcov_Y' : y1 + yA ≤ 6 := by simpa [Ts, hTs_eq, y1, yA] using hcov_Y_le6
    have hhit : hitVO (mkV4_1 s1 w1 a1 wA012 wA34 yA p012 pCr) = true := by
      refine hitVO_of_1 hs1 (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (by omega) (by omega)
        (by omega) hpar (by omega) (by omega) (by omega)
        (by simpa [mkV4_1, hTs_eq, w1, W012, Ps, p012] using hpack.1)
        (by simpa [mkV4_1, hTs_eq, w1, a1, W012, W34, Ps, pCr] using hpack.2.1)
        (by have h := hpack.2.2; simp only [hTs_eq, sum_singleton] at h
            change c2n y1 + pyy ≤ 15 at h
            simp only [mkV4_1, ← hy1_eq, hpyy_eq]; omega)
    obtain ⟨r, hr_mem, hr⟩ := exists_of_hitVO hhit
    refine ⟨r, hr_mem, ?_⟩
    have hq_eq : ((cblk c o).filter fun T => T.1.card = 4).card = if s1 == 4 then 1 else 0 := by
      rw [hTs_eq, card_filter, sum_singleton]; by_cases h4 : T1.1.card = 4 <;> simp [s1, h4]
    have hq0_eq : (∑ T ∈ (cblk c o).filter (fun T => T.1.card = 4), (T.1 ∩ W012).card) = if s1 == 4 then w1 else 0 := by
      rw [hTs_eq, sum_filter, sum_singleton]; by_cases h4 : T1.1.card = 4 <;> simp [s1, w1, h4]
    have hq3_eq : (∑ T ∈ (cblk c o).filter (fun T => T.1.card = 4), (T.1 ∩ W34).card) = if s1 == 4 then a1 else 0 := by
      rw [hTs_eq, sum_filter, sum_singleton]; by_cases h4 : T1.1.card = 4 <;> simp [s1, a1, h4]
    have hny4_eq : ((cblk c o).filter fun T => (T.1 ∩ Y).card = 4).card = if y1 == 4 then 1 else 0 := by
      rw [hTs_eq, card_filter, sum_singleton]; by_cases h4 : (T1.1 ∩ Y).card = 4 <;> simp [y1, h4]
    have hny3_eq : ((cblk c o).filter fun T => (T.1 ∩ Y).card = 3).card = if y1 == 3 then 1 else 0 := by
      rw [hTs_eq, card_filter, sum_singleton]; by_cases h3 : (T1.1 ∩ Y).card = 3 <;> simp [y1, h3]
    refine ⟨by rw [hr.1, h1]; rfl, by rw [hr.2.1, hq_eq]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hr.2.2.1, mkV4_1, hTs_eq, w1, a1, W012, W34]
    · rw [hr.2.2.2.1, hq0_eq]; rfl
    · rw [hr.2.2.2.2.1, hq3_eq]; rfl
    · exact hr.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.1
    · simp [hr.2.2.2.2.2.2.2.1, mkV4_1, hTs_eq, w1, W012]; rfl
    · simp [hr.2.2.2.2.2.2.2.2.1, mkV4_1, hTs_eq, w1, a1, W012, W34]; rfl
    · simp [hr.2.2.2.2.2.2.2.2.2.1, mkV4_1, hTs_eq, a1, W34]
    · exact hr.2.2.2.2.2.2.2.2.2.2.1
    · have h1 : wA012 - 2 * p012 - pCr = py1 := by omega
      simp [hr.2.2.2.2.2.2.2.2.2.2.2.1, mkV4_1, hTs_eq, w1, W012, ← hy1_eq, h1]; rfl
    · have h1 : wA34 - pCr = py3 := by omega
      simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV4_1, hTs_eq, a1, W34, ← hy1_eq, h1]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hny4_eq, hny3_eq]; simp [mkV4_1, ← hy1_eq]
      by_cases h4 : y1 = 4 <;> by_cases h3 : y1 = 3 <;> simp [h4, h3] <;> omega
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV4_1, hTs_eq, w1, W012]
    · simp [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mkV4_1, hTs_eq, w1, a1, W012, W34]
    · simpa [mkV4_1, hTs_eq, ← hy1_eq, hpyy_eq, Y, Ps, pyy] using hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · obtain ⟨T1, T2, hne12, hT12_eq⟩ := card_eq_two.mp h2
    have hTs_eq : cblk c o = {T1, T2} := hT12_eq
    obtain ⟨hs1, ha1_le, hsp1⟩ := hT_props T1 (by rw [show Ts = {T1, T2} from hT12_eq]; simp)
    obtain ⟨hs2, ha2_le, hsp2⟩ := hT_props T2 (by rw [show Ts = {T1, T2} from hT12_eq]; simp)
    let s1 := T1.1.card; let w1 := (T1.1 ∩ W012).card; let a1 := (T1.1 ∩ W34).card; let y1 := (T1.1 ∩ Y).card
    let s2 := T2.1.card; let w2 := (T2.1 ∩ W012).card; let a2 := (T2.1 ∩ W34).card; let y2 := (T2.1 ∩ Y).card
    have hy1_eq : y1 = s1 - w1 - a1 := by omega
    have hy2_eq : y2 = s2 - w2 - a2 := by omega
    have hny4_eq : ((cblk c o).filter fun T => (T.1 ∩ Y).card = 4).card =
        (if y1 == 4 then 1 else 0) + (if y2 == 4 then 1 else 0) := by
      rw [card_filter, hTs_eq, sum_pair hne12]; simp [y1, y2]
    have hny3_eq : ((cblk c o).filter fun T => (T.1 ∩ Y).card = 3).card =
        (if y1 == 3 then 1 else 0) + (if y2 == 3 then 1 else 0) := by
      rw [card_filter, hTs_eq, sum_pair hne12]; simp [y1, y2]
    have hsw0 : ∑ T ∈ cblk c o, (T.1 ∩ W012).card = w1 + w2 := by rw [hTs_eq, sum_pair hne12]
    have hsw3 : ∑ T ∈ cblk c o, (T.1 ∩ W34).card = a1 + a2 := by rw [hTs_eq, sum_pair hne12]
    have hsy : ∑ T ∈ cblk c o, (T.1 ∩ Y).card = y1 + y2 := by rw [hTs_eq, sum_pair hne12]
    have hhitW34' : 1 ≤ a1 + a2 := by rw [← hsw3]; exact hhitW34
    have hcov_W012' : w1 + w2 + wA012 ≤ 2 := by rw [← hsw0]; exact hcov_W012_le2
    have hcov_W34' : a1 + a2 + wA34 ≤ 2 := by rw [← hsw3]; exact hcov_W34_le2
    have hcov_Y' : y1 + y2 + yA ≤ 6 := by rw [← hsy]; exact hcov_Y_le6
    have hhit : hitVO (mkV4_2 s1 w1 a1 s2 w2 a2 wA012 wA34 yA p012 pCr) = true := by
      refine hitVO_of_2 hs1 (by omega) (by omega) (by omega) hs2 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [← hy1_eq, ← hy2_eq, ← hny4_eq, ← hny3_eq]; exact ⟨hk6_o.1, hk6_o.2.1⟩)
        (by omega) (by omega) (by omega) hpar (by omega) (by omega) (by omega)
        (by have h := hpack.1; rw [hTs_eq, sum_pair hne12] at h; simpa [mkV4_2, w1, w2, W012, Ps, p012] using h)
        (by have h := hpack.2.1; rw [hTs_eq, sum_pair hne12] at h; simpa [mkV4_2, w1, w2, a1, a2, W012, W34, Ps, pCr] using h)
        (by have h := hpack.2.2; rw [hTs_eq, sum_pair hne12] at h
            change c2n y1 + c2n y2 + pyy ≤ 15 at h
            simp only [mkV4_2, ← hy1_eq, ← hy2_eq, hpyy_eq]; omega)
    obtain ⟨r, hr_mem, hr⟩ := exists_of_hitVO hhit
    refine ⟨r, hr_mem, ?_⟩
    have hq_eq : ((cblk c o).filter fun T => T.1.card = 4).card =
        (if s1 == 4 then 1 else 0) + (if s2 == 4 then 1 else 0) := by
      rw [card_filter, hTs_eq, sum_pair hne12]; simp [s1, s2]
    have hq0_eq : (∑ T ∈ (cblk c o).filter (fun T => T.1.card = 4), (T.1 ∩ W012).card) =
        (if s1 == 4 then w1 else 0) + (if s2 == 4 then w2 else 0) := by
      rw [sum_filter, hTs_eq, sum_pair hne12]; simp [s1, s2, w1, w2]
    have hq3_eq : (∑ T ∈ (cblk c o).filter (fun T => T.1.card = 4), (T.1 ∩ W34).card) =
        (if s1 == 4 then a1 else 0) + (if s2 == 4 then a2 else 0) := by
      rw [sum_filter, hTs_eq, sum_pair hne12]; simp [s1, s2, a1, a2]
    refine ⟨by rw [hr.1, h2]; rfl, by rw [hr.2.1, hq_eq]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr.2.2.1, hsw0, hsw3]; rfl
    · rw [hr.2.2.2.1, hq0_eq]; rfl
    · rw [hr.2.2.2.2.1, hq3_eq]; rfl
    · exact hr.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.1
    · rw [hr.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.1, hsw3]; rfl
    · exact hr.2.2.2.2.2.2.2.2.2.2.1
    · have h1 : wA012 - 2 * p012 - pCr = py1 := by omega
      rw [hr.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; simp [mkV4_2, w1, w2, W012, ← hy1_eq, ← hy2_eq, h1]; rfl
    · have h1 : wA34 - pCr = py3 := by omega
      rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; simp [mkV4_2, a1, a2, W34, ← hy1_eq, ← hy2_eq, h1]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hny4_eq, hny3_eq]; simp [mkV4_2, ← hy1_eq, ← hy2_eq, Nat.ble_eq]
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; rfl
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTs_eq, sum_pair hne12]; rfl
    · rw [hTs_eq, sum_pair hne12]; simpa [mkV4_2, ← hy1_eq, ← hy2_eq, hpyy_eq, Y, Ps, pyy] using hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Extract a witness `r ∈ vC0All` satisfying `v5Spec F r` for `c0 = F.i3`. -/
private lemma extract_v5 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6) (F : SubA2Frame L M c A x) (hcsz1 : csz c F.i3 = 1) :
    ∃ r ∈ vC0All, v5Spec F r := by
  let W012 : B := {F.w0, F.w1, F.w2}
  let W34 : B := {F.w3, F.w4}
  let Y := nb (remaining M A) x
  let Ps := ApNoX A x F.i3
  have hPs_eq : Ps = A.filter (fun p => p.2 = F.i3) := by
    ext p; simp only [Ps, ApNoX, mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx =>
      disjoint_left.mp ((hA.1 p h1).2 F.Tx (F.hTxc.trans h2.symm)) (by rw [F.hTx_eq]; simp) hx⟩⟩
  have hPsA : Ps ⊆ A := fun p hp => (mem_filter.mp hp).1
  have hPsx : ∀ p ∈ Ps, x ∉ p.1 := fun p hp => (mem_filter.mp hp).2.2
  have hps := suba2_pairs_summary hL hM hA F Ps hPsA hPsx
  have hPs_noW34 : ∀ p ∈ Ps, (p.1 ∩ W34).card = 0 := fun p hp => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hvP, hv34⟩ := mem_inter.mp hv
    have hvTx : v ∈ F.Tx.1 := by rw [F.hTx_eq]; rcases (show v = F.w3 ∨ v = F.w4 by simpa [W34] using hv34) with rfl | rfl <;> simp
    exact disjoint_left.mp ((hA.1 p (hPsA hp)).2 F.Tx (F.hTxc.trans (mem_filter.mp hp).2.1.symm)) hvTx hvP
  have hsumW34 : ∑ p ∈ Ps, (p.1 ∩ W34).card = 0 := sum_eq_zero hPs_noW34
  let wA := ∑ p ∈ Ps, (p.1 ∩ W012).card
  let yA := ∑ p ∈ Ps, (p.1 ∩ Y).card
  let p012 := (Ps.filter fun p => (p.1 ∩ W012).card = 2).card
  let pCr := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ W34).card = 1).card
  let py1 := (Ps.filter fun p => (p.1 ∩ W012).card = 1 ∧ (p.1 ∩ Y).card = 1).card
  let py3 := (Ps.filter fun p => (p.1 ∩ W34).card = 1 ∧ (p.1 ∩ Y).card = 1).card
  let pyy := (Ps.filter fun p => (p.1 ∩ Y).card = 2).card
  have hpCr0 : pCr = 0 := by have h1 : ∑ p ∈ Ps, (p.1 ∩ W34).card = pCr + py3 := hps.2.1; omega
  have hpy30 : py3 = 0 := by have h1 : ∑ p ∈ Ps, (p.1 ∩ W34).card = pCr + py3 := hps.2.1; omega
  have hwA_eq : wA = 2 * p012 + py1 := by have h1 : wA = 2 * p012 + pCr + py1 := hps.1; omega
  have hyA_eq : yA = py1 + 2 * pyy := by have h1 : yA = py1 + py3 + 2 * pyy := hps.2.2.1; omega
  have hY6 : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hrx
  have hwA_le3 : wA ≤ 3 := by
    have h1 := suba2_color_used_card hc hA F.i3 W012; rw [← hPs_eq] at h1
    have hle3 : (W012.filter fun v => F.i3 ∈ used c A v).card ≤ 3 :=
      (card_filter_le _ _).trans (by simp [W012, F.hw01, F.hw02, F.hw12])
    omega
  have hyA_le6 : yA ≤ 6 := by
    have h1 := suba2_color_used_card hc hA F.i3 Y; rw [← hPs_eq] at h1
    have hle6 : (Y.filter fun v => F.i3 ∈ used c A v).card ≤ 6 := (card_filter_le _ _).trans (Nat.le_of_eq hY6)
    omega
  have hhit : hitVC0 (mkV5 wA yA p012) = true :=
    hitVC0_of hwA_le3 hyA_le6 (by omega) (by omega) (by omega)
  obtain ⟨r, hr_mem, hr⟩ := exists_of_hitVC0 hhit
  refine ⟨r, hr_mem, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_, ?_⟩
  · have h1 : wA - 2 * p012 = py1 := by omega
    rw [hr.2.2.2.2.1]; simp [mkV5, h1]; rfl
  · have h1 : (yA - (wA - 2 * p012)) / 2 = pyy := by omega
    simpa [mkV5, h1] using hr.2.2.2.2.2

end SubA2Setup

/- === SubA2State === -/

/- Unified `SubA2State` for SubA2 c0=1: packages g0..g5, sc (Fin 21), proves
    `bucketValid`, `hg0..hg5`, and all 27 base equalities `EQ_*`. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

/-- Helper: double-counting identity `∑ v ∈ U, ((s.filter (v ∈ f ·)).card) = ∑ a ∈ s, (f a ∩ U).card`. -/
private lemma dbl_count_mem {α : Type*} [DecidableEq α] (s : Finset α) (U : Finset V) (f : α → B) :
    (∑ v ∈ U, (s.filter fun a => v ∈ f a).card) = ∑ a ∈ s, (f a ∩ U).card := by
  have h1 : ∀ v ∈ U, (s.filter fun a => v ∈ f a).card = ∑ a ∈ s, if v ∈ f a then 1 else 0 := fun v _ => by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1; ext v; simp only [mem_filter, mem_inter]; tauto

/-- Helper: sum of `f` over `univ : Finset V` splits into `{x} ∪ W012 ∪ W34 ∪ Y`. -/
private lemma suba2_sum_V_split {L M : S} {c : Paint M 7} {A : Assign} {x : V}
    (F : SubA2Frame L M c A x) {β : Type*} [AddCommMonoid β] (f : V → β) :
    let W012 : B := {F.w0, F.w1, F.w2}
    let W34 : B := {F.w3, F.w4}
    let Y := nb (remaining M A) x
    ∑ v : V, f v = f x + (∑ w ∈ W012, f w) + (∑ w ∈ W34, f w) + (∑ y ∈ Y, f y) := by
  intro W012 W34 Y
  have hdisjYW : Disjoint Y (W012 ∪ W34) := by
    rw [disjoint_left]; intro v hvY hvW
    have hvW' : v ∈ ({F.w0, F.w1, F.w2, F.w3, F.w4} : B) := by
      simp only [W012, W34, mem_union, mem_insert, mem_singleton] at hvW ⊢; tauto
    exact (mem_sdiff.mp (by rw [F.hWeq]; exact hvW')).2 (mem_insert_of_mem hvY)
  have hdisj012_34 : Disjoint W012 W34 := by
    rw [disjoint_left]; intro v h1 h2
    simp only [W012, W34, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
    · exact F.hw03 h
    · exact F.hw04 h
    · exact F.hw13 h
    · exact F.hw14 h
    · exact F.hw23 h
    · exact F.hw24 h
  have hxY : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hxW012 : x ∉ W012 := by simp [W012, F.hw0x.symm, F.hw1x.symm, F.hw2x.symm]
  have hxW34 : x ∉ W34 := by simp [W34, F.hw3x.symm, F.hw4x.symm]
  have huniv : (univ : Finset V) = insert x ((W012 ∪ W34) ∪ Y) := by
    ext v; simp only [mem_univ, mem_insert, mem_union, true_iff]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hvY : v ∈ Y
      · exact Or.inr (Or.inr hvY)
      · have hvW : v ∈ ({F.w0, F.w1, F.w2, F.w3, F.w4} : B) := by
          rw [← F.hWeq]; exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩
        simp only [W012, W34, mem_insert, mem_singleton] at hvW ⊢; tauto
  rw [huniv, sum_insert (by simp [hxW012, hxW34, hxY]),
      sum_union hdisjYW.symm, sum_union hdisj012_34]
  ac_rfl

/-- Helper: sum over `univ : Finset I` splits into `F_cols ∪ O_cols ∪ {F.i3}`. -/
private lemma suba2_sum_I_split {L M : S} {c : Paint M 7} {A : Assign} {x : V}
    (F : SubA2Frame L M c A x) {β : Type*} [AddCommMonoid β] (f : I → β) :
    let F_cols : Finset I := univ \ {F.i0, F.i1, F.i2, F.i3}
    let O_cols : Finset I := {F.i0, F.i1, F.i2}
    ∑ j : I, f j = (∑ j ∈ F_cols, f j) + (∑ j ∈ O_cols, f j) + f F.i3 := by
  intro F_cols O_cols
  have h3notO : F.i3 ∉ O_cols := by simp [O_cols, F.hi03.symm, F.hi13.symm, F.hi23.symm]
  have hdisj : Disjoint F_cols (insert F.i3 O_cols) := by
    rw [disjoint_left]; intro j h1 h2
    have h2' : j ∈ ({F.i0, F.i1, F.i2, F.i3} : Finset I) := by
      simp only [O_cols, mem_insert, mem_singleton] at h2 ⊢; tauto
    exact (mem_sdiff.mp h1).2 h2'
  have huniv : (univ : Finset I) = F_cols ∪ insert F.i3 O_cols := by
    ext j; simp only [mem_univ, mem_union, F_cols, O_cols, mem_sdiff, mem_insert, mem_singleton, true_iff]
    tauto
  rw [huniv, sum_union hdisj, sum_insert h3notO]; ac_rfl

/-- Complete graph-and-LP state for SubA2 c0=1. -/
private structure SubA2State where
  L : S
  M : S
  hL : QuadFrame L
  hM : QuadCore L M
  h9 : ∃ x : V, pd M x = 9
  hno6 : ¬ ∃ c6 : Paint M 6, Proper c6
  c : Paint M 7
  hc : Proper c
  hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c'
  hpos : ∀ i : I, 1 ≤ csz c i
  hr6 : ∀ (D : Assign), Valid c D → (∀ G, Valid c G → phi M D ≤ phi M G) → ∀ v, rdeg M D v ≤ 6
  hnoA0 : ∀ (D : Assign), Valid c D → (∀ G, Valid c G → phi M D ≤ phi M G) →
    ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 0 → False
  hb0 : ∀ (D : Assign), Valid c D → (∀ G, Valid c G → phi M D ≤ phi M G) →
    ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
    ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v → ∀ f : I, f ∉ used c D v → f ∈ used c D w
  A : Assign
  hA : Valid c A
  hmin : ∀ D, Valid c D → phi M A ≤ phi M D
  x : V
  hrx : rdeg M A x = 6
  hacx : ac A x = 3
  htdx : td M x = 1
  F : SubA2Frame L M c A x
  hcsz1 : csz c F.i3 = 1

namespace SubA2State

variable (D : SubA2State)

private def W012 : B := {D.F.w0, D.F.w1, D.F.w2}
private def W34 : B := {D.F.w3, D.F.w4}
private def Y : B := nb (remaining D.M D.A) D.x
private def O_cols : Finset I := {D.F.i0, D.F.i1, D.F.i2}
private def F_cols : Finset I := univ \ {D.F.i0, D.F.i1, D.F.i2, D.F.i3}
private def c0 : I := D.F.i3

private lemma card_W012 : D.W012.card = 3 := by simp [W012, D.F.hw01, D.F.hw02, D.F.hw12]
private lemma card_W34 : D.W34.card = 2 := by simp [W34, D.F.hw34]
private lemma card_Y : D.Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) D.x).trans D.hrx
private lemma card_O : D.O_cols.card = 3 := by simp [O_cols, D.F.hi01, D.F.hi02, D.F.hi12]
private lemma card_F : D.F_cols.card = 3 := by
  have h4 : ({D.F.i0, D.F.i1, D.F.i2, D.F.i3} : Finset I).card = 4 := by
    simp [D.F.hi01, D.F.hi02, D.F.hi03, D.F.hi12, D.F.hi13, D.F.hi23]
  unfold F_cols; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]

private def qM : Nat := ((Triples D.M).filter fun T => T.card = 4).card
private def Lm : Nat := (Triples D.M).card

private def v0Of (v : V) : V0Rec :=
  ⟨rdeg D.M D.A v, ac D.A v, td D.M v, qdM D.M v, if D.c0 ∈ used D.c D.A v then 1 else 0⟩

private def v1Of (v : V) : V1Rec :=
  ⟨rdeg D.M D.A v, ac D.A v, td D.M v, qdM D.M v, uFOf D.F_cols D.c D.A v⟩

private def v2Of (v : V) : V2Rec :=
  ⟨rdeg D.M D.A v, uOOf D.F_cols D.c D.A v, td D.M v, qdM D.M v, if D.c0 ∈ used D.c D.A v then 1 else 0⟩

private def W012_hi : B := D.W012.filter fun w => (D.v0Of w).isHi
private def W51 : B := D.W012.filter fun w => (D.v0Of w).isW51
private def W52c0 : B := D.W012.filter fun w => (D.v0Of w).isW52c0
private def W52c1 : B := D.W012.filter fun w => (D.v0Of w).isW52c1
private def W52 : B := D.W012.filter fun w => (D.v0Of w).isW52
private def W6 : B := D.W012.filter fun w => (D.v0Of w).isW6
private def Y_hi : B := D.Y.filter fun y => (D.v2Of y).isHi
private def Y52 : B := D.Y.filter fun y => (D.v2Of y).isY52
private def Y52c0 : B := D.Y.filter fun y => (D.v2Of y).isY52c0
private def Y52c1 : B := D.Y.filter fun y => (D.v2Of y).isY52c1
private def Y6 : B := D.Y.filter fun y => (D.v2Of y).isY6

private def nhw : Nat := D.W012_hi.card
private def ny : Nat := D.Y_hi.card
private def wA0 : Nat := (D.W012.filter fun w => D.c0 ∈ used D.c D.A w).card
private def yA0 : Nat := (D.Y.filter fun y => D.c0 ∈ used D.c D.A y).card
private def Nc0 : Nat := 2 + D.wA0 + D.yA0

private lemma bucket_valid : bucketValid D.qM D.Lm D.ny D.nhw := by
  have h13 := suba2_lm_le_13 D.hL D.hM
  have h8 := suba2_c01_lm_ge_8 D.hL D.hM D.hno6 D.hc D.hbal D.hpos D.F D.hcsz1
  have hny6 : D.ny ≤ 6 := (card_filter_le _ _).trans (Nat.le_of_eq D.card_Y)
  have hnhw3 : D.nhw ≤ 3 := (card_filter_le _ _).trans (Nat.le_of_eq D.card_W012)
  have hq4 : D.qM ≤ 4 := by
    have h2 := h13.2.1; change 2 * D.Lm + 3 * D.qM ≤ 30 at h2; change 8 ≤ D.Lm at h8; omega
  have hLm_ub : D.Lm ≤ (30 - 3 * max 1 D.qM) / 2 - (max 1 D.qM - D.qM) := by
    have h2 := h13.2.1; have h0 := h13.2.2
    change 2 * D.Lm + 3 * D.qM ≤ 30 at h2
    change D.qM = 0 → D.Lm ≤ 12 at h0
    by_cases hq0 : D.qM = 0
    · rw [hq0]; have := h0 hq0; omega
    · have : max 1 D.qM = D.qM := by omega
      rw [this]; omega
  exact ⟨hq4, h8, hLm_ub, hny6, hnhw3⟩

private noncomputable def v3Of (f : I) : V3Rec :=
  if h : f ∈ D.F_cols then
    Classical.choose (extract_v3 D.hL D.hM D.hno6 D.hc D.hbal D.hpos D.hA D.hmin D.hb0
      D.hrx D.hacx D.htdx D.F D.hcsz1 (mem_sdiff.mp h).2)
  else mkV3_1 1 3 0 0 0

private lemma v3Of_spec {f : I} (hf : f ∈ D.F_cols) :
    D.v3Of f ∈ vFAll ∧ v3Spec D.F f (D.v3Of f) := by
  unfold v3Of; rw [dif_pos hf]
  exact Classical.choose_spec (extract_v3 D.hL D.hM D.hno6 D.hc D.hbal D.hpos D.hA D.hmin D.hb0
    D.hrx D.hacx D.htdx D.F D.hcsz1 (mem_sdiff.mp hf).2)

private noncomputable def v4Of (o : I) : V4Rec :=
  if h : o ∈ D.O_cols then
    Classical.choose (extract_v4 D.hL D.hM D.hno6 D.hc D.hbal D.hpos D.hA D.hrx D.F D.hcsz1 h)
  else mkV4_1 3 0 0 0 0 0 0 0

private lemma v4Of_spec {o : I} (ho : o ∈ D.O_cols) :
    D.v4Of o ∈ vOAll ∧ v4Spec D.F o (D.v4Of o) := by
  unfold v4Of; rw [dif_pos ho]
  exact Classical.choose_spec (extract_v4 D.hL D.hM D.hno6 D.hc D.hbal D.hpos D.hA D.hrx D.F D.hcsz1 ho)

private noncomputable def v5Of : V5Rec :=
  Classical.choose (extract_v5 D.hL D.hM D.hc D.hA D.hrx D.F D.hcsz1)

private lemma v5Of_spec : D.v5Of ∈ vC0All ∧ v5Spec D.F D.v5Of :=
  Classical.choose_spec (extract_v5 D.hL D.hM D.hc D.hA D.hrx D.F D.hcsz1)

private noncomputable def g0 (i : Fin 3) : V0Rec := D.v0Of (finEnum D.W012 D.card_W012 i).1
private noncomputable def g1 (i : Fin 2) : V1Rec := D.v1Of (finEnum D.W34 D.card_W34 i).1
private noncomputable def g2 (i : Fin 6) : V2Rec := D.v2Of (finEnum D.Y D.card_Y i).1
private noncomputable def g3 (i : Fin 3) : V3Rec := D.v3Of (finEnum D.F_cols D.card_F i).1
private noncomputable def g4 (i : Fin 3) : V4Rec := D.v4Of (finEnum D.O_cols D.card_O i).1
private noncomputable def g5 (_ : Fin 1) : V5Rec := D.v5Of

/-- Exact 21 nonnegative scalar counts. -/
private def sc (s : Fin 21) : Nat :=
  let E := remaining D.M D.A
  let S2 := D.W52 ∪ D.Y52
  match s.1 with
  | 0 => (E.filter fun e => (e ∩ D.W012).card = 2).card
  | 1 => (E.filter fun e => (e ∩ D.W012).card = 1 ∧ (e ∩ D.W34).card = 1).card
  | 2 => (E.filter fun e => (e ∩ D.Y_hi).card = 2).card
  | 3 => (E.filter fun e => (e ∩ D.Y).card = 2 ∧ (e ∩ D.Y_hi).card ≤ 1).card
  | 4 => (D.A.filter fun p => p.2 ∈ D.F_cols ∧ (p.1 ∩ D.Y).card = 2).card
  | 5 => 0
  | 6 => (E.filter fun e => (e ∩ D.W012).card = 1 ∧ (e ∩ (D.Y \ D.Y_hi)).card = 1).card
  | 7 => (E.filter fun e => (e ∩ D.W34).card = 1 ∧ (e ∩ (D.Y \ D.Y_hi)).card = 1).card
  | 8 => (D.A.filter fun p => p.2 ∈ D.F_cols ∧ (p.1 ∩ D.W51).card = 1 ∧ (p.1 ∩ D.Y).card = 1).card
  | 9 => (D.A.filter fun p => p.2 ∈ D.F_cols ∧ (p.1 ∩ D.W52c0).card = 1 ∧ (p.1 ∩ D.Y52).card = 1).card
  | 10 => (D.A.filter fun p => p.2 ∈ D.F_cols ∧ (p.1 ∩ D.W52c0).card = 1 ∧ (p.1 ∩ (D.Y \ D.Y52)).card = 1).card
  | 11 => (D.A.filter fun p => p.2 ∈ D.F_cols ∧ (p.1 ∩ D.W52c1).card = 1 ∧ (p.1 ∩ D.Y52).card = 1).card
  | 12 => (D.A.filter fun p => p.2 ∈ D.F_cols ∧ (p.1 ∩ D.W52c1).card = 1 ∧ (p.1 ∩ (D.Y \ D.Y52)).card = 1).card
  | 13 => (D.A.filter fun p => p.2 ∈ D.F_cols ∧ (p.1 ∩ D.W6).card = 1 ∧ (p.1 ∩ D.Y).card = 1).card
  | 14 => (E.filter fun e => (e ∩ S2).card = 2).card
  | 15 => ∑ w ∈ D.W012_hi, ((ti (M := D.M) w).filter fun T => D.c T ∈ D.F_cols).card
  | 16 => ∑ w ∈ D.W012_hi, ((ti (M := D.M) w).filter fun T => D.c T ∈ D.O_cols).card
  | 17 => ∑ f ∈ D.F_cols, ∑ T ∈ cblk D.c f, (T.1 ∩ D.W012_hi).card * (T.1 ∩ D.W34).card
  | 18 => ∑ o ∈ D.O_cols, ∑ T ∈ cblk D.c o, (T.1 ∩ D.W012_hi).card * (T.1 ∩ D.W34).card
  | 19 => ∑ w ∈ D.W012_hi, (nb E w ∩ D.W012).card
  | _ => ∑ w ∈ D.W012_hi, (nb E w ∩ D.W34).card

private lemma Nc0_eq_card_used :
    ((univ : Finset V).filter fun u => u ≠ D.x ∧ D.c0 ∈ used D.c D.A u).card = D.Nc0 := by
  have h1 : ((univ : Finset V).filter fun u => u ≠ D.x ∧ D.c0 ∈ used D.c D.A u).card =
      ∑ u : V, if u ≠ D.x ∧ D.c0 ∈ used D.c D.A u then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h1, suba2_sum_V_split D.F]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
  have hW0 : ∑ w ∈ D.W012, (if w ≠ D.x ∧ D.c0 ∈ used D.c D.A w then 1 else 0) = D.wA0 := by
    unfold wA0; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext w; simp only [mem_filter, W012, mem_insert, mem_singleton]
    refine ⟨fun ⟨hw, _, hc⟩ => ⟨hw, hc⟩, fun ⟨hw, hc⟩ => ⟨hw, ?_, hc⟩⟩
    rcases hw with rfl | rfl | rfl; exact D.F.hw0x; exact D.F.hw1x; exact D.F.hw2x
  have hW3 : ∑ w ∈ D.W34, (if w ≠ D.x ∧ D.c0 ∈ used D.c D.A w then 1 else 0) = 2 := by
    have h3 : D.c0 ∈ used D.c D.A D.F.w3 := mem_union_left _ (mem_tc.mpr ⟨D.F.Tx, by rw [D.F.hTx_eq]; simp, D.F.hTxc⟩)
    have h4 : D.c0 ∈ used D.c D.A D.F.w4 := mem_union_left _ (mem_tc.mpr ⟨D.F.Tx, by rw [D.F.hTx_eq]; simp, D.F.hTxc⟩)
    change ∑ w ∈ ({D.F.w3, D.F.w4} : B), _ = 2
    rw [sum_pair D.F.hw34, if_pos ⟨D.F.hw3x, h3⟩, if_pos ⟨D.F.hw4x, h4⟩]
  have hY0 : ∑ y ∈ D.Y, (if y ≠ D.x ∧ D.c0 ∈ used D.c D.A y then 1 else 0) = D.yA0 := by
    unfold yA0; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext y; simp only [mem_filter]
    refine ⟨fun ⟨hy, _, hc⟩ => ⟨hy, hc⟩, fun ⟨hy, hc⟩ => ⟨hy, fun h => ?_, hc⟩⟩
    exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1 h.symm
  change (∑ w ∈ D.W012, _) + (∑ w ∈ D.W34, _) + (∑ y ∈ D.Y, _) = _
  rw [hW0, hW3, hY0]; unfold Nc0; omega

private lemma hg0_mem (Nc0_ub : Nat) (hNc0 : D.Nc0 ≤ Nc0_ub) (i : Fin 3) :
    D.g0 i ∈ genV0 D.qM Nc0_ub := by
  let w := (finEnum D.W012 D.card_W012 i).1
  have hw : w ∈ D.W012 := (finEnum D.W012 D.card_W012 i).2
  change D.v0Of w ∈ genV0 D.qM Nc0_ub
  have hr6 : rdeg D.M D.A w ≤ 6 := D.hr6 D.A D.hA D.hmin w
  have hsp := residual_split D.hA w
  have hdb := d_bound D.hM w
  have hdbq := d_bound_quad D.hM w
  have hup := QuadCore.upper D.hM w
  have hpe : pd D.M w = pairDegree D.M w := by simp only [pd, PairDegree, Pairs, filter_filter]
  have hdeg4 := suba2_deg_ge_4 D.hL D.hM D.hA D.hrx D.hacx D.htdx D.F (mem_union_left _ hw)
  have hno630 : ¬(rdeg D.M D.A w = 6 ∧ ac D.A w = 3 ∧ td D.M w = 0) := fun ⟨h1, h2, h3⟩ =>
    D.hnoA0 D.A D.hA D.hmin w h1 h2 h3
  have hused_le7 : ac D.A w + td D.M w ≤ 7 := by
    rw [← used_card_eq_ac_add_td D.hA D.hc w]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hFsub : D.F_cols ⊆ used D.c D.A w := fun f hf =>
    suba2_full_W012 D.hc D.hA D.hmin D.hb0 D.hrx D.hacx D.htdx D.F hw (mem_sdiff.mp hf).2
  have huF3 : uFOf D.F_cols D.c D.A w = 3 := by
    unfold uFOf; rw [inter_eq_right.mpr hFsub, D.card_F]
  have hex_xp : ∃ o ∈ D.O_cols, (({D.x, w} : B), o) ∈ D.A := by
    rcases (show w = D.F.w0 ∨ w = D.F.w1 ∨ w = D.F.w2 by simpa [W012] using hw) with h | h | h
    · exact ⟨D.F.i0, by simp [O_cols], h ▸ D.F.hp0⟩
    · exact ⟨D.F.i1, by simp [O_cols], h ▸ D.F.hp1⟩
    · exact ⟨D.F.i2, by simp [O_cols], h ▸ D.F.hp2⟩
  obtain ⟨o_w, ho_w, hxp⟩ := hex_xp
  have hac1 : 1 ≤ ac D.A w := card_pos.mpr ⟨_, mem_filter.mpr ⟨hxp, by simp⟩⟩
  have ho_notF : o_w ∉ D.F_cols := fun h => (mem_sdiff.mp h).2 (by
    rcases (by simpa [O_cols] using ho_w : o_w = D.F.i0 ∨ o_w = D.F.i1 ∨ o_w = D.F.i2) with rfl | rfl | rfl <;> simp)
  have ho_used : o_w ∈ used D.c D.A w := mem_union_right _ (mem_pc.mpr ⟨_, hxp, by simp, rfl⟩)
  have huO1 : 1 ≤ uOOf D.F_cols D.c D.A w := card_pos.mpr ⟨o_w, mem_sdiff.mpr ⟨ho_used, ho_notF⟩⟩
  have huFO := uF_add_uO D.hA D.hc D.F_cols w
  have hqd_le_td : qdM D.M w ≤ td D.M w := card_le_card fun T hT => mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.2⟩
  have hqd_le_qM : qdM D.M w ≤ D.qM := card_le_card fun T hT => mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.1⟩
  have hqd_eq : qdM D.M w = (D.M.filter fun b => b.card = 4 ∧ w ∈ b).card := by
    unfold qdM; congr 1; ext b; simp only [mem_filter, Triples]
    refine ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, by omega⟩, h2, h3⟩⟩
  have hqd_dbq : qdM D.M w ≤ 11 - rdeg D.M D.A w - ac D.A w - 2 * td D.M w := by rw [hqd_eq]; omega
  refine mem_genV0 (D.v0Of w) hr6 (by simp only [v0Of]; omega) hac1 hused_le7
    (by simp only [v0Of]; omega) (by simp only [v0Of]; omega) hno630 (by simp only [v0Of]; omega)
    (Or.inr (by simp only [v0Of]; omega)) (by simp only [v0Of]; omega) (by unfold v0Of; split_ifs <;> simp) ?_ ?_
  · intro hc1
    have hc0_in : D.c0 ∈ used D.c D.A w := by unfold v0Of at hc1; by_contra h; rw [if_neg h] at hc1; cases hc1
    have hc0_notF : D.c0 ∉ D.F_cols := fun h => (mem_sdiff.mp h).2 (by simp [c0])
    have hc0_ne_o : D.c0 ≠ o_w := by
      rcases (show o_w = D.F.i0 ∨ o_w = D.F.i1 ∨ o_w = D.F.i2 by simpa [O_cols] using ho_w) with rfl | rfl | rfl
      · exact D.F.hi03.symm
      · exact D.F.hi13.symm
      · exact D.F.hi23.symm
    have huO2 : 2 ≤ uOOf D.F_cols D.c D.A w := by
      have hsub : ({D.c0, o_w} : Finset I) ⊆ used D.c D.A w \ D.F_cols :=
        insert_subset (mem_sdiff.mpr ⟨hc0_in, hc0_notF⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ho_used, ho_notF⟩))
      exact (card_pair hc0_ne_o ▸ card_le_card hsub)
    -- c0 cannot cover w via a triple (since cblk c c0 = {Tx} and w ∉ Tx), so c0 covers w via a pair!
    have hc0_pair : ∃ p ∈ D.A, w ∈ p.1 ∧ p.2 = D.c0 := by
      rcases mem_union.mp hc0_in with ht | hp
      · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
        have hcblk3 : cblk D.c D.c0 = {D.F.Tx} := by
          obtain ⟨Z, hZ⟩ := card_eq_one.mp D.hcsz1
          dsimp only [c0]
          have hTxm : D.F.Tx ∈ cblk D.c D.F.i3 := mem_filter.mpr ⟨mem_attach _ _, D.F.hTxc⟩
          rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]
        have hTm : T ∈ cblk D.c D.c0 := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
        rw [hcblk3, mem_singleton] at hTm; subst hTm
        rw [D.F.hTx_eq] at hwT
        rcases (show w = D.x ∨ w = D.F.w3 ∨ w = D.F.w4 by simpa using hwT) with h | h | h
        · rw [h] at hw; exact (by simp [W012, D.F.hw0x.symm, D.F.hw1x.symm, D.F.hw2x.symm] at hw)
        · rw [h] at hw; exact (by simp [W012, D.F.hw03.symm, D.F.hw13.symm, D.F.hw23.symm] at hw)
        · rw [h] at hw; exact (by simp [W012, D.F.hw04.symm, D.F.hw14.symm, D.F.hw24.symm] at hw)
      · exact mem_pc.mp hp
    obtain ⟨p0, hp0A, hwp0, hp0c⟩ := hc0_pair
    have hp_ne : p0 ≠ (({D.x, w} : B), o_w) := fun h => hc0_ne_o (hp0c.symm.trans (congrArg Prod.snd h))
    have hac2 : 2 ≤ ac D.A w := by
      have hsub : ({p0, (({D.x, w} : B), o_w)} : Finset Entry) ⊆ ai D.A w :=
        insert_subset (mem_filter.mpr ⟨hp0A, hwp0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hxp, by simp⟩))
      exact (card_pair hp_ne ▸ card_le_card hsub)
    exact ⟨by simp only [v0Of]; omega, by simp only [v0Of]; omega⟩
  · intro hc0
    have hc0_no : D.c0 ∉ used D.c D.A w := by unfold v0Of at hc0; by_contra h; rw [if_pos h] at hc0; cases hc0
    have hne7 : ac D.A w + td D.M w ≠ 7 := fun h7 => by
      have hu7 : (used D.c D.A w).card = 7 := by rw [used_card_eq_ac_add_td D.hA D.hc w, h7]
      have hall : used D.c D.A w = univ := eq_univ_of_card _ (by rw [hu7, Fintype.card_fin])
      exact hc0_no (hall ▸ mem_univ D.c0)
    have hxc0 : D.c0 ∈ used D.c D.A D.x := mem_union_left _ (mem_tc.mpr ⟨D.F.Tx, by rw [D.F.hTx_eq]; simp, D.F.hTxc⟩)
    have hle := suba2_rdeg_le_Nc0_of_not_c0 D.hA D.hmin hxc0 hc0_no
    rw [D.Nc0_eq_card_used] at hle
    have hx_not_nb : D.x ∉ nb (remaining D.M D.A) w := fun hx => by
      have he : ({w, D.x} : B) ∈ remaining D.M D.A := mem_nb.mp hx
      have he' : ({D.x, w} : B) ∈ remaining D.M D.A := by rwa [Finset.pair_comm]
      exact (mem_sdiff.mp he').2 (mem_image.mpr ⟨_, hxp, rfl⟩)
    have hnb_eq : (nb (remaining D.M D.A) w \ {D.x}).card = rdeg D.M D.A w := by
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hx_not_nb]
      exact nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w
    exact ⟨by simp only [v0Of]; exact hne7, by simp only [v0Of]; omega⟩

private lemma hg1_mem (i : Fin 2) : D.g1 i ∈ genV1 D.qM := by
  let w := (finEnum D.W34 D.card_W34 i).1
  have hw : w ∈ D.W34 := (finEnum D.W34 D.card_W34 i).2
  change D.v1Of w ∈ genV1 D.qM
  have hr6 : rdeg D.M D.A w ≤ 6 := D.hr6 D.A D.hA D.hmin w
  have hcsz := suba2_c01_csz D.hM D.hno6 D.hc D.hbal D.F.hTx_eq D.F.hTxc D.hcsz1 D.F.hx_not
  have htd3 : 3 ≤ td D.M w := by
    rcases (show w = D.F.w3 ∨ w = D.F.w4 by simpa [W34] using hw) with h | h
    · rw [h]; exact hcsz.1
    · rw [h]; exact hcsz.2.1
  have hsp := residual_split D.hA w
  have hdb := d_bound D.hM w
  have hdbq := d_bound_quad D.hM w
  have hup := QuadCore.upper D.hM w
  have hpe : pd D.M w = pairDegree D.M w := by simp only [pd, PairDegree, Pairs, filter_filter]
  have hused_le7 : ac D.A w + td D.M w ≤ 7 := by
    rw [← used_card_eq_ac_add_td D.hA D.hc w]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hqd_le_td1 : qdM D.M w ≤ td D.M w - 1 := by
    have hTx_in : D.F.Tx ∈ ti (M := D.M) w := mem_filter.mpr ⟨mem_attach _ _, by
      rw [D.F.hTx_eq]; rcases (show w = D.F.w3 ∨ w = D.F.w4 by simpa [W34] using hw) with h | h <;> (rw [h]; simp)⟩
    have hTx3 : D.F.Tx.1.card = 3 := by
      rw [D.F.hTx_eq]; simp [D.F.hw3x.symm, D.F.hw4x.symm, D.F.hw34]
    have hsub : ((Triples D.M).filter fun T => T.card = 4 ∧ w ∈ T) ⊆
        ((ti (M := D.M) w).erase D.F.Tx).image Subtype.val := fun T hT => by
      obtain ⟨hTM, h4, hwT⟩ := mem_filter.mp hT
      refine mem_image.mpr ⟨⟨T, hTM⟩, mem_erase.mpr ⟨fun heq => by
        have := congrArg (fun Z : ↑(Triples D.M) => Z.1.card) heq; simp [hTx3] at this; omega,
        mem_filter.mpr ⟨mem_attach _ _, hwT⟩⟩, rfl⟩
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_erase_of_mem hTx_in, ti_card] at hle; exact hle
  have hqd_le_qM : qdM D.M w ≤ D.qM := card_le_card fun T hT => mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.1⟩
  have hqd_eq : qdM D.M w = (D.M.filter fun b => b.card = 4 ∧ w ∈ b).card := by
    unfold qdM; congr 1; ext b; simp only [mem_filter, Triples]
    refine ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, by omega⟩, h2, h3⟩⟩
  have hqd_dbq : qdM D.M w ≤ 11 - rdeg D.M D.A w - ac D.A w - 2 * td D.M w := by rw [hqd_eq]; omega
  have huF_le3 : uFOf D.F_cols D.c D.A w ≤ 3 := (card_le_card inter_subset_right).trans (Nat.le_of_eq D.card_F)
  have huFO := uF_add_uO D.hA D.hc D.F_cols w
  have hc0_in : D.c0 ∈ used D.c D.A w := mem_union_left _ (mem_tc.mpr ⟨D.F.Tx, by
    rw [D.F.hTx_eq]; rcases (show w = D.F.w3 ∨ w = D.F.w4 by simpa [W34] using hw) with h | h <;> (rw [h]; simp), D.F.hTxc⟩)
  have hc0_notF : D.c0 ∉ D.F_cols := fun h => (mem_sdiff.mp h).2 (by simp [c0])
  have huO1 : 1 ≤ uOOf D.F_cols D.c D.A w := card_pos.mpr ⟨D.c0, mem_sdiff.mpr ⟨hc0_in, hc0_notF⟩⟩
  have huO4 : uOOf D.F_cols D.c D.A w ≤ 4 := by
    have hsub : used D.c D.A w \ D.F_cols ⊆ {D.F.i0, D.F.i1, D.F.i2, D.F.i3} := fun j hj => by
      by_contra hnot; exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨mem_univ j, hnot⟩)
    have h4 : ({D.F.i0, D.F.i1, D.F.i2, D.F.i3} : Finset I).card = 4 := by
      simp [D.F.hi01, D.F.hi02, D.F.hi03, D.F.hi12, D.F.hi13, D.F.hi23]
    exact (card_le_card hsub).trans (Nat.le_of_eq h4)
  refine mem_genV1 (D.v1Of w) hr6 htd3 (by simp only [v1Of]; omega) hused_le7
    (by simp only [v1Of]; omega) (by simp only [v1Of]; omega) (by simp [v1Of]; omega)
    (by simp only [v1Of]; by_cases hr0 : rdeg D.M D.A w = 0; exact Or.inl hr0; exact Or.inr (by omega))
    (by simp only [v1Of]; omega) huF_le3 (by simp only [v1Of]; omega) (by simp only [v1Of]; omega)

private lemma hg2_mem (Nc0_ub : Nat) (hNc0 : D.Nc0 ≤ Nc0_ub) (i : Fin 6) :
    D.g2 i ∈ genV2 D.qM Nc0_ub := by
  let y := (finEnum D.Y D.card_Y i).1
  have hy : y ∈ D.Y := (finEnum D.Y D.card_Y i).2
  change D.v2Of y ∈ genV2 D.qM Nc0_ub
  have hxy : ({D.x, y} : B) ∈ remaining D.M D.A := mem_nb.mp hy
  have hr1 : 1 ≤ rdeg D.M D.A y := card_pos.mpr ⟨{D.x, y}, mem_filter.mpr ⟨hxy, by simp⟩⟩
  have hr6 : rdeg D.M D.A y ≤ 6 := D.hr6 D.A D.hA D.hmin y
  have hsp := residual_split D.hA y
  have hdb := d_bound D.hM y
  have hdbq := d_bound_quad D.hM y
  have hup := QuadCore.upper D.hM y
  have hpe : pd D.M y = pairDegree D.M y := by simp only [pd, PairDegree, Pairs, filter_filter]
  have hno630 : ¬(rdeg D.M D.A y = 6 ∧ ac D.A y = 3 ∧ td D.M y = 0) := fun ⟨h1, h2, h3⟩ =>
    D.hnoA0 D.A D.hA D.hmin y h1 h2 h3
  have hFsub : D.F_cols ⊆ used D.c D.A y := fun f hf =>
    suba2_full_Y D.hc D.hA D.hmin D.hacx D.htdx D.F hy (mem_sdiff.mp hf).2
  have huF3 : uFOf D.F_cols D.c D.A y = 3 := by
    unfold uFOf; rw [inter_eq_right.mpr hFsub, D.card_F]
  have huFO := uF_add_uO D.hA D.hc D.F_cols y
  have hac_eq : ac D.A y = 3 + uOOf D.F_cols D.c D.A y - td D.M y := by omega
  have huO4 : uOOf D.F_cols D.c D.A y ≤ 4 := by
    have hused_le7 : ac D.A y + td D.M y ≤ 7 := by
      rw [← used_card_eq_ac_add_td D.hA D.hc y]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    omega
  have hru7 : rdeg D.M D.A y + uOOf D.F_cols D.c D.A y ≤ 7 := by
    by_cases htd0 : td D.M y = 0
    · by_contra hgt
      have h8 : rdeg D.M D.A y + uOOf D.F_cols D.c D.A y = 8 := by omega
      -- r + ac = r + 3 + uO = 11 > 9, impossible!
      omega
    · omega
  have hqd_le_td : qdM D.M y ≤ td D.M y := card_le_card fun T hT => mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.2⟩
  have hqd_le_qM : qdM D.M y ≤ D.qM := card_le_card fun T hT => mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.1⟩
  have hqd_eq : qdM D.M y = (D.M.filter fun b => b.card = 4 ∧ y ∈ b).card := by
    unfold qdM; congr 1; ext b; simp only [mem_filter, Triples]
    refine ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, by omega⟩, h2, h3⟩⟩
  have hqd_dbq : qdM D.M y ≤ 8 - rdeg D.M D.A y - uOOf D.F_cols D.c D.A y - td D.M y := by rw [hqd_eq]; omega
  refine mem_genV2 (D.v2Of y) hr1 hr6 huO4 hru7 (by simp only [v2Of]; omega) (by simp only [v2Of]; omega)
    (by simp only [v2Of]; intro ⟨h1, h2, h3⟩; exact hno630 ⟨h1, by omega, h3⟩)
    (by simp only [v2Of]; omega) (by unfold v2Of; split_ifs <;> simp) ?_ ?_
  · intro hc1
    have hc0_in : D.c0 ∈ used D.c D.A y := by unfold v2Of at hc1; by_contra h; rw [if_neg h] at hc1; cases hc1
    have hc0_notF : D.c0 ∉ D.F_cols := fun h => (mem_sdiff.mp h).2 (by simp [c0])
    have huO1 : 1 ≤ uOOf D.F_cols D.c D.A y := card_pos.mpr ⟨D.c0, mem_sdiff.mpr ⟨hc0_in, hc0_notF⟩⟩
    have hc0_pair : ∃ p ∈ D.A, y ∈ p.1 ∧ p.2 = D.c0 := by
      rcases mem_union.mp hc0_in with ht | hp
      · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
        have hcblk3 : cblk D.c D.c0 = {D.F.Tx} := by
          obtain ⟨Z, hZ⟩ := card_eq_one.mp D.hcsz1
          dsimp only [c0]
          have hTxm : D.F.Tx ∈ cblk D.c D.F.i3 := mem_filter.mpr ⟨mem_attach _ _, D.F.hTxc⟩
          rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]
        have hTm : T ∈ cblk D.c D.c0 := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
        rw [hcblk3, mem_singleton] at hTm; subst hTm
        rw [D.F.hTx_eq] at hyT
        have hnotY : y ∉ ({D.x, D.F.w3, D.F.w4} : B) := by
          intro hm; rcases (show y = D.x ∨ y = D.F.w3 ∨ y = D.F.w4 by simpa using hm) with h | h | h
          · exact mem_pair_ne (mem_sdiff.mp hxy).1 h.symm
          · rw [h] at hy
            have hW : D.F.w3 ∈ (univ : Finset V) \ insert D.x (nb (remaining D.M D.A) D.x) := by rw [D.F.hWeq]; simp
            exact (mem_sdiff.mp hW).2 (mem_insert_of_mem hy)
          · rw [h] at hy
            have hW : D.F.w4 ∈ (univ : Finset V) \ insert D.x (nb (remaining D.M D.A) D.x) := by rw [D.F.hWeq]; simp
            exact (mem_sdiff.mp hW).2 (mem_insert_of_mem hy)
        exact (hnotY hyT).elim
      · exact mem_pc.mp hp
    obtain ⟨p0, hp0A, hyp0, _⟩ := hc0_pair
    have hac1 : 1 ≤ ac D.A y := card_pos.mpr ⟨p0, mem_filter.mpr ⟨hp0A, hyp0⟩⟩
    exact ⟨by simp only [v2Of]; omega, by simp only [v2Of]; omega⟩
  · intro hc0
    have hc0_no : D.c0 ∉ used D.c D.A y := by unfold v2Of at hc0; by_contra h; rw [if_pos h] at hc0; cases hc0
    have hne4 : uOOf D.F_cols D.c D.A y ≠ 4 := fun h4 => by
      have hu7 : (used D.c D.A y).card = 7 := by rw [used_card_eq_ac_add_td D.hA D.hc y]; omega
      have hall : used D.c D.A y = univ := eq_univ_of_card _ (by rw [hu7, Fintype.card_fin])
      exact hc0_no (hall ▸ mem_univ D.c0)
    have hxc0 : D.c0 ∈ used D.c D.A D.x := mem_union_left _ (mem_tc.mpr ⟨D.F.Tx, by rw [D.F.hTx_eq]; simp, D.F.hTxc⟩)
    have hle := suba2_rdeg_le_Nc0_of_not_c0 D.hA D.hmin hxc0 hc0_no
    rw [D.Nc0_eq_card_used] at hle
    have hx_in_nb : D.x ∈ nb (remaining D.M D.A) y := mem_nb.mpr (by rwa [Finset.pair_comm])
    have hnb_eq : (nb (remaining D.M D.A) y \ {D.x}).card = rdeg D.M D.A y - 1 := by
      have hnb : (nb (remaining D.M D.A) y).card = rdeg D.M D.A y :=
        nb_card (fun e he => pair2 (mem_sdiff.mp he).1) y
      rw [sdiff_singleton_eq_erase, card_erase_of_mem hx_in_nb, hnb]
    exact ⟨by simp only [v2Of]; exact hne4, by simp only [v2Of]; omega⟩

end SubA2State

end SubA2Setup

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
      ∀ f : I, f ∉ used c D v → f ∈ used c D w) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ T0 : ↑(Triples M), x ∈ T0.1 →
      csz c (c T0) = 1 → False

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
      ∀ f : I, f ∉ used c D v → f ∈ used c D w) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ T0 : ↑(Triples M), x ∈ T0.1 →
      2 ≤ csz c (c T0) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd
  have hne : ((Triples M).filter (fun T => x ∈ T)).Nonempty :=
    Finset.card_pos.mp (by change 0 < td M x; omega)
  rcases hne with ⟨T, hTf⟩
  rw [Finset.mem_filter] at hTf
  let T0 : ↑(Triples M) := ⟨T, hTf.1⟩
  have h1c : 1 ≤ csz c (c T0) := hpos (c T0)
  by_cases hc1 : csz c (c T0) = 1
  · exact h1 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hTf.2 hc1
  · exact h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hTf.2 (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
