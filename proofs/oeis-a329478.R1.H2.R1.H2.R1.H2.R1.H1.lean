import OMAReductions.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/243362
-- The seed polynomial, curve formulas, and coefficient tables are due to @MK-Henry.

open Polynomial

private def horner {A R : Type*} [Semiring R] (f : A → R) (x : R) : List A → R
  | [] => 0
  | a :: as => f a + x * horner f x as

private def addRows {A : Type*} (add : A → A → A) : List A → List A → List A
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => add x y :: addRows add xs ys

private def mulRows {A : Type*} (zero : A) (add mul : A → A → A)
    (xs ys : List A) : List A :=
  match xs with
  | [] => []
  | a :: as => addRows add (ys.map (mul a)) (zero :: mulRows zero add mul as ys)

private theorem horner_add {A R : Type*} [CommRing R]
    (f : A → R) (x : R) (add : A → A → A) (h : ∀ a b, f (add a b) = f a + f b)
    (xs ys : List A) : horner f x (addRows add xs ys) = horner f x xs + horner f x ys := by
  induction xs generalizing ys with
  | nil => simp [addRows, horner]
  | cons a as ih =>
    cases ys with
    | nil => simp [addRows, horner]
    | cons b bs => simp only [addRows, horner, h, ih, mul_add]; ring

private theorem horner_map {A R : Type*} [CommRing R] (f : A → R) (x : R)
    (g : A → A) (c : R) (h : ∀ a, f (g a) = c * f a) (xs : List A) :
    horner f x (xs.map g) = c * horner f x xs := by
  induction xs with
  | nil => simp [horner]
  | cons a as ih => simp only [List.map_cons, horner, h, ih]; ring

private theorem horner_mul {A R : Type*} [CommRing R] (f : A → R) (x : R)
    (zero : A) (add mul : A → A → A) (hz : f zero = 0)
    (ha : ∀ a b, f (add a b) = f a + f b) (hm : ∀ a b, f (mul a b) = f a * f b)
    (xs ys : List A) :
    horner f x (mulRows zero add mul xs ys) = horner f x xs * horner f x ys := by
  induction xs with
  | nil => simp [mulRows, horner]
  | cons a as ih =>
    simp only [mulRows, horner_add f x add ha, horner_map f x (mul a) (f a) (hm a),
      horner, hz, zero_add, ih]
    ring

private theorem horner_zero {A R : Type*} [CommRing R] (f : A → R) (x : R)
    (p : A → Bool) (h : ∀ a, p a = true → f a = 0) (xs : List A)
    (hz : xs.all p = true) : horner f x xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have hz' : p a = true ∧ as.all p = true := by simpa using hz
    simp [horner, h a hz'.1, ih hz'.2]

private abbrev Row := List ℤ
private abbrev Table := List Row
private def rowAdd : Row → Row → Row := addRows (· + ·)
private def rowMul : Row → Row → Row := mulRows 0 (· + ·) (· * ·)
private def tableAdd : Table → Table → Table := addRows rowAdd
private def tableMul : Table → Table → Table := mulRows [] rowAdd rowMul
private def tableNeg (a : Table) : Table := a.map (fun r => r.map Neg.neg)
private def tableInt (a : ℤ) : Table := [[a]]
private def octic : Row := [1, -1, 7, 7, 0, -7, 7, 1, 1]

private def readRow {O : Type*} [CommRing O] (k : O) : Row → O :=
  horner (fun z : ℤ => (z : O)) k

private noncomputable def readTable {O : Type*} [CommRing O] (k : O) : Table → O[X] :=
  horner (fun r => C (readRow k r)) X

private theorem readRow_add {O : Type*} [CommRing O] (k : O) (a b : Row) :
    readRow k (rowAdd a b) = readRow k a + readRow k b :=
  horner_add _ _ _ (fun _ _ => Int.cast_add ..) _ _

private theorem readRow_mul {O : Type*} [CommRing O] (k : O) (a b : Row) :
    readRow k (rowMul a b) = readRow k a * readRow k b :=
  horner_mul _ _ _ _ _ (Int.cast_zero) (fun _ _ => Int.cast_add ..)
    (fun _ _ => Int.cast_mul ..) _ _

private theorem readTable_add {O : Type*} [CommRing O] (k : O) (a b : Table) :
    readTable k (tableAdd a b) = readTable k a + readTable k b :=
  horner_add _ _ _ (fun _ _ => by rw [readRow_add, map_add]) _ _

private theorem readTable_mul {O : Type*} [CommRing O] (k : O) (a b : Table) :
    readTable k (tableMul a b) = readTable k a * readTable k b :=
  horner_mul (fun r => C (readRow k r)) X [] rowAdd rowMul (map_zero C)
    (fun _ _ => by rw [readRow_add, map_add]) (fun _ _ => by rw [readRow_mul, map_mul]) _ _

private theorem readTable_neg {O : Type*} [CommRing O] (k : O) (a : Table) :
    readTable k (tableNeg a) = -readTable k a := by
  unfold readTable tableNeg
  rw [horner_map _ _ _ (-1)]
  · simp
  · intro r
    rw [show readRow k (r.map Neg.neg) = -readRow k r by
      unfold readRow
      rw [horner_map _ _ _ (-1)]
      · simp
      · intro z; simp]
    simp

private theorem readTable_int {O : Type*} [CommRing O] (k : O) (a : ℤ) :
    readTable k (tableInt a) = (a : O[X]) := by
  simp [readTable, tableInt, horner, readRow]

private def certificate (left right quotient : Table) : Bool :=
  (tableAdd left (tableNeg (tableAdd right (tableMul [octic] quotient)))).all
    (fun row => row.all (fun z => z == 0))

private theorem readCertificate {O : Type*} [CommRing O] {k : O} (hk : readRow k octic = 0)
    {left right quotient : Table} (h : certificate left right quotient = true) :
    readTable k left = readTable k right := by
  have hz := horner_zero (fun r => C (readRow k r)) (X : O[X]) _ (fun row hr => by
    change C (horner (fun z : ℤ => (z : O)) k row) = 0
    rw [horner_zero _ _ _ (fun z hz => by simp [show z = 0 from beq_iff_eq.mp hz]) row hr,
      map_zero]) _ h
  change readTable k _ = 0 at hz
  rw [readTable_add, readTable_neg, readTable_add, readTable_mul] at hz
  have hOct : readTable k [octic] = 0 := by simp [readTable, horner, hk]
  apply sub_eq_zero.mp
  simpa [hOct, sub_eq_add_neg] using hz

private theorem coeff_readTable {O : Type*} [CommRing O] (k : O) (p : Table) (i : ℕ) :
    (readTable k p).coeff i = readRow k (p[i]?.getD []) := by
  induction p generalizing i with
  | nil => simp [readTable, readRow, horner]
  | cons a as ih =>
    cases i with
    | zero => simp [readTable, horner, coeff_add]
    | succ i =>
      simp only [readTable, horner, coeff_add, coeff_C, Nat.succ_ne_zero, if_false, coeff_X_mul,
        zero_add, List.getElem?_cons_succ]
      exact ih i

private theorem degree_readTable {O : Type*} [CommRing O] (k : O) (p : Table) {d : ℕ}
    (hp : p.length ≤ d + 1) : (readTable k p).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_readTable, List.getElem?_eq_none (by omega)]
  rfl

-- Row coefficients are ascending powers of the seed. Table rows are ascending powers of X.
-- Monic division proposes a quotient. The coefficient check certifies it independently.
private def rowQuotient : ℕ → Row → Row
  | 0, _ => []
  | fuel + 1, r =>
    if r.length < octic.length then [] else
      let term := List.replicate (r.length - octic.length) 0 ++ [r.getLastD 0]
      let rest := rowAdd r ((rowMul term octic).map Neg.neg)
      rowAdd term (rowQuotient fuel rest.dropLast)

private def checkIdentity (left right : Table) : Bool :=
  let difference := tableAdd left (tableNeg right)
  certificate left right (difference.map (fun row => rowQuotient row.length row))

private theorem readIdentity {O : Type*} [CommRing O] {k : O} (hk : readRow k octic = 0)
    {left right : Table} (h : checkIdentity left right = true) :
    readTable k left = readTable k right :=
  readCertificate hk h

private theorem unitScale {O : Type*} [CommRing O] (h2 : IsUnit (2 : O))
    (h5 : IsUnit (5 : O)) {d : O} {i j : ℕ} (hd : (2 : O) ^ i * 5 ^ j = d) :
    IsUnit d := hd ▸ (h2.pow i).mul (h5.pow j)

private theorem readTable_single {O : Type*} [CommRing O] (k : O) (r : Row) :
    readTable k [r] = C (readRow k r) := by simp [readTable, horner]

private def aRow : Row := [65, -60, 475, 350, -730, 439, 26, 67]

private def bRow : Row := [-17, 52, -192, 208, -107, 18, -12, 2]

private def gRow : Row := [2, 23, 26, -15, -15, 21, 4, 3]

private def nRows : Table :=
  [[178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195],
   [113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344],
   [-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608],
   [-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336],
   [-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768]]

private def dRows : Table :=
  [[],
   [-85, 260, -960, 1040, -535, 90, -60, 10],
   [-12, 72, 68, -600, 600, -236, 16, -36],
   [80]]

private def dnRows : Table :=
  [[113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344],
   [-156224, 176384, -949632, -1591040, 2445760, -1329152, -40448, -201216],
   [-41472, 28416, -366336, -145920, 430080, -281856, -22272, -43008],
   [-17408, -23552, -26624, 15360, 15360, -21504, -4096, -3072]]

private def ddRows : Table :=
  [[-85, 260, -960, 1040, -535, 90, -60, 10],
   [-24, 144, 136, -1200, 1200, -472, 32, -72],
   [240]]

-- Bézout coefficients scaled by 1000 to clear their denominators.
private def uRows : Table :=
  [[160275, -3855220, 7655565, 11179130, -4548190, -24071155, -5803770, -2702075],
   [24797864, 151178504, 145726016, 204404320, 360679920, 443747752, 111009592, 41125168],
   [-78412067, -102002158, -1843896591, -3344930250, -2460655070, 102817499, -23429324, 89563337]]

private def vRows : Table :=
  [[136260, -2649140, -1597560, 869000, 660400, -4295620, -896820, -521480],
   [-13585950, 14469640, -2847330, -56118660, -81932820, 4521310, -2600060, 2925550],
   [-29317464, 118313636, -148666556, -493152960, -415549160, 190493448, 30076188, 35083252],
   [-33966677, 54111422, -490194761, -881212870, -465766610, 439972189, 93419756, 66459807]]

private def fRows : Table := [[], rowMul [2] bRow, aRow, [32]]
private def wRows : Table := tableAdd (tableMul dnRows dRows) (tableNeg (tableMul nRows ddRows))
private def curveLeft : Table := tableMul (tableMul (tableMul (tableInt 6400) fRows) wRows) wRows
private def curveRight : Table :=
  tableMul (tableMul (tableMul [gRow] [gRow]) dRows)
    (tableAdd
      (tableAdd (tableMul (tableMul (tableMul (tableInt 32) nRows) nRows) nRows)
        (tableMul (tableMul (tableMul (tableMul (tableInt 256) [aRow]) nRows) nRows) dRows))
      (tableMul (tableMul (tableMul (tableMul (tableInt 131072) [bRow]) nRows) dRows) dRows))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem curveCertificate : checkIdentity curveLeft curveRight = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem bezoutCertificate :
    checkIdentity (tableAdd (tableMul uRows nRows)
      (tableMul (tableMul (tableInt 256) vRows) dRows)) (tableInt 20480000) = true := by
  decide +kernel


private def nLeadRow : Row := nRows[4]?.getD []

private def bInverse : Row := [-3711, -5814, -6763, -5610, -5470, 287, -132, 181]

private def discInverse : Row := [-7008, 30753, 31946, -3840, -29680, 28421, 4134, 4138]

private theorem leadingCertificate :
    checkIdentity (tableMul (tableMul [nLeadRow] [gRow]) [gRow]) (tableInt 512000) = true := by
  decide +kernel

private theorem bCertificate :
    checkIdentity (tableMul [bRow] [bInverse]) (tableInt 3200) = true := by decide +kernel

private theorem discCertificate :
    checkIdentity (tableMul (tableAdd (tableMul [aRow] [aRow])
      (tableNeg (tableMul [[256]] [bRow]))) [discInverse])
      (tableInt 409600) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro O _ k gt a b N Den Wp hk h30 hGt hA hB hN hD hWp
  have h2 : IsUnit (2 : O) := isUnit_of_mul_isUnit_left (y := 15) (by norm_num; exact h30)
  have h5 : IsUnit (5 : O) := isUnit_of_mul_isUnit_left (y := 6) (by norm_num; exact h30)
  have hkRow : readRow k octic = 0 := by
    norm_num [readRow, horner, octic]
    linear_combination hk
  have haRow : readRow k aRow = 32 * a := by
    norm_num [readRow, horner, aRow]
    linear_combination -hA
  have hbRow : readRow k bRow = 16 * b := by
    norm_num [readRow, horner, bRow]
    linear_combination -hB
  have hgRow : readRow k gRow = 5 * gt := by
    norm_num [readRow, horner, gRow]
    linear_combination -hGt
  have hn : (20480 : O[X]) * N = readTable k nRows := by
    norm_num [Fin.sum_univ_succ, map_add, map_mul, C_ofNat] at hN
    norm_num [readTable, nRows, readRow, horner, map_add, map_mul, C_ofNat]
    linear_combination hN
  have hd : (80 : O[X]) * Den = readTable k dRows := by
    norm_num [Fin.sum_univ_succ, map_add, map_mul, C_ofNat] at hD
    norm_num [readTable, dRows, readRow, horner, map_add, map_mul, C_ofNat]
    linear_combination hD
  have hdn : derivative (readTable k nRows) = readTable k dnRows := by
    simp [readTable, nRows, dnRows, horner, derivative_add, derivative_mul]
    norm_num [readRow, horner, map_add, map_mul, C_ofNat]
    ring
  have hdd : derivative (readTable k dRows) = readTable k ddRows := by
    simp [readTable, dRows, ddRows, horner, derivative_add, derivative_mul]
    norm_num [readRow, horner, map_add, map_mul, C_ofNat]
    ring
  have hn' := congrArg derivative hn
  have hd' := congrArg derivative hd
  rw [← C_ofNat 20480, derivative_C_mul, C_ofNat, hdn] at hn'
  rw [← C_ofNat 80, derivative_C_mul, C_ofNat, hdd] at hd'
  have hw : readTable k wRows = (1638400 : O[X]) * Wp := by
    rw [wRows, readTable_add, readTable_neg, readTable_mul, readTable_mul,
      ← hn', ← hd', ← hn, ← hd, hWp]
    ring
  have hf : readTable k fRows = 32 * (X ^ 3 + C a * X ^ 2 + C b * X) := by
    simp only [fRows, readTable, horner, readRow_mul, haRow, hbRow]
    norm_num [readRow, horner, map_mul, C_ofNat]
    ring
  have hCurve := readIdentity hkRow curveCertificate
  simp only [curveLeft, curveRight, readTable_mul, readTable_add, readTable_int,
    readTable_single, haRow, hbRow, hgRow, hf, hw, ← hn, ← hd, map_mul, C_ofNat] at hCurve
  norm_num at hCurve
  have hCurveScale : IsUnit (549755813888000000 : O[X]) := by
    have h2p : IsUnit (2 : O[X]) := by simpa only [C_ofNat] using h2.map (C : O →+* O[X])
    have h5p : IsUnit (5 : O[X]) := by simpa only [C_ofNat] using h5.map (C : O →+* O[X])
    exact unitScale h2p h5p (i := 45) (j := 6) (by norm_num)
  have hCurve' : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 =
      C (gt ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2) := by
    apply (IsUnit.mul_right_inj hCurveScale).mp
    rw [map_pow]
    linear_combination hCurve
  have hNScale : IsUnit (20480 : O) := unitScale h2 h5 (i := 12) (j := 1) (by norm_num)
  have hDScale : IsUnit (80 : O) := unitScale h2 h5 (i := 4) (j := 1) (by norm_num)
  have hBezScale : IsUnit (1000 : O) := unitScale h2 h5 (i := 3) (j := 3) (by norm_num)
  have hBez := readIdentity hkRow bezoutCertificate
  simp only [readTable_add, readTable_mul, readTable_int, ← hn, ← hd] at hBez
  norm_num at hBez
  have hNScalePoly : IsUnit (20480 : O[X]) := by
    simpa only [C_ofNat] using hNScale.map (C : O →+* O[X])
  have hBez' : readTable k uRows * N + readTable k vRows * Den = 1000 := by
    apply (IsUnit.mul_right_inj hNScalePoly).mp
    linear_combination hBez
  have hBezScalePoly : IsUnit (1000 : O[X]) := by
    simpa only [C_ofNat] using hBezScale.map (C : O →+* O[X])
  obtain ⟨invu, hi⟩ := hBezScalePoly.exists_left_inv
  have hBezout : ∃ U V : O[X], U * N + V * Den = 1 := by
    refine ⟨invu * readTable k uRows, invu * readTable k vRows, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, hBez', hi]
  have hnDegree : N.natDegree ≤ 4 := by
    rw [← natDegree_C_mul_of_isUnit hNScale N, C_ofNat, hn]
    exact degree_readTable k _ (by decide)
  have hdDegree : Den.natDegree ≤ 3 := by
    rw [← natDegree_C_mul_of_isUnit hDScale Den, C_ofNat, hd]
    exact degree_readTable k _ (by decide)
  have hwDegree : Wp.natDegree ≤ 6 := by
    rw [hWp]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · exact (natDegree_mul_le ..).trans (by have := natDegree_derivative_le N; omega)
    · exact (natDegree_mul_le ..).trans (by have := natDegree_derivative_le Den; omega)
  have hdLead : Den.coeff 3 = 1 := by
    have h := congrArg (fun P : O[X] => P.coeff 3) hd
    change ((80 : O[X]) * Den).coeff 3 = _ at h
    rw [coeff_ofNat_mul, coeff_readTable] at h
    norm_num [dRows, readRow, horner] at h
    apply (IsUnit.mul_right_inj hDScale).mp
    simpa using h
  have hnActual : 20480 * N.coeff 4 = readRow k nLeadRow := by
    have h := congrArg (fun P : O[X] => P.coeff 4) hn
    change ((20480 : O[X]) * N).coeff 4 = _ at h
    rw [coeff_ofNat_mul, coeff_readTable] at h
    exact h
  have hnLead : N.coeff 4 * gt ^ 2 = 1 := by
    have h := congrArg (fun P : O[X] => P.coeff 0) (readIdentity hkRow leadingCertificate)
    simp only [readTable_mul, readTable_single, ← map_mul, coeff_C_zero, readTable_int,
      ← C_eq_intCast, ← hnActual, hgRow] at h
    norm_num at h
    apply (IsUnit.mul_right_inj (hNScale.mul (h5.pow 2))).mp
    linear_combination h
  have hbUnit : IsUnit b := by
    have h := congrArg (fun P : O[X] => P.coeff 0) (readIdentity hkRow bCertificate)
    simp only [readTable_mul, readTable_single, ← map_mul, coeff_C_zero, readTable_int,
      ← C_eq_intCast, hbRow] at h
    have heq : (16 * b) * readRow k bInverse = 3200 := by simpa using h
    have hscaled : IsUnit ((16 * b) * readRow k bInverse) :=
      heq.symm ▸ unitScale h2 h5 (i := 7) (j := 2) (by norm_num)
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hscaled)
  have hdiscUnit : IsUnit (a ^ 2 - 4 * b) := by
    have h := congrArg (fun P : O[X] => P.coeff 0) (readIdentity hkRow discCertificate)
    simp only [readTable_add, readTable_neg, readTable_mul, readTable_single, readTable_int,
      ← C_eq_intCast, ← map_mul, coeff_C_zero, haRow, hbRow] at h
    norm_num [readRow, horner] at h
    have heq : (a ^ 2 - 4 * b) * (1024 * readRow k discInverse) = 409600 := by
      unfold readRow
      linear_combination h
    apply isUnit_of_mul_isUnit_left (y := 1024 * readRow k discInverse)
    rw [heq]
    exact unitScale h2 h5 (i := 14) (j := 2) (by norm_num)
  exact ⟨hCurve', hBezout, hnDegree, hnLead, hdDegree, hdLead, hwDegree, hbUnit, hdiscUnit⟩
