-- Credit: @GusEllerm
import OMAReductions.R_mo_514726_R3

namespace Mo514726R3H3

open Matrix MonoidAlgebra

private abbrev S := Matrix.SpecialLinearGroup (Fin 3) (ZMod 3)

private structure M3 where
  a00 : Nat
  a01 : Nat
  a02 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat
  deriving DecidableEq

private def M3.valid (m : M3) : Bool :=
  m.a00 < 3 && m.a01 < 3 && m.a02 < 3 &&
  m.a10 < 3 && m.a11 < 3 && m.a12 < 3 &&
  m.a20 < 3 && m.a21 < 3 && m.a22 < 3

private def M3.det3 (m : M3) : Nat :=
  let t1 := m.a00 * (m.a11 * m.a22 + 2 * m.a12 * m.a21)
  let t2 := m.a01 * (m.a12 * m.a20 + 2 * m.a10 * m.a22)
  let t3 := m.a02 * (m.a10 * m.a21 + 2 * m.a11 * m.a20)
  (t1 + t2 + t3) % 3

private def M3.mul (a b : M3) : M3 where
  a00 := (a.a00 * b.a00 + a.a01 * b.a10 + a.a02 * b.a20) % 3
  a01 := (a.a00 * b.a01 + a.a01 * b.a11 + a.a02 * b.a21) % 3
  a02 := (a.a00 * b.a02 + a.a01 * b.a12 + a.a02 * b.a22) % 3
  a10 := (a.a10 * b.a00 + a.a11 * b.a10 + a.a12 * b.a20) % 3
  a11 := (a.a10 * b.a01 + a.a11 * b.a11 + a.a12 * b.a21) % 3
  a12 := (a.a10 * b.a02 + a.a11 * b.a12 + a.a12 * b.a22) % 3
  a20 := (a.a20 * b.a00 + a.a21 * b.a10 + a.a22 * b.a20) % 3
  a21 := (a.a20 * b.a01 + a.a21 * b.a11 + a.a22 * b.a21) % 3
  a22 := (a.a20 * b.a02 + a.a21 * b.a12 + a.a22 * b.a22) % 3

private def M3.one : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

private def M3.decode (n : Nat) : M3 :=
  let a22 := n % 3; let n := n / 3
  let a21 := n % 3; let n := n / 3
  let a20 := n % 3; let n := n / 3
  let a12 := n % 3; let n := n / 3
  let a11 := n % 3; let n := n / 3
  let a10 := n % 3; let n := n / 3
  let a02 := n % 3; let n := n / 3
  let a01 := n % 3; let n := n / 3
  let a00 := n % 3
  ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩

private def M3.toMat (m : M3) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  ![![(m.a00 : ZMod 3), (m.a01 : ZMod 3), (m.a02 : ZMod 3)],
    ![(m.a10 : ZMod 3), (m.a11 : ZMod 3), (m.a12 : ZMod 3)],
    ![(m.a20 : ZMod 3), (m.a21 : ZMod 3), (m.a22 : ZMod 3)]]

private lemma natCast_mod_three (n : Nat) : ((n % 3 : Nat) : ZMod 3) = (n : ZMod 3) :=
  ZMod.natCast_mod n 3

private lemma toMat_mul (a b : M3) : (a.mul b).toMat = a.toMat * b.toMat := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [M3.toMat, M3.mul]

private lemma toMat_one : M3.one.toMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M3.toMat, M3.one]

private lemma toMat_det (m : M3) : m.toMat.det = (m.det3 : ZMod 3) := by
  rw [Matrix.det_fin_three]
  simp only [M3.toMat, M3.det3, natCast_mod_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  ring

private def M3.toSL (m : M3) (h : m.det3 = 1) : S :=
  ⟨m.toMat, by rw [toMat_det, h]; rfl⟩

private lemma det3_eq_one_of_cast {n : Nat} (hlt : n < 3) (h : (n : ZMod 3) = 1) : n = 1 := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
  exact hval

private lemma m3_mul_det (a b : M3) (ha : a.det3 = 1) (hb : b.det3 = 1) :
    (a.mul b).det3 = 1 := by
  have hlt : (a.mul b).det3 < 3 := Nat.mod_lt _ (by omega)
  apply det3_eq_one_of_cast hlt
  rw [← toMat_det, toMat_mul, Matrix.det_mul, toMat_det, toMat_det, ha, hb]
  norm_num

private lemma toSL_mul (a b : M3) (ha : a.det3 = 1) (hb : b.det3 = 1) :
    (a.mul b).toSL (m3_mul_det a b ha hb) = a.toSL ha * b.toSL hb := by
  apply Subtype.ext
  exact toMat_mul a b

private lemma toSL_one : M3.one.toSL rfl = 1 := by
  apply Subtype.ext
  exact toMat_one

private def mX : M3 := ⟨2, 2, 1, 1, 1, 1, 1, 0, 1⟩
private def mY : M3 := ⟨1, 2, 1, 2, 2, 1, 2, 0, 1⟩
private def mZ : M3 := ⟨0, 1, 2, 0, 0, 1, 1, 2, 1⟩
private def mG : M3 := ⟨0, 2, 0, 0, 1, 1, 2, 1, 0⟩
private def mH : M3 := ⟨0, 0, 2, 0, 1, 0, 1, 1, 1⟩

private lemma det_mX : mX.det3 = 1 := by decide
private lemma det_mY : mY.det3 = 1 := by decide
private lemma det_mZ : mZ.det3 = 1 := by decide
private lemma det_mG : mG.det3 = 1 := by decide
private lemma det_mH : mH.det3 = 1 := by decide

private def sX : S := mX.toSL det_mX
private def sY : S := mY.toSL det_mY
private def sZ : S := mZ.toSL det_mZ
private def sG : S := mG.toSL det_mG
private def sH : S := mH.toSL det_mH

private lemma sX_ne_one : sX ≠ 1 := by
  intro h
  have h00 := congrArg (fun u : S => u.1 0 0) h
  change (2 : ZMod 3) = (1 : ZMod 3) at h00
  exact absurd h00 (by decide)

private lemma sZ_eq_comm : sZ = sX * sY * sX⁻¹ * sY⁻¹ := by
  suffices h : sZ * sY * sX = sX * sY by
    calc sZ = (sZ * sY * sX) * sX⁻¹ * sY⁻¹ := by group
    _ = sX * sY * sX⁻¹ * sY⁻¹ := by rw [h]
  apply Subtype.ext
  change mZ.toMat * mY.toMat * mX.toMat = mX.toMat * mY.toMat
  rw [← toMat_mul, ← toMat_mul, ← toMat_mul]
  have heq : (mZ.mul mY).mul mX = mX.mul mY := by decide
  rw [heq]

private lemma sY_eq_conj : sY = sG * sX * sG⁻¹ := by
  suffices h : sY * sG = sG * sX by
    calc sY = (sY * sG) * sG⁻¹ := by group
    _ = sG * sX * sG⁻¹ := by rw [h]
  apply Subtype.ext
  change mY.toMat * mG.toMat = mG.toMat * mX.toMat
  rw [← toMat_mul, ← toMat_mul]
  have heq : mY.mul mG = mG.mul mX := by decide
  rw [heq]

private lemma sZ_eq_conj : sZ = sH * sX * sH⁻¹ := by
  suffices h : sZ * sH = sH * sX by
    calc sZ = (sZ * sH) * sH⁻¹ := by group
    _ = sH * sX * sH⁻¹ := by rw [h]
  apply Subtype.ext
  change mZ.toMat * mH.toMat = mH.toMat * mX.toMat
  rw [← toMat_mul, ← toMat_mul]
  have heq : mZ.mul mH = mH.mul mX := by decide
  rw [heq]

private def zPow : Nat → M3
  | 0 => ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
  | 1 => ⟨0, 1, 2, 0, 0, 1, 1, 2, 1⟩
  | 2 => ⟨2, 1, 0, 1, 2, 1, 1, 0, 2⟩
  | 3 => ⟨0, 2, 2, 1, 0, 2, 2, 2, 1⟩
  | 4 => ⟨2, 1, 1, 2, 2, 1, 1, 1, 1⟩
  | 5 => ⟨1, 1, 0, 1, 1, 1, 1, 0, 1⟩
  | 6 => ⟨0, 1, 0, 1, 0, 1, 1, 0, 0⟩
  | 7 => ⟨0, 0, 1, 1, 0, 0, 0, 1, 2⟩
  | 8 => ⟨1, 2, 1, 0, 1, 2, 2, 1, 0⟩
  | 9 => ⟨1, 0, 2, 2, 1, 0, 0, 2, 2⟩
  | 10 => ⟨2, 2, 1, 0, 2, 2, 2, 1, 1⟩
  | 11 => ⟨1, 1, 1, 2, 1, 1, 1, 1, 0⟩
  | 12 => ⟨1, 0, 1, 1, 1, 0, 0, 1, 0⟩
  | _ => M3.one

private def colK : Nat → Nat → Nat → Nat
  | 0, 0, 1 => 1
  | 0, 0, 2 => 1
  | 0, 1, 0 => 7
  | 0, 1, 1 => 6
  | 0, 1, 2 => 3
  | 0, 2, 0 => 7
  | 0, 2, 1 => 3
  | 0, 2, 2 => 6
  | 1, 0, 0 => 0
  | 1, 0, 1 => 10
  | 1, 0, 2 => 8
  | 1, 1, 0 => 12
  | 1, 1, 1 => 5
  | 1, 1, 2 => 4
  | 1, 2, 0 => 9
  | 1, 2, 1 => 11
  | 1, 2, 2 => 2
  | 2, 0, 0 => 0
  | 2, 0, 1 => 8
  | 2, 0, 2 => 10
  | 2, 1, 0 => 9
  | 2, 1, 1 => 2
  | 2, 1, 2 => 11
  | 2, 2, 0 => 12
  | 2, 2, 1 => 4
  | 2, 2, 2 => 5
  | _, _, _ => 0

private def zInvPow (k : Nat) : M3 := zPow ((13 - k) % 13)

private lemma zPow_det (k : Fin 13) : (zPow k.val).det3 = 1 := by
  fin_cases k <;> decide

private lemma zPow_toSL (k : Fin 13) : (zPow k.val).toSL (zPow_det k) = sZ ^ k.val := by
  have hstep : ∀ n : Nat, n < 12 → zPow (n + 1) = (zPow n).mul mZ := by
    intro n hn; interval_cases n <;> decide
  rcases k with ⟨n, hn⟩
  induction n with
  | zero => exact toSL_one
  | succ m ih =>
    have hm : m < 13 := by omega
    have hm12 : m < 12 := by omega
    rw [pow_succ, ← ih hm]
    apply Subtype.ext
    change (zPow (m + 1)).toMat = (zPow m).toMat * mZ.toMat
    rw [hstep m hm12, toMat_mul]

private lemma sZ_pow_13 : sZ ^ 13 = 1 := by
  have h12 : sZ ^ 12 = (zPow 12).toSL (zPow_det ⟨12, by omega⟩) := (zPow_toSL ⟨12, by omega⟩).symm
  rw [pow_succ, h12]
  apply Subtype.ext
  change (zPow 12).toMat * mZ.toMat = 1
  rw [← toMat_mul]
  have heq : (zPow 12).mul mZ = M3.one := by decide
  rw [heq, toMat_one]

private lemma colK_lt (a b c : Nat) : colK a b c < 13 := by
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> rcases c with _ | _ | _ | _ <;>
    simp [colK]

private def canonMat (m : M3) : M3 :=
  (zInvPow (colK m.a00 m.a10 m.a20)).mul m

private def canonKey (m : M3) : Nat :=
  (m.a00 - 1) * 729 + m.a01 * 243 + m.a02 * 81 +
  m.a11 * 27 + m.a12 * 9 + m.a21 * 3 + m.a22

private def unkeyM3 (k : Nat) : M3 :=
  let a22 := k % 3; let k := k / 3
  let a21 := k % 3; let k := k / 3
  let a12 := k % 3; let k := k / 3
  let a11 := k % 3; let k := k / 3
  let a02 := k % 3; let k := k / 3
  let a01 := k % 3; let k := k / 3
  let a00 := k + 1
  ⟨a00, a01, a02, 0, a11, a12, 0, a21, a22⟩

private def unkeySL (k : Nat) : S :=
  let m := unkeyM3 k
  if h : m.det3 = 1 then m.toSL h else 1

private lemma m3_mul_valid (a b : M3) : (a.mul b).valid = true := by
  simp only [M3.valid, M3.mul, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact decide_eq_true (Nat.mod_lt _ (by omega))

private lemma canonMat_valid (m : M3) : (canonMat m).valid = true :=
  m3_mul_valid _ m

private lemma canonMat_col0 (a b c : Fin 3) (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    let z := zInvPow (colK a.val b.val c.val)
    (z.a00 * a.val + z.a01 * b.val + z.a02 * c.val) % 3 ≠ 0 ∧
    (z.a10 * a.val + z.a11 * b.val + z.a12 * c.val) % 3 = 0 ∧
    (z.a20 * a.val + z.a21 * b.val + z.a22 * c.val) % 3 = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact absurd ⟨rfl, rfl, rfl⟩ hne
  all_goals decide

private lemma canonMat_det (m : M3) (hm : m.det3 = 1) : (canonMat m).det3 = 1 :=
  m3_mul_det _ m (zPow_det ⟨_, Nat.mod_lt _ (by omega)⟩) hm

private lemma col0_ne_zero_of_det (m : M3) (hm : m.det3 = 1) :
    ¬ (m.a00 = 0 ∧ m.a10 = 0 ∧ m.a20 = 0) := by
  rintro ⟨h0, h1, h2⟩
  simp [M3.det3, h0, h1, h2] at hm

private lemma canonKey_lt (m : M3) : canonKey (canonMat m) < 2048 := by
  have hcv := canonMat_valid m
  simp only [M3.valid, Bool.and_eq_true, decide_eq_true_eq] at hcv
  rcases hcv with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, _⟩, h11⟩, h12⟩, _⟩, h21⟩, h22⟩
  simp only [canonKey]
  omega

private lemma unkeySL_canonKey (m : M3) (hv : m.valid = true) (hm : m.det3 = 1) :
    unkeySL (canonKey (canonMat m)) = (canonMat m).toSL (canonMat_det m hm) := by
  have hv' := hv
  simp only [M3.valid, Bool.and_eq_true, decide_eq_true_eq] at hv'
  rcases hv' with ⟨⟨⟨⟨⟨⟨⟨⟨m00, _⟩, _⟩, m10⟩, _⟩, _⟩, m20⟩, _⟩, _⟩
  have hne : ¬ (⟨m.a00, m00⟩ = (0 : Fin 3) ∧ ⟨m.a10, m10⟩ = (0 : Fin 3) ∧ ⟨m.a20, m20⟩ = (0 : Fin 3)) := by
    intro h
    apply col0_ne_zero_of_det m hm
    exact ⟨congrArg Fin.val h.1, congrArg Fin.val h.2.1, congrArg Fin.val h.2.2⟩
  have hcol := canonMat_col0 ⟨m.a00, m00⟩ ⟨m.a10, m10⟩ ⟨m.a20, m20⟩ hne
  have hcv := canonMat_valid m
  simp only [M3.valid, Bool.and_eq_true, decide_eq_true_eq] at hcv
  rcases hcv with ⟨⟨⟨⟨⟨⟨⟨⟨c00, c01⟩, c02⟩, _⟩, c11⟩, c12⟩, _⟩, c21⟩, c22⟩
  have hc00_ne : (canonMat m).a00 ≠ 0 := hcol.1
  have hc10 : (canonMat m).a10 = 0 := hcol.2.1
  have hc20 : (canonMat m).a20 = 0 := hcol.2.2
  have hunkey : unkeyM3 (canonKey (canonMat m)) = canonMat m := by
    cases hcm : canonMat m with
    | mk b00 b01 b02 b10 b11 b12 b20 b21 b22 =>
      rw [hcm] at c00 c01 c02 c11 c12 c21 c22 hc00_ne hc10 hc20
      dsimp at c00 c01 c02 c11 c12 c21 c22 hc00_ne hc10 hc20
      subst hc10; subst hc20
      simp only [unkeyM3, canonKey]
      congr 1 <;> omega
  simp only [unkeySL, hunkey, canonMat_det m hm, dite_true]

private lemma toSL_eq_zPow_mul_canon (m : M3) (hm : m.det3 = 1) :
    m.toSL hm = sZ ^ (colK m.a00 m.a10 m.a20) * (canonMat m).toSL (canonMat_det m hm) := by
  set k := colK m.a00 m.a10 m.a20
  have hk : k < 13 := colK_lt m.a00 m.a10 m.a20
  have hk' : (13 - k) % 13 < 13 := Nat.mod_lt _ (by omega)
  have hinv : (zInvPow k).toSL (zPow_det ⟨_, hk'⟩) = sZ ^ ((13 - k) % 13) :=
    zPow_toSL ⟨_, hk'⟩
  have hcm : (canonMat m).toSL (canonMat_det m hm) = sZ ^ ((13 - k) % 13) * m.toSL hm := by
    rw [← hinv]
    exact toSL_mul (zInvPow k) m (zPow_det ⟨_, hk'⟩) hm
  rw [hcm, ← mul_assoc, ← pow_add]
  have hsum : k + (13 - k) % 13 = 0 ∨ k + (13 - k) % 13 = 13 := by omega
  rcases hsum with h0 | h13
  · rw [h0, pow_zero, one_mul]
  · rw [h13, sZ_pow_13, one_mul]

private lemma colK_zpow_eq : ∀ (k : Fin 13) (sgn : ZMod 3), sgn ≠ 0 →
    colK (((zPow k.val).a00 * sgn.val) % 3) (((zPow k.val).a10 * sgn.val) % 3)
      (((zPow k.val).a20 * sgn.val) % 3) = k.val := by
  decide +kernel

private lemma det_upper3 (u v : ZMod 3) (B : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hB : B.det ≠ 0) :
    (Matrix.of ![![B.det⁻¹, u, v], ![0, B 0 0, B 0 1], ![0, B 1 0, B 1 1]] :
      Matrix (Fin 3) (Fin 3) (ZMod 3)).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, sub_zero, add_zero]
  have h : B.det⁻¹ * B 0 0 * B 1 1 - B.det⁻¹ * B 0 1 * B 1 0 = B.det⁻¹ * B.det := by
    rw [Matrix.det_fin_two]; ring
  rw [h]
  exact inv_mul_cancel₀ hB

-- Part 1: Nat.card S = 5616, so any prime dividing Nat.card S is 2, 3, or 13.
private lemma card_SL3_eq : Nat.card S = 5616 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let CanonS := { c : S // c.1 1 0 = 0 ∧ c.1 2 0 = 0 }
  have hcol_ne : ∀ s : S, ¬ (s.1 0 0 = 0 ∧ s.1 1 0 = 0 ∧ s.1 2 0 = 0) := by
    intro s ⟨h0, h1, h2⟩
    have hd := s.2
    rw [Matrix.det_fin_three, h0, h1, h2] at hd
    simp at hd
  let getK (s : S) : Fin 13 :=
    ⟨colK (s.1 0 0).val (s.1 1 0).val (s.1 2 0).val, colK_lt _ _ _⟩
  have hinv_col : ∀ s : S,
      ((sZ ^ ((13 - (getK s).val) % 13) * s).1 1 0 = 0) ∧
      ((sZ ^ ((13 - (getK s).val) % 13) * s).1 2 0 = 0) := by
    intro s
    have hne : ¬ (⟨(s.1 0 0).val, (s.1 0 0).val_lt⟩ = (0 : Fin 3) ∧
                  ⟨(s.1 1 0).val, (s.1 1 0).val_lt⟩ = (0 : Fin 3) ∧
                  ⟨(s.1 2 0).val, (s.1 2 0).val_lt⟩ = (0 : Fin 3)) := by
      intro h
      apply hcol_ne s
      refine ⟨?_, ?_, ?_⟩
      · exact (ZMod.val_eq_zero _).mp (congrArg Fin.val h.1)
      · exact (ZMod.val_eq_zero _).mp (congrArg Fin.val h.2.1)
      · exact (ZMod.val_eq_zero _).mp (congrArg Fin.val h.2.2)
    have hc := canonMat_col0 ⟨(s.1 0 0).val, (s.1 0 0).val_lt⟩
      ⟨(s.1 1 0).val, (s.1 1 0).val_lt⟩ ⟨(s.1 2 0).val, (s.1 2 0).val_lt⟩ hne
    have hk' : (13 - (getK s).val) % 13 < 13 := Nat.mod_lt _ (by omega)
    have hz : sZ ^ ((13 - (getK s).val) % 13) = (zInvPow (getK s).val).toSL (zPow_det ⟨_, hk'⟩) :=
      (zPow_toSL ⟨_, hk'⟩).symm
    rw [hz]
    have h1 : (((zInvPow (getK s).val).toSL (zPow_det ⟨_, hk'⟩) * s).1 1 0) =
        ((((zInvPow (getK s).val).a10 * (s.1 0 0).val + (zInvPow (getK s).val).a11 * (s.1 1 0).val +
          (zInvPow (getK s).val).a12 * (s.1 2 0).val) % 3 : Nat) : ZMod 3) := by
      rw [natCast_mod_three]
      change ((zInvPow (getK s).val).toMat * s.1) 1 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp [M3.toMat]
    have h2 : (((zInvPow (getK s).val).toSL (zPow_det ⟨_, hk'⟩) * s).1 2 0) =
        ((((zInvPow (getK s).val).a20 * (s.1 0 0).val + (zInvPow (getK s).val).a21 * (s.1 1 0).val +
          (zInvPow (getK s).val).a22 * (s.1 2 0).val) % 3 : Nat) : ZMod 3) := by
      rw [natCast_mod_three]
      change ((zInvPow (getK s).val).toMat * s.1) 2 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp [M3.toMat]
    exact ⟨by rw [h1, hc.2.1]; rfl, by rw [h2, hc.2.2]; rfl⟩
  have hgetK_mul : ∀ (k : Fin 13) (c : CanonS), getK (sZ ^ k.val * c.1) = k := by
    intro k c
    apply Fin.ext
    have hc0 : c.1.1 0 0 ≠ 0 := by
      intro h0
      exact hcol_ne c.1 ⟨h0, c.2.1, c.2.2⟩
    have hz : sZ ^ k.val = (zPow k.val).toSL (zPow_det k) := (zPow_toSL k).symm
    have he0 : ((sZ ^ k.val * c.1).1 0 0).val = ((zPow k.val).a00 * (c.1.1 0 0).val) % 3 := by
      rw [hz]
      change (((zPow k.val).toMat * c.1.1) 0 0).val = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [M3.toMat, c.2.1, c.2.2, mul_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      conv_lhs => rw [← ZMod.natCast_zmod_val (c.1.1 0 0), ← Nat.cast_mul]
      exact ZMod.val_natCast 3 _
    have he1 : ((sZ ^ k.val * c.1).1 1 0).val = ((zPow k.val).a10 * (c.1.1 0 0).val) % 3 := by
      rw [hz]
      change (((zPow k.val).toMat * c.1.1) 1 0).val = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [M3.toMat, c.2.1, c.2.2, mul_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      conv_lhs => rw [← ZMod.natCast_zmod_val (c.1.1 0 0), ← Nat.cast_mul]
      exact ZMod.val_natCast 3 _
    have he2 : ((sZ ^ k.val * c.1).1 2 0).val = ((zPow k.val).a20 * (c.1.1 0 0).val) % 3 := by
      rw [hz]
      change (((zPow k.val).toMat * c.1.1) 2 0).val = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [M3.toMat, c.2.1, c.2.2, mul_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      conv_lhs => rw [← ZMod.natCast_zmod_val (c.1.1 0 0), ← Nat.cast_mul]
      exact ZMod.val_natCast 3 _
    change colK ((sZ ^ k.val * c.1).1 0 0).val ((sZ ^ k.val * c.1).1 1 0).val
      ((sZ ^ k.val * c.1).1 2 0).val = k.val
    rw [he0, he1, he2]
    exact colK_zpow_eq k (c.1.1 0 0) hc0
  let heq1 : S ≃ Fin 13 × CanonS :=
    { toFun := fun s => (getK s, ⟨sZ ^ ((13 - (getK s).val) % 13) * s, hinv_col s⟩)
      invFun := fun p => sZ ^ p.1.val * p.2.1
      left_inv := fun s => by
        dsimp
        rw [← mul_assoc, ← pow_add]
        have hlt := (getK s).isLt
        have hsum : (getK s).val + (13 - (getK s).val) % 13 = 0 ∨
            (getK s).val + (13 - (getK s).val) % 13 = 13 := by omega
        rcases hsum with h0 | h13
        · rw [h0, pow_zero, one_mul]
        · rw [h13, sZ_pow_13, one_mul]
      right_inv := fun ⟨k, c⟩ => by
        apply Prod.ext
        · exact hgetK_mul k c
        · apply Subtype.ext
          dsimp
          rw [hgetK_mul k c, ← mul_assoc, ← pow_add]
          have hlt := k.isLt
          have hsum : (13 - k.val) % 13 + k.val = 0 ∨ (13 - k.val) % 13 + k.val = 13 := by omega
          rcases hsum with h0 | h13
          · rw [h0, pow_zero, one_mul]
          · rw [h13, sZ_pow_13, one_mul] }
  let mkB (c : CanonS) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    ![![c.1.1 1 1, c.1.1 1 2], ![c.1.1 2 1, c.1.1 2 2]]
  have hmkB_det : ∀ c : CanonS, (mkB c).det = c.1.1 1 1 * c.1.1 2 2 - c.1.1 1 2 * c.1.1 2 1 := by
    intro c
    rw [Matrix.det_fin_two]
    rfl
  let heq2 : CanonS ≃ (ZMod 3 × ZMod 3) × { B : Matrix (Fin 2) (Fin 2) (ZMod 3) // B.det ≠ 0 } :=
    { toFun := fun c =>
        ((c.1.1 0 1, c.1.1 0 2),
         ⟨mkB c, by
           rw [hmkB_det c]
           have hd := c.1.2
           rw [Matrix.det_fin_three, c.2.1, c.2.2] at hd
           intro h0
           have : c.1.1 0 0 * (c.1.1 1 1 * c.1.1 2 2 - c.1.1 1 2 * c.1.1 2 1) = 1 := by
             linear_combination hd
           rw [h0, mul_zero] at this
           exact zero_ne_one this⟩)
      invFun := fun ⟨(u, v), ⟨B, hBne⟩⟩ =>
        ⟨⟨Matrix.of ![![B.det⁻¹, u, v], ![0, B 0 0, B 0 1], ![0, B 1 0, B 1 1]],
          det_upper3 u v B hBne⟩,
         ⟨rfl, rfl⟩⟩
      left_inv := fun c => by
        apply Subtype.ext; apply Subtype.ext
        ext i j
        have hd := c.1.2
        rw [Matrix.det_fin_three, c.2.1, c.2.2] at hd
        have hmul : (mkB c).det * c.1.1 0 0 = 1 := by
          rw [hmkB_det c]; linear_combination hd
        have hc00 : (mkB c).det⁻¹ = c.1.1 0 0 := inv_eq_of_mul_eq_one_right hmul
        fin_cases i <;> fin_cases j <;> simp [c.2.1, c.2.2, hc00, mkB]
      right_inv := fun ⟨(u, v), B⟩ => by
        apply Prod.ext
        · exact Prod.ext rfl rfl
        · apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> rfl }
  have hgl2 : Fintype.card { B : Matrix (Fin 2) (Fin 2) (ZMod 3) // B.det ≠ 0 } = 48 := by decide +kernel
  rw [Fintype.card_congr heq1, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_congr heq2, Fintype.card_prod, Fintype.card_prod, ZMod.card, hgl2]

private lemma prime_dvd_card_SL3 (p : Nat) (hp : p.Prime) (hd : p ∣ Nat.card S) :
    p = 2 ∨ p = 3 ∨ p = 13 := by
  rw [card_SL3_eq] at hd
  have h5616 : (5616 : Nat) = 2 ^ 4 * 3 ^ 3 * 13 := by norm_num
  rw [h5616] at hd
  rcases hp.dvd_mul.mp hd with h1 | h13
  · rcases hp.dvd_mul.mp h1 with h2 | h3
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    · right; left
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
  · right; right
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13

-- Part 2: Binary tree tally of depth 11 (2048 slots) for O(log 2048) kernel reduction
private inductive Tree
  | leaf (v : Nat)
  | node (l r : Tree)
  deriving DecidableEq

private def Tree.empty : Nat → Tree
  | 0 => .leaf 0
  | d + 1 => let t := Tree.empty d; .node t t

private def Tree.addAt : Nat → Nat → Nat → Nat → Tree → Tree
  | 0, _, delta, p, .leaf v => .leaf ((v + delta) % p)
  | d + 1, k, delta, p, .node l r =>
      if k % 2 = 0 then .node (Tree.addAt d (k / 2) delta p l) r
      else .node l (Tree.addAt d (k / 2) delta p r)
  | _, _, _, _, t => t

private def Tree.checkZero (p : Nat) : Nat → Tree → Bool
  | 0, .leaf v => v % p == 0
  | d + 1, .node l r => Tree.checkZero p d l && Tree.checkZero p d r
  | _, _ => false

private def Tree.checkOneAt (p : Nat) : Nat → Nat → Tree → Bool
  | 0, k, .leaf v => k == 0 && v % p == 1
  | d + 1, k, .node l r =>
      if k % 2 = 0 then Tree.checkOneAt p d (k / 2) l && Tree.checkZero p d r
      else Tree.checkZero p d l && Tree.checkOneAt p d (k / 2) r
  | _, _, _ => false

private def Tree.hasDepth : Nat → Tree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => Tree.hasDepth d l ∧ Tree.hasDepth d r
  | _, _ => False

private lemma Tree.empty_hasDepth (d : Nat) : (Tree.empty d).hasDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma Tree.addAt_hasDepth (d k delta p : Nat) (t : Tree) (ht : t.hasDepth d) :
    (Tree.addAt d k delta p t).hasDepth d := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | leaf v => trivial
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      dsimp [Tree.addAt]
      split_ifs
      · exact ⟨ih _ _ ht.1, ht.2⟩
      · exact ⟨ht.1, ih _ _ ht.2⟩

private noncomputable def Tree.eval (p : Nat) : Nat → Nat → Nat → Tree → MonoidAlgebra (ZMod p) S
  | 0, pre, _, .leaf v => MonoidAlgebra.single (unkeySL pre) (v : ZMod p)
  | d + 1, pre, bp, .node l r =>
      Tree.eval p d pre (2 * bp) l + Tree.eval p d (pre + bp) (2 * bp) r
  | _, _, _, _ => 0

private lemma Tree.eval_empty (p d pre bp : Nat) : Tree.eval p d pre bp (Tree.empty d) = 0 := by
  induction d generalizing pre bp with
  | zero => simp [Tree.empty, Tree.eval]
  | succ d ih => simp [Tree.empty, Tree.eval, ih]

private lemma Tree.eval_addAt (p d k delta pre bp : Nat) (t : Tree) (ht : t.hasDepth d)
    (hk : k < 2 ^ d) :
    Tree.eval p d pre bp (Tree.addAt d k delta p t) =
      Tree.eval p d pre bp t + MonoidAlgebra.single (unkeySL (pre + bp * k)) (delta : ZMod p) := by
  induction d generalizing k pre bp t with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    cases t with
    | leaf v =>
      simp only [Tree.addAt, Tree.eval, mul_zero, add_zero, ZMod.natCast_mod, Nat.cast_add,
        MonoidAlgebra.single_add]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      dsimp only [Tree.addAt]
      have hk' : k / 2 < 2 ^ d := by
        rw [pow_succ] at hk; omega
      split_ifs with heven
      · dsimp only [Tree.eval]
        rw [ih (k / 2) pre (2 * bp) l ht.1 hk']
        have hidx : pre + 2 * bp * (k / 2) = pre + bp * k := by
          have : 2 * (k / 2) = k := by omega
          calc pre + 2 * bp * (k / 2) = pre + bp * (2 * (k / 2)) := by ring
          _ = pre + bp * k := by rw [this]
        rw [hidx]; abel
      · dsimp only [Tree.eval]
        rw [ih (k / 2) (pre + bp) (2 * bp) r ht.2 hk']
        have hidx : pre + bp + 2 * bp * (k / 2) = pre + bp * k := by
          have : 2 * (k / 2) + 1 = k := by omega
          calc pre + bp + 2 * bp * (k / 2) = pre + bp * (2 * (k / 2) + 1) := by ring
          _ = pre + bp * k := by rw [this]
        rw [hidx]; abel

private lemma Tree.eval_eq_zero_of_checkZero (p d pre bp : Nat) (t : Tree)
    (hc : Tree.checkZero p d t = true) : Tree.eval p d pre bp t = 0 := by
  induction d generalizing pre bp t with
  | zero =>
    cases t with
    | leaf v =>
      simp only [Tree.checkZero, beq_iff_eq] at hc
      simp only [Tree.eval, ← ZMod.natCast_mod v p, hc, Nat.cast_zero, MonoidAlgebra.single_zero]
    | node _ _ => simp [Tree.checkZero] at hc
  | succ d ih =>
    cases t with
    | leaf _ => simp [Tree.checkZero] at hc
    | node l r =>
      simp only [Tree.checkZero, Bool.and_eq_true] at hc
      simp only [Tree.eval, ih _ _ _ hc.1, ih _ _ _ hc.2, add_zero]

private lemma Tree.eval_eq_single_of_checkOneAt (p d k pre bp : Nat) (t : Tree)
    (hc : Tree.checkOneAt p d k t = true) :
    Tree.eval p d pre bp t = MonoidAlgebra.single (unkeySL (pre + bp * k)) (1 : ZMod p) := by
  induction d generalizing k pre bp t with
  | zero =>
    cases t with
    | leaf v =>
      simp only [Tree.checkOneAt, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, hv⟩
      simp only [Tree.eval, mul_zero, add_zero, ← ZMod.natCast_mod v p, hv, Nat.cast_one]
    | node _ _ => simp [Tree.checkOneAt] at hc
  | succ d ih =>
    cases t with
    | leaf _ => simp [Tree.checkOneAt] at hc
    | node l r =>
      simp only [Tree.checkOneAt] at hc
      dsimp only [Tree.eval]
      split_ifs at hc with heven
      · simp only [Bool.and_eq_true] at hc
        rw [ih (k / 2) pre (2 * bp) l hc.1, Tree.eval_eq_zero_of_checkZero p d _ _ r hc.2, add_zero]
        have hidx : pre + 2 * bp * (k / 2) = pre + bp * k := by
          have : 2 * (k / 2) = k := by omega
          calc pre + 2 * bp * (k / 2) = pre + bp * (2 * (k / 2)) := by ring
          _ = pre + bp * k := by rw [this]
        rw [hidx]
      · simp only [Bool.and_eq_true] at hc
        rw [Tree.eval_eq_zero_of_checkZero p d _ _ l hc.1, ih (k / 2) (pre + bp) (2 * bp) r hc.2,
          zero_add]
        have hidx : pre + bp + 2 * bp * (k / 2) = pre + bp * k := by
          have : 2 * (k / 2) + 1 = k := by omega
          calc pre + bp + 2 * bp * (k / 2) = pre + bp * (2 * (k / 2) + 1) := by ring
          _ = pre + bp * k := by rw [this]
        rw [hidx]

-- Part 3: Right ideal generated by (single sZ 1 - 1)
private def InZIdeal (p : Nat) (u : MonoidAlgebra (ZMod p) S) : Prop :=
  ∃ rC : MonoidAlgebra (ZMod p) S, u = (MonoidAlgebra.single sZ (1 : ZMod p) - 1) * rC

private lemma inZIdeal_zero (p : Nat) : InZIdeal p 0 :=
  ⟨0, by simp⟩

private lemma inZIdeal_add {p : Nat} {u v : MonoidAlgebra (ZMod p) S}
    (hu : InZIdeal p u) (hv : InZIdeal p v) : InZIdeal p (u + v) := by
  rcases hu with ⟨r1, rfl⟩
  rcases hv with ⟨r2, rfl⟩
  exact ⟨r1 + r2, by rw [mul_add]⟩

private lemma inZIdeal_sub {p : Nat} {u v : MonoidAlgebra (ZMod p) S}
    (hu : InZIdeal p u) (hv : InZIdeal p v) : InZIdeal p (u - v) := by
  rcases hu with ⟨r1, rfl⟩
  rcases hv with ⟨r2, rfl⟩
  exact ⟨r1 - r2, by rw [mul_sub]⟩

private lemma inZIdeal_single_zpow (p : Nat) (k : Nat) (s : S) (c : ZMod p) :
    InZIdeal p (MonoidAlgebra.single (sZ ^ k * s) c - MonoidAlgebra.single s c) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, sub_self]
    exact inZIdeal_zero p
  | succ n ih =>
    have hstep : MonoidAlgebra.single (sZ ^ (n + 1) * s) c - MonoidAlgebra.single (sZ ^ n * s) c =
        (MonoidAlgebra.single sZ (1 : ZMod p) - 1) * MonoidAlgebra.single (sZ ^ n * s) c := by
      rw [sub_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, pow_succ', mul_assoc]
    have h1 : InZIdeal p (MonoidAlgebra.single (sZ ^ (n + 1) * s) c -
        MonoidAlgebra.single (sZ ^ n * s) c) := ⟨MonoidAlgebra.single (sZ ^ n * s) c, hstep⟩
    have htot := inZIdeal_add h1 ih
    simpa [sub_add_sub_cancel] using htot

private lemma inZIdeal_toSL_canon (p : Nat) (m : M3) (hv : m.valid = true) (hm : m.det3 = 1)
    (c : ZMod p) :
    InZIdeal p (MonoidAlgebra.single (m.toSL hm) c -
      MonoidAlgebra.single (unkeySL (canonKey (canonMat m))) c) := by
  rw [unkeySL_canonKey m hv hm]
  have h := inZIdeal_single_zpow p (colK m.a00 m.a10 m.a20)
    ((canonMat m).toSL (canonMat_det m hm)) c
  rwa [← toSL_eq_zPow_mul_canon m hm] at h

-- Part 4: Expanding a * rA into the binary tree
private def mZY : M3 := mZ.mul mY
private def mXG : M3 := mX.mul mG
private def mZG : M3 := mZ.mul mG

private lemma det_mZY : mZY.det3 = 1 := by decide
private lemma det_mXG : mXG.det3 = 1 := by decide
private lemma det_mZG : mZG.det3 = 1 := by decide

private lemma sZY_eq : mZY.toSL det_mZY = sZ * sY := toSL_mul mZ mY det_mZ det_mY
private lemma sXG_eq : mXG.toSL det_mXG = sX * sG := toSL_mul mX mG det_mX det_mG
private lemma sZG_eq : mZG.toSL det_mZG = sZ * sG := toSL_mul mZ mG det_mZ det_mG

private def addTerm (p : Nat) (t : Tree) (entry : Nat × Nat) : Tree :=
  let s := M3.decode entry.1
  let cf := entry.2 % p
  let ncf := (p - cf) % p
  let t1 := Tree.addAt 11 (canonKey (canonMat s)) cf p t
  let t2 := Tree.addAt 11 (canonKey (canonMat (mZY.mul s))) ncf p t1
  let t3 := Tree.addAt 11 (canonKey (canonMat (mXG.mul s))) cf p t2
  let t4 := Tree.addAt 11 (canonKey (canonMat (mZG.mul s))) ncf p t3
  Tree.addAt 11 (canonKey (canonMat (mH.mul s))) ncf p t4

private def buildTree (p : Nat) (L : List (Nat × Nat)) : Tree :=
  L.foldl (addTerm p) (Tree.empty 11)

private def validCert (L : List (Nat × Nat)) : Bool :=
  L.all fun e => let s := M3.decode e.1; s.valid && (s.det3 == 1)

private noncomputable def aElem (p : Nat) : MonoidAlgebra (ZMod p) S :=
  (1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (sZ * sY) (1 : ZMod p) +
    (MonoidAlgebra.single sX (1 : ZMod p) - MonoidAlgebra.single sZ (1 : ZMod p)) *
      MonoidAlgebra.single sG (1 : ZMod p) -
    MonoidAlgebra.single sH (1 : ZMod p)

private noncomputable def evalCert (p : Nat) (L : List (Nat × Nat)) : MonoidAlgebra (ZMod p) S :=
  L.foldl (fun acc e =>
    let s := M3.decode e.1
    if h : s.det3 = 1 then acc + MonoidAlgebra.single (s.toSL h) (e.2 : ZMod p) else acc) 0

private lemma addTerm_hasDepth (p : Nat) (t : Tree) (ht : t.hasDepth 11) (e : Nat × Nat) :
    (addTerm p t e).hasDepth 11 := by
  dsimp [addTerm]
  exact Tree.addAt_hasDepth _ _ _ _ _ (Tree.addAt_hasDepth _ _ _ _ _
    (Tree.addAt_hasDepth _ _ _ _ _ (Tree.addAt_hasDepth _ _ _ _ _
      (Tree.addAt_hasDepth _ _ _ _ _ ht))))

private lemma neg_cf_cast (p cf : Nat) (hp : 0 < p) :
    (((p - cf % p) % p : Nat) : ZMod p) = -(cf : ZMod p) := by
  rw [ZMod.natCast_mod]
  have hle : cf % p ≤ p := le_of_lt (Nat.mod_lt cf hp)
  rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private lemma aElem_mul_single_sub_addTerm (p : Nat) (hp : 0 < p) (t : Tree)
    (ht : t.hasDepth 11) (e : Nat × Nat)
    (hv : (M3.decode e.1).valid = true) (hd : (M3.decode e.1).det3 = 1) :
    InZIdeal p (aElem p * MonoidAlgebra.single ((M3.decode e.1).toSL hd) (e.2 : ZMod p) -
      (Tree.eval p 11 0 1 (addTerm p t e) - Tree.eval p 11 0 1 t)) := by
  set s := M3.decode e.1
  set cf := e.2 % p
  set ncf := (p - cf) % p
  have ht1 := Tree.addAt_hasDepth 11 (canonKey (canonMat s)) cf p t ht
  have ht2 := Tree.addAt_hasDepth 11 (canonKey (canonMat (mZY.mul s))) ncf p _ ht1
  have ht3 := Tree.addAt_hasDepth 11 (canonKey (canonMat (mXG.mul s))) cf p _ ht2
  have ht4 := Tree.addAt_hasDepth 11 (canonKey (canonMat (mZG.mul s))) ncf p _ ht3
  have hd_zy := m3_mul_det mZY s det_mZY hd
  have hd_xg := m3_mul_det mXG s det_mXG hd
  have hd_zg := m3_mul_det mZG s det_mZG hd
  have hd_h := m3_mul_det mH s det_mH hd
  have hv_zy := m3_mul_valid mZY s
  have hv_xg := m3_mul_valid mXG s
  have hv_zg := m3_mul_valid mZG s
  have hv_h := m3_mul_valid mH s
  have hdiff : Tree.eval p 11 0 1 (addTerm p t e) - Tree.eval p 11 0 1 t =
      MonoidAlgebra.single (unkeySL (canonKey (canonMat s))) (e.2 : ZMod p) -
      MonoidAlgebra.single (unkeySL (canonKey (canonMat (mZY.mul s)))) (e.2 : ZMod p) +
      MonoidAlgebra.single (unkeySL (canonKey (canonMat (mXG.mul s)))) (e.2 : ZMod p) -
      MonoidAlgebra.single (unkeySL (canonKey (canonMat (mZG.mul s)))) (e.2 : ZMod p) -
      MonoidAlgebra.single (unkeySL (canonKey (canonMat (mH.mul s)))) (e.2 : ZMod p) := by
    dsimp only [addTerm]
    rw [Tree.eval_addAt p 11 _ _ 0 1 _ ht4 (canonKey_lt _)]
    rw [Tree.eval_addAt p 11 _ _ 0 1 _ ht3 (canonKey_lt _)]
    rw [Tree.eval_addAt p 11 _ _ 0 1 _ ht2 (canonKey_lt _)]
    rw [Tree.eval_addAt p 11 _ _ 0 1 _ ht1 (canonKey_lt _)]
    rw [Tree.eval_addAt p 11 _ _ 0 1 _ ht (canonKey_lt _)]
    have hcf : (cf : ZMod p) = (e.2 : ZMod p) := ZMod.natCast_mod e.2 p
    have hncf : (ncf : ZMod p) = -(e.2 : ZMod p) := neg_cf_cast p e.2 hp
    simp only [zero_add, one_mul, hcf, hncf, neg_cf_cast p e.2 hp, MonoidAlgebra.single_neg]
    generalize Tree.eval p 11 0 1 t = u0
    generalize MonoidAlgebra.single (unkeySL (canonKey (canonMat s))) (e.2 : ZMod p) = u1
    generalize MonoidAlgebra.single (unkeySL (canonKey (canonMat (mZY.mul s)))) (e.2 : ZMod p) = u2
    generalize MonoidAlgebra.single (unkeySL (canonKey (canonMat (mXG.mul s)))) (e.2 : ZMod p) = u3
    generalize MonoidAlgebra.single (unkeySL (canonKey (canonMat (mZG.mul s)))) (e.2 : ZMod p) = u4
    generalize MonoidAlgebra.single (unkeySL (canonKey (canonMat (mH.mul s)))) (e.2 : ZMod p) = u5
    abel
  have ha_exp : aElem p * MonoidAlgebra.single (s.toSL hd) (e.2 : ZMod p) =
      MonoidAlgebra.single (s.toSL hd) (e.2 : ZMod p) -
      MonoidAlgebra.single ((mZY.mul s).toSL hd_zy) (e.2 : ZMod p) +
      MonoidAlgebra.single ((mXG.mul s).toSL hd_xg) (e.2 : ZMod p) -
      MonoidAlgebra.single ((mZG.mul s).toSL hd_zg) (e.2 : ZMod p) -
      MonoidAlgebra.single ((mH.mul s).toSL hd_h) (e.2 : ZMod p) := by
    simp only [aElem, sub_mul, add_mul, one_mul, MonoidAlgebra.single_mul_single,
      toSL_mul mZY s det_mZY hd, toSL_mul mXG s det_mXG hd, toSL_mul mZG s det_mZG hd,
      toSL_mul mH s det_mH hd, sZY_eq, sXG_eq, sZG_eq, mul_assoc]
    change _ - _ + (_ - _) - MonoidAlgebra.single (mH.toSL det_mH * s.toSL hd) (e.2 : ZMod p) = _
    abel
  rw [hdiff, ha_exp]
  have i1 := inZIdeal_toSL_canon p s hv hd (e.2 : ZMod p)
  have i2 := inZIdeal_toSL_canon p (mZY.mul s) hv_zy hd_zy (e.2 : ZMod p)
  have i3 := inZIdeal_toSL_canon p (mXG.mul s) hv_xg hd_xg (e.2 : ZMod p)
  have i4 := inZIdeal_toSL_canon p (mZG.mul s) hv_zg hd_zg (e.2 : ZMod p)
  have i5 := inZIdeal_toSL_canon p (mH.mul s) hv_h hd_h (e.2 : ZMod p)
  have hcomb := inZIdeal_sub (inZIdeal_sub (inZIdeal_add (inZIdeal_sub i1 i2) i3) i4) i5
  convert hcomb using 1
  abel

private lemma verify_cert (p : Nat) (hp : 0 < p) (L : List (Nat × Nat))
    (hvalid : validCert L = true)
    (hcheck : Tree.checkOneAt p 11 (canonKey M3.one) (buildTree p L) = true) :
    ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
      aElem p * rA +
      (MonoidAlgebra.single sX (1 : ZMod p) - MonoidAlgebra.single sZ (1 : ZMod p)) *
        ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single sY (1 : ZMod p)) * rB +
      (MonoidAlgebra.single sZ (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1 := by
  have hfold : ∀ (M : List (Nat × Nat)) (acc : MonoidAlgebra (ZMod p) S) (t : Tree),
      t.hasDepth 11 →
      validCert M = true →
      InZIdeal p (aElem p * acc - Tree.eval p 11 0 1 t) →
      InZIdeal p (aElem p * (M.foldl (fun a e =>
        let s := M3.decode e.1
        if h : s.det3 = 1 then a + MonoidAlgebra.single (s.toSL h) (e.2 : ZMod p) else a) acc) -
        Tree.eval p 11 0 1 (M.foldl (addTerm p) t)) := by
    intro M
    induction M with
    | nil => intro acc t _ _ hinv; exact hinv
    | cons e tl ih =>
      intro acc t ht hv hinv
      simp only [validCert, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨⟨hve, hde⟩, hvtl⟩
      dsimp only [List.foldl_cons]
      simp only [hde, dite_true]
      apply ih _ _ (addTerm_hasDepth p t ht e) hvtl
      have hstep := aElem_mul_single_sub_addTerm p hp t ht e hve hde
      have hadd := inZIdeal_add hinv hstep
      convert hadd using 1
      rw [mul_add]
      abel
  have hres := hfold L 0 (Tree.empty 11) (Tree.empty_hasDepth 11) hvalid (by
    rw [mul_zero, Tree.eval_empty, sub_zero]
    exact inZIdeal_zero p)
  have heval : Tree.eval p 11 0 1 (buildTree p L) = 1 := by
    rw [Tree.eval_eq_single_of_checkOneAt p 11 (canonKey M3.one) 0 1 (buildTree p L) hcheck]
    simp only [zero_add, one_mul]
    have h1 : unkeySL (canonKey M3.one) = 1 := by
      have : unkeyM3 (canonKey M3.one) = M3.one := by decide
      simp only [unkeySL, this, show M3.one.det3 = 1 from rfl, dite_true]
      exact toSL_one
    rw [h1]
    rfl
  change InZIdeal p (aElem p * evalCert p L - Tree.eval p 11 0 1 (buildTree p L)) at hres
  rw [heval] at hres
  have hneg := inZIdeal_sub (inZIdeal_zero p) hres
  rw [zero_sub, neg_sub] at hneg
  rcases hneg with ⟨rC, hrC⟩
  refine ⟨evalCert p L, 0, rC, ?_⟩
  rw [mul_zero, add_zero, ← hrC]
  abel

private def cert2 : List (Nat × Nat) := [
  (829, 1), (832, 1), (833, 1), (857, 1), (859, 1), (860, 1), (862, 1), (884, 1), (885, 1), (886, 1), (887, 1), (888, 1),
  (890, 1), (901, 1), (902, 1), (904, 1), (905, 1), (906, 1), (927, 1), (930, 1), (932, 1), (933, 1), (934, 1), (935, 1),
  (954, 1), (956, 1), (957, 1), (958, 1), (959, 1), (961, 1), (975, 1), (976, 1), (984, 1), (986, 1), (993, 1), (994, 1),
  (995, 1), (1002, 1), (1021, 1), (1029, 1), (1030, 1), (1031, 1), (1038, 1), (1039, 1), (1040, 1), (1057, 1), (1058, 1), (1068, 1),
  (1069, 1), (1071, 1), (1072, 1), (1073, 1), (1083, 1), (1097, 1), (1098, 1), (1122, 1), (1127, 1), (1139, 1), (1145, 1), (1160, 1),
  (1164, 1), (1166, 1), (1170, 1), (1186, 1), (1187, 1), (1191, 1), (1197, 1), (1199, 1), (1212, 1), (1213, 1), (1214, 1), (1222, 1),
  (1223, 1), (1230, 1), (1232, 1), (1249, 1), (1258, 1), (1259, 1), (1275, 1), (1276, 1), (1277, 1), (1285, 1), (1293, 1), (1295, 1),
  (1302, 1), (1303, 1), (1308, 1), (1316, 1), (1330, 1), (1335, 1), (1337, 1), (1342, 1), (1343, 1), (1358, 1), (1362, 1), (1363, 1),
  (1364, 1), (1369, 1), (1383, 1), (1384, 1), (1385, 1), (1399, 1), (1414, 1), (1415, 1), (1427, 1), (1437, 1), (1438, 1), (1439, 1),
  (1441, 1), (1452, 1), (1453, 1), (1454, 1), (1549, 1), (1553, 1), (1556, 1), (1575, 1), (1578, 1), (1579, 1), (1580, 1), (1602, 1),
  (1603, 1), (1605, 1), (1606, 1), (1609, 1), (1610, 1), (1638, 1), (1640, 1), (1643, 1), (1644, 1), (1646, 1), (1667, 1), (1670, 1),
  (1671, 1), (1692, 1), (1694, 1), (1698, 1), (1699, 1), (1717, 1), (1725, 1), (1727, 1), (1744, 1), (1752, 1), (1754, 1), (1761, 1),
  (1762, 1), (1763, 1), (1770, 1), (1771, 1), (1772, 1), (1779, 1), (1781, 1), (1788, 1), (1790, 1), (1791, 1), (1792, 1), (1793, 1),
  (1805, 1), (1817, 1), (1820, 1), (1844, 1), (1846, 1), (1847, 1), (1858, 1), (1869, 1), (1871, 1), (1875, 1), (1882, 1), (1897, 1),
  (1904, 1), (1909, 1), (1923, 1), (1925, 1), (1931, 1), (1936, 1), (1937, 1), (1947, 1), (1949, 1), (1965, 1), (1975, 1), (1976, 1),
  (1984, 1), (2001, 1), (2002, 1), (2003, 1), (2019, 1), (2020, 1), (2021, 1), (2029, 1), (2030, 1), (2035, 1), (2050, 1), (2056, 1),
  (2061, 1), (2076, 1), (2077, 1), (2078, 1), (2082, 1), (2083, 1), (2088, 1), (2103, 1), (2224, 1), (2225, 1), (2227, 1), (2228, 1),
  (2259, 1), (2260, 1), (2263, 1), (2264, 1), (2265, 1), (2267, 1), (2305, 1), (2309, 1), (2310, 1), (2343, 1), (2346, 1), (2385, 1),
  (2435, 1)
]

private def cert3 : List (Nat × Nat) := [
  (828, 2), (829, 2), (831, 2), (832, 2), (834, 2), (835, 1), (836, 1), (856, 2), (857, 2), (859, 2), (860, 1), (884, 1),
  (885, 1), (888, 2), (889, 1), (890, 2), (900, 1), (901, 1), (902, 2), (903, 1), (905, 1), (906, 2), (908, 1), (928, 1),
  (929, 2), (933, 2), (934, 1), (935, 1), (954, 1), (955, 1), (956, 2), (959, 2), (960, 2), (975, 2), (984, 1), (986, 1),
  (994, 1), (1002, 1), (1003, 2), (1011, 2), (1012, 2), (1013, 2), (1020, 1), (1021, 1), (1022, 2), (1029, 1), (1030, 2), (1031, 2),
  (1039, 2), (1047, 2), (1048, 1), (1049, 2), (1056, 1), (1057, 2), (1068, 1), (1069, 1), (1070, 1), (1071, 2), (1072, 2), (1095, 2),
  (1097, 2), (1098, 2), (1099, 2), (1110, 2), (1111, 2), (1112, 2), (1122, 1), (1124, 2), (1127, 1), (1137, 2), (1138, 1), (1139, 1),
  (1143, 1), (1145, 2), (1158, 1), (1159, 2), (1160, 2), (1164, 2), (1165, 2), (1166, 1), (1170, 2), (1171, 2), (1172, 2), (1185, 1),
  (1192, 1), (1193, 1), (1197, 1), (1198, 1), (1212, 1), (1213, 2), (1214, 1), (1221, 1), (1222, 2), (1223, 2), (1230, 1), (1231, 2),
  (1239, 1), (1248, 1), (1249, 1), (1250, 1), (1258, 2), (1259, 2), (1268, 1), (1275, 1), (1277, 1), (1284, 1), (1286, 1), (1293, 1),
  (1294, 2), (1295, 1), (1302, 1), (1303, 2), (1304, 2), (1309, 1), (1315, 2), (1316, 2), (1329, 2), (1330, 1), (1331, 2), (1335, 1),
  (1336, 2), (1337, 1), (1341, 2), (1342, 1), (1343, 1), (1357, 2), (1358, 2), (1362, 1), (1363, 2), (1364, 2), (1368, 1), (1369, 2),
  (1383, 1), (1384, 2), (1385, 2), (1387, 1), (1399, 2), (1412, 2), (1413, 2), (1426, 1), (1427, 1), (1437, 2), (1438, 1), (1439, 1),
  (1440, 1), (1441, 1), (1453, 1), (1454, 2), (1549, 1), (1550, 1), (1551, 2), (1552, 1), (1553, 1), (1554, 2), (1555, 2), (1575, 1),
  (1576, 2), (1577, 1), (1578, 1), (1579, 2), (1581, 2), (1582, 1), (1583, 1), (1602, 1), (1603, 2), (1605, 1), (1606, 2), (1607, 2),
  (1608, 1), (1609, 2), (1639, 2), (1640, 1), (1641, 2), (1642, 1), (1643, 1), (1644, 1), (1645, 1), (1666, 2), (1667, 2), (1668, 1),
  (1670, 2), (1672, 1), (1692, 1), (1693, 1), (1694, 1), (1695, 1), (1697, 2), (1698, 2), (1700, 1), (1708, 2), (1709, 1), (1716, 1),
  (1725, 2), (1734, 2), (1735, 2), (1736, 1), (1743, 2), (1744, 1), (1745, 2), (1752, 2), (1753, 2), (1754, 1), (1761, 2), (1762, 2),
  (1763, 2), (1770, 1), (1771, 1), (1772, 2), (1779, 1), (1781, 1), (1788, 2), (1789, 2), (1790, 2), (1791, 2), (1792, 2), (1793, 1),
  (1805, 1), (1815, 2), (1816, 1), (1818, 2), (1820, 2), (1830, 1), (1832, 1), (1842, 2), (1843, 1), (1844, 2), (1847, 2), (1857, 1),
  (1859, 1), (1877, 2), (1881, 1), (1882, 1), (1883, 1), (1896, 1), (1902, 1), (1903, 2), (1908, 1), (1909, 1), (1910, 1), (1923, 2),
  (1924, 2), (1929, 2), (1935, 1), (1949, 1), (1956, 2), (1957, 1), (1958, 1), (1965, 2), (1966, 2), (1967, 2), (1974, 2), (1975, 1),
  (1976, 2), (1983, 2), (1984, 2), (1992, 1), (1993, 2), (2001, 2), (2028, 2), (2034, 1), (2121, 2), (2124, 2), (2224, 1), (2225, 2),
  (2226, 2), (2227, 2), (2229, 1), (2230, 1), (2259, 1), (2260, 2), (2261, 1), (2262, 1), (2263, 2), (2266, 1), (2306, 1), (2307, 1),
  (2309, 1), (2310, 2), (2311, 2), (2340, 2), (2341, 2), (2345, 1), (2346, 2), (2385, 2), (2386, 2), (2389, 2), (2390, 1), (2392, 2),
  (2421, 1), (2422, 1), (2425, 2), (2428, 1), (2435, 2), (2438, 1), (2441, 2), (2447, 2), (2453, 1), (2456, 2), (2459, 2)
]

private def cert13 : List (Nat × Nat) := [
  (828, 10), (831, 2), (832, 5), (833, 7), (834, 11), (835, 8), (836, 4), (855, 5), (856, 4), (857, 9), (859, 6), (860, 3),
  (861, 8), (862, 1), (863, 10), (882, 12), (883, 7), (884, 12), (885, 6), (886, 2), (887, 12), (888, 9), (889, 12), (890, 11),
  (900, 9), (901, 4), (902, 8), (903, 11), (904, 11), (905, 5), (906, 11), (907, 4), (908, 9), (927, 1), (928, 5), (929, 11),
  (930, 4), (931, 1), (932, 10), (933, 12), (934, 5), (935, 5), (954, 4), (955, 6), (957, 6), (958, 2), (959, 2), (960, 2),
  (961, 3), (962, 4), (975, 10), (976, 3), (977, 4), (984, 10), (985, 4), (986, 8), (993, 5), (994, 3), (995, 2), (1002, 1),
  (1003, 11), (1004, 10), (1011, 10), (1012, 4), (1013, 11), (1020, 6), (1022, 9), (1029, 7), (1031, 9), (1038, 8), (1039, 11), (1040, 5),
  (1047, 6), (1048, 7), (1049, 2), (1056, 4), (1058, 12), (1069, 8), (1070, 8), (1071, 6), (1072, 9), (1073, 11), (1083, 5), (1084, 4),
  (1085, 4), (1095, 4), (1096, 1), (1097, 1), (1098, 5), (1099, 2), (1100, 9), (1110, 3), (1111, 4), (1112, 12), (1122, 8), (1123, 10),
  (1124, 3), (1125, 1), (1127, 5), (1138, 6), (1139, 8), (1143, 4), (1144, 7), (1145, 6), (1158, 10), (1159, 7), (1160, 1), (1164, 12),
  (1165, 10), (1166, 10), (1170, 2), (1171, 1), (1172, 1), (1185, 5), (1186, 4), (1187, 5), (1193, 2), (1197, 6), (1198, 4), (1199, 2),
  (1212, 10), (1213, 1), (1214, 10), (1221, 8), (1222, 5), (1223, 2), (1230, 10), (1231, 6), (1232, 3), (1239, 5), (1241, 2), (1248, 10),
  (1249, 4), (1250, 9), (1257, 9), (1258, 2), (1259, 3), (1266, 4), (1267, 7), (1268, 4), (1276, 1), (1277, 5), (1284, 4), (1285, 3),
  (1286, 2), (1293, 11), (1294, 10), (1295, 8), (1302, 1), (1303, 8), (1304, 5), (1308, 6), (1309, 11), (1310, 12), (1314, 1), (1315, 11),
  (1316, 7), (1329, 6), (1330, 3), (1331, 2), (1335, 6), (1336, 8), (1337, 3), (1341, 12), (1342, 11), (1343, 9), (1356, 5), (1357, 9),
  (1358, 6), (1362, 6), (1363, 3), (1364, 1), (1369, 10), (1370, 2), (1383, 6), (1384, 11), (1385, 12), (1386, 8), (1387, 6), (1388, 6),
  (1398, 7), (1399, 8), (1410, 11), (1411, 7), (1412, 10), (1413, 1), (1414, 1), (1415, 1), (1425, 7), (1426, 5), (1427, 6), (1437, 11),
  (1438, 8), (1439, 1), (1440, 12), (1441, 3), (1442, 7), (1452, 5), (1453, 9), (1454, 11), (1548, 8), (1549, 3), (1550, 10), (1551, 10),
  (1552, 9), (1554, 11), (1555, 5), (1556, 1), (1575, 1), (1576, 3), (1577, 12), (1578, 9), (1579, 12), (1581, 8), (1582, 12), (1583, 11),
  (1602, 10), (1603, 5), (1604, 9), (1605, 12), (1606, 2), (1607, 4), (1608, 4), (1609, 10), (1610, 9), (1638, 2), (1639, 8), (1640, 12),
  (1641, 5), (1642, 10), (1644, 6), (1645, 2), (1665, 7), (1666, 1), (1667, 9), (1668, 6), (1669, 5), (1670, 6), (1671, 7), (1672, 7),
  (1673, 4), (1692, 9), (1693, 4), (1694, 5), (1695, 10), (1696, 6), (1697, 1), (1699, 5), (1700, 8), (1707, 1), (1708, 12), (1709, 6),
  (1718, 8), (1725, 1), (1726, 3), (1727, 12), (1734, 6), (1735, 11), (1736, 2), (1743, 2), (1745, 2), (1752, 6), (1753, 5), (1754, 12),
  (1761, 5), (1763, 1), (1770, 8), (1771, 10), (1772, 7), (1779, 7), (1780, 6), (1781, 8), (1788, 8), (1789, 2), (1790, 10), (1791, 11),
  (1792, 6), (1793, 9), (1803, 11), (1804, 5), (1805, 5), (1815, 1), (1817, 2), (1818, 12), (1819, 8), (1820, 3), (1830, 6), (1831, 3),
  (1832, 12), (1842, 1), (1843, 2), (1844, 8), (1845, 9), (1846, 12), (1847, 8), (1857, 2), (1858, 11), (1869, 4), (1871, 11), (1875, 10),
  (1876, 11), (1877, 5), (1881, 7), (1882, 6), (1883, 6), (1896, 11), (1898, 1), (1902, 10), (1903, 3), (1904, 11), (1908, 7), (1909, 1),
  (1910, 9), (1923, 2), (1924, 8), (1925, 11), (1929, 9), (1930, 3), (1931, 7), (1935, 11), (1936, 6), (1937, 2), (1947, 6), (1948, 9),
  (1949, 4), (1956, 12), (1957, 6), (1958, 9), (1965, 2), (1966, 6), (1967, 1), (1975, 2), (1976, 12), (1983, 11), (1984, 8), (1985, 6),
  (1992, 4), (1993, 7), (1994, 4), (2001, 9), (2002, 10), (2003, 6), (2010, 3), (2011, 4), (2012, 12), (2020, 6), (2028, 5), (2029, 5),
  (2030, 6), (2034, 9), (2035, 1), (2036, 5), (2049, 1), (2050, 8), (2051, 2), (2055, 12), (2056, 4), (2057, 7), (2061, 1), (2062, 6),
  (2063, 3), (2076, 5), (2077, 7), (2078, 1), (2082, 11), (2083, 2), (2088, 10), (2089, 7), (2103, 3), (2104, 12), (2109, 10), (2110, 7),
  (2111, 9), (2121, 8), (2122, 7), (2123, 1), (2124, 10), (2125, 3), (2136, 8), (2137, 2), (2138, 1), (2148, 10), (2149, 7), (2150, 2),
  (2151, 6), (2152, 9), (2223, 12), (2224, 10), (2225, 8), (2226, 2), (2227, 11), (2228, 6), (2229, 6), (2230, 2), (2231, 8), (2259, 5),
  (2262, 4), (2265, 7), (2304, 6), (2340, 2)
]

private lemma valid_cert2 : validCert cert2 = true := by decide +kernel
private lemma valid_cert3 : validCert cert3 = true := by decide +kernel
private lemma valid_cert13 : validCert cert13 = true := by decide +kernel

private lemma check_cert2 : Tree.checkOneAt 2 11 (canonKey M3.one) (buildTree 2 cert2) = true := by
  decide +kernel
private lemma check_cert3 : Tree.checkOneAt 3 11 (canonKey M3.one) (buildTree 3 cert3) = true := by
  decide +kernel
private lemma check_cert13 : Tree.checkOneAt 13 11 (canonKey M3.one) (buildTree 13 cert13) = true := by
  decide +kernel

private lemma main_proof :
    ∃ x y z g h : S,
      x ≠ 1 ∧ z = x * y * x⁻¹ * y⁻¹ ∧ y = g * x * g⁻¹ ∧ z = h * x * h⁻¹ ∧
      ∀ p : Nat, p.Prime → p ∣ Nat.card S →
        ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
            (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single g (1 : ZMod p) -
            MonoidAlgebra.single h (1 : ZMod p)) * rA +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
          (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1 := by
  refine ⟨sX, sY, sZ, sG, sH, sX_ne_one, sZ_eq_comm, sY_eq_conj, sZ_eq_conj, ?_⟩
  intro p hp hd
  rcases prime_dvd_card_SL3 p hp hd with rfl | rfl | rfl
  · exact verify_cert 2 (by omega) cert2 valid_cert2 check_cert2
  · exact verify_cert 3 (by omega) cert3 valid_cert3 check_cert3
  · exact verify_cert 13 (by omega) cert13 valid_cert13 check_cert13

end Mo514726R3H3

theorem OMA.solution : OMA.R_mo_514726_R3.H3 :=
  Mo514726R3H3.main_proof
