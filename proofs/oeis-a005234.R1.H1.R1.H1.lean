import OMAReductions.R_oeis_a005234_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OeisA005234R1H1R1H1

private def subMod (N u v : ℕ) : ℕ :=
  (u % N + N - v % N) % N

private def ecDbl (N a : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let X := P.1
  let Y := P.2.1
  let Z := P.2.2
  let W := (3 * X * X + a * Z * Z) % N
  let S := (Y * Z) % N
  let B := (X * Y * S) % N
  let H := subMod N (W * W) (8 * B)
  let X2 := (2 * H * S) % N
  let Y2 := subMod N (W * subMod N (4 * B) H) (8 * Y * Y * S * S)
  let Z2 := (8 * S * S * S) % N
  (X2, Y2, Z2)

private def ecAdd (N : ℕ) (P Q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let X1 := P.1
  let Y1 := P.2.1
  let Z1 := P.2.2
  let X2 := Q.1
  let Y2 := Q.2.1
  let Z2 := Q.2.2
  let U1 := (Y2 * Z1) % N
  let U2 := (Y1 * Z2) % N
  let V1 := (X2 * Z1) % N
  let V2 := (X1 * Z2) % N
  let U := subMod N U1 U2
  let V := subMod N V1 V2
  let W := (Z1 * Z2) % N
  let V2sq := (V * V) % N
  let V3 := (V2sq * V) % N
  let A := subMod N (subMod N (U * U * W) V3) (2 * V2sq * V2)
  let X3 := (V * A) % N
  let Y3 := subMod N (U * subMod N (V2sq * V2) A) (V3 * U2)
  let Z3 := (V3 * W) % N
  (X3, Y3, Z3)

private def ecMulFuel (N a : ℕ) (P : ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => P
  | fuel + 1, n =>
    if n ≤ 1 then P
    else
      let half := ecMulFuel N a P fuel (n / 2)
      let dbl := ecDbl N a half
      if n % 2 = 0 then dbl else ecAdd N dbl P

private def powModFuel (base mod : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % mod
  | fuel + 1, e =>
    if e = 0 then 1 % mod
    else
      let half := powModFuel base mod fuel (e / 2)
      let sq := (half * half) % mod
      if e % 2 = 0 then sq else (sq * base) % mod

private def ecVerifyStep (N a b xQ yQ q fuel : ℕ) : Bool :=
  let disc := (4 * ((a * a % N) * a % N) + 27 * (b * b % N)) % N
  let R := ecMulFuel N a (xQ, yQ, 1) fuel (q - 1)
  decide (1 < N) &&
  decide (2 ≤ q) &&
  decide (q - 1 < 2 ^ (fuel + 1)) &&
  decide (4 * N < (q - 1) ^ 2) &&
  decide (Nat.gcd 6 N = 1) &&
  decide (Nat.gcd disc N = 1) &&
  decide ((yQ * yQ) % N = (((xQ * xQ % N) * xQ % N) + a * xQ + b) % N) &&
  decide (Nat.gcd R.2.2 N = 1) &&
  decide (R.1 % N = (xQ * R.2.2) % N) &&
  decide ((R.2.1 + yQ * R.2.2) % N = 0)

private lemma cast_mod_zmod {N r : ℕ} (hrN : r ∣ N) (u : ℕ) :
    ((u % N : ℕ) : ZMod r) = (u : ZMod r) := by
  have h1 : N * (u / N) + u % N = u := Nat.div_add_mod u N
  have h2 := congrArg (Nat.cast (R := ZMod r)) h1
  push_cast at h2
  have hN0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff N r).mpr hrN
  rw [hN0, zero_mul, zero_add] at h2
  exact h2

private lemma cast_subMod_zmod {N r : ℕ} (hN : 0 < N) (hrN : r ∣ N) (u v : ℕ) :
    ((subMod N u v : ℕ) : ZMod r) = (u : ZMod r) - (v : ZMod r) := by
  unfold subMod
  rw [cast_mod_zmod hrN]
  have hv : v % N ≤ u % N + N := le_trans (Nat.mod_lt v hN).le (Nat.le_add_left N (u % N))
  rw [Nat.cast_sub hv, Nat.cast_add, cast_mod_zmod hrN, cast_mod_zmod hrN]
  have hN0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff N r).mpr hrN
  rw [hN0, add_zero]

private lemma zmod_ne_zero_of_gcd_eq_one {N r u : ℕ} (hr : r.Prime) (hrN : r ∣ N)
    (hg : Nat.gcd u N = 1) : (u : ZMod r) ≠ 0 := by
  intro h0
  have hru : r ∣ u := (ZMod.natCast_eq_zero_iff u r).mp h0
  have h1 : r ∣ Nat.gcd u N := Nat.dvd_gcd hru hrN
  rw [hg] at h1
  exact hr.not_dvd_one h1

private lemma shortW_nonsingular {r : ℕ} [Fact r.Prime] {a b x y : ZMod r}
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h2 : (2 : ZMod r) ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x + b) :
    WeierstrassCurve.Affine.Nonsingular (W := ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve.Affine (ZMod r))) x y := by
  let W : WeierstrassCurve.Affine (ZMod r) := ⟨0, 0, 0, a, b⟩
  change W.Nonsingular x y
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [W]; linear_combination heq
  · by_cases hy : y = 0
    · left
      dsimp only [W]
      intro h3
      apply hdisc
      have h3' : 3 * x ^ 2 + a = 0 := by linear_combination -h3
      have hcub : x ^ 3 + a * x + b = 0 := by rw [hy] at heq; linear_combination -heq
      linear_combination (3 * x ^ 2 + 4 * a) * (3 * x ^ 2 + a) * h3' +
        27 * (b - x ^ 3 - a * x) * hcub
    · right
      dsimp only [W]
      have : 2 * y ≠ 0 := mul_ne_zero h2 hy
      simpa using this

private lemma shortW_card_le {r : ℕ} [Fact r.Prime] (a b : ZMod r) :
    let W : WeierstrassCurve.Affine (ZMod r) := ⟨0, 0, 0, a, b⟩
    Nat.card W.Point ≤ 2 * r + 1 := by
  intro W
  let S : Finset (Option (ZMod r × ZMod r)) :=
    insert none ((Finset.univ : Finset (ZMod r)).biUnion fun x =>
      ((Finset.univ : Finset (ZMod r)).filter fun y => y ^ 2 = x ^ 3 + a * x + b).image
        fun y => some (x, y))
  let f : W.Point → S := fun P =>
    match P with
    | .zero => ⟨none, Finset.mem_insert_self _ _⟩
    | .some x y h =>
      ⟨some (x, y), by
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨x, Finset.mem_univ x, ?_⟩
        rw [Finset.mem_image]
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, rfl⟩
        have heq := (W.equation_iff x y).mp h.1
        dsimp only [W] at heq
        linear_combination heq⟩
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  have hcard_le : Nat.card W.Point ≤ Nat.card S := Nat.card_le_card_of_injective f hf_inj
  have hS_card : S.card ≤ 2 * r + 1 := by
    calc S.card
        ≤ 1 + ((Finset.univ : Finset (ZMod r)).biUnion fun x =>
            ((Finset.univ : Finset (ZMod r)).filter fun y => y ^ 2 = x ^ 3 + a * x + b).image
              fun y => some (x, y)).card := by
          dsimp only [S]
          have := Finset.card_insert_le none ((Finset.univ : Finset (ZMod r)).biUnion fun x =>
            ((Finset.univ : Finset (ZMod r)).filter fun y => y ^ 2 = x ^ 3 + a * x + b).image
              fun y => some (x, y))
          omega
      _ ≤ 1 + ∑ x : ZMod r,
            (((Finset.univ : Finset (ZMod r)).filter fun y => y ^ 2 = x ^ 3 + a * x + b).image
              fun y => some (x, y)).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ 1 + ∑ _x : ZMod r, 2 := by
          gcongr with x _
          refine le_trans Finset.card_image_le ?_
          set T := (Finset.univ : Finset (ZMod r)).filter fun y => y ^ 2 = x ^ 3 + a * x + b
          by_cases hT : T.Nonempty
          · obtain ⟨y0, hy0⟩ := hT
            have hy0_eq : y0 ^ 2 = x ^ 3 + a * x + b := (Finset.mem_filter.mp hy0).2
            have hsub : T ⊆ {y0, -y0} := by
              intro y hy
              have hy_eq : y ^ 2 = x ^ 3 + a * x + b := (Finset.mem_filter.mp hy).2
              have hfac : (y - y0) * (y + y0) = 0 := by linear_combination hy_eq - hy0_eq
              rcases mul_eq_zero.mp hfac with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
            exact le_trans (Finset.card_le_card hsub) (by
              have := Finset.card_insert_le y0 ({-y0} : Finset (ZMod r))
              simp at this; omega)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp
      _ = 2 * r + 1 := by
          simp [ZMod.card]; ring
  have hS_nat : Nat.card S = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hS_nat] at hcard_le
  exact le_trans hcard_le hS_card

private lemma ecDbl_sound {N r a b : ℕ} [Fact r.Prime] (hN : 0 < N) (hrN : r ∣ N)
    (h2 : (2 : ZMod r) ≠ 0) (hdisc : 4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2 ≠ 0)
    (P : ℕ × ℕ × ℕ) (hZ2 : ((ecDbl N a P).2.2 : ZMod r) ≠ 0)
    (hP_eq : ((P.2.1 : ZMod r) / (P.2.2 : ZMod r)) ^ 2 =
      ((P.1 : ZMod r) / (P.2.2 : ZMod r)) ^ 3 + (a : ZMod r) * ((P.1 : ZMod r) / (P.2.2 : ZMod r)) + (b : ZMod r)) :
    let W : WeierstrassCurve.Affine (ZMod r) := ⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩
    let Q := ecDbl N a P
    (P.2.2 : ZMod r) ≠ 0 ∧
    ∃ (hP : W.Nonsingular ((P.1 : ZMod r) / (P.2.2 : ZMod r)) ((P.2.1 : ZMod r) / (P.2.2 : ZMod r)))
      (hQ : W.Nonsingular ((Q.1 : ZMod r) / (Q.2.2 : ZMod r)) ((Q.2.1 : ZMod r) / (Q.2.2 : ZMod r))),
      WeierstrassCurve.Affine.Point.some _ _ hQ =
        WeierstrassCurve.Affine.Point.some _ _ hP + WeierstrassCurve.Affine.Point.some _ _ hP := by
  intro W Q
  set X : ZMod r := (P.1 : ZMod r)
  set Y : ZMod r := (P.2.1 : ZMod r)
  set Z : ZMod r := (P.2.2 : ZMod r)
  set a' : ZMod r := (a : ZMod r)
  set b' : ZMod r := (b : ZMod r)
  have hS_cast : (((P.2.1 * P.2.2) % N : ℕ) : ZMod r) = Y * Z := by
    rw [cast_mod_zmod hrN]; push_cast; rfl
  have hQ_Z : (Q.2.2 : ZMod r) = 8 * (Y * Z) ^ 3 := by
    change (((8 * ((P.2.1 * P.2.2) % N) * ((P.2.1 * P.2.2) % N) * ((P.2.1 * P.2.2) % N)) % N : ℕ) : ZMod r) = _
    rw [cast_mod_zmod hrN]; push_cast; rw [hS_cast]; ring
  have hYZ_ne : Y * Z ≠ 0 := by
    intro h0; apply hZ2; rw [hQ_Z, h0]; ring
  have hY_ne : Y ≠ 0 := left_ne_zero_of_mul hYZ_ne
  have hZ_ne : Z ≠ 0 := right_ne_zero_of_mul hYZ_ne
  have hW_cast : (((3 * P.1 * P.1 + a * P.2.2 * P.2.2) % N : ℕ) : ZMod r) = 3 * X ^ 2 + a' * Z ^ 2 := by
    rw [cast_mod_zmod hrN]; push_cast; ring
  have hB_cast : (((P.1 * P.2.1 * ((P.2.1 * P.2.2) % N)) % N : ℕ) : ZMod r) = X * Y * (Y * Z) := by
    rw [cast_mod_zmod hrN]; push_cast; rw [hS_cast]
  have hH_cast : ((subMod N (((3 * P.1 * P.1 + a * P.2.2 * P.2.2) % N) *
      ((3 * P.1 * P.1 + a * P.2.2 * P.2.2) % N))
      (8 * ((P.1 * P.2.1 * ((P.2.1 * P.2.2) % N)) % N)) : ℕ) : ZMod r) =
      (3 * X ^ 2 + a' * Z ^ 2) ^ 2 - 8 * (X * Y * (Y * Z)) := by
    rw [cast_subMod_zmod hN hrN]; push_cast; rw [hW_cast, hB_cast]; ring
  have hQ_X : (Q.1 : ZMod r) = 2 * ((3 * X ^ 2 + a' * Z ^ 2) ^ 2 - 8 * (X * Y * (Y * Z))) * (Y * Z) := by
    change (((2 * _ * _) % N : ℕ) : ZMod r) = _
    rw [cast_mod_zmod hrN]; push_cast; rw [hH_cast, hS_cast]
  have hQ_Y : (Q.2.1 : ZMod r) =
      (3 * X ^ 2 + a' * Z ^ 2) *
        (4 * (X * Y * (Y * Z)) - ((3 * X ^ 2 + a' * Z ^ 2) ^ 2 - 8 * (X * Y * (Y * Z)))) -
      8 * Y ^ 2 * (Y * Z) ^ 2 := by
    change ((subMod N _ _ : ℕ) : ZMod r) = _
    rw [cast_subMod_zmod hN hrN]; push_cast
    rw [hW_cast, cast_subMod_zmod hN hrN]; push_cast; rw [hB_cast, hH_cast, hS_cast]; ring
  have hP : W.Nonsingular (X / Z) (Y / Z) := shortW_nonsingular hdisc h2 hP_eq
  have hy_ne_neg : Y / Z ≠ W.negY (X / Z) (Y / Z) := by
    dsimp only [W, WeierstrassCurve.Affine.negY]
    intro hneg
    have h2y : 2 * (Y / Z) = 0 := by linear_combination hneg
    have hy0 : Y / Z = 0 := (mul_eq_zero.mp h2y).resolve_left h2
    exact hY_ne (div_eq_zero_iff.mp hy0 |>.resolve_right hZ_ne)
  have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hP) hy_ne_neg
  have h8 : (8 : ZMod r) ≠ 0 := by
    have : (8 : ZMod r) = (2 : ZMod r) ^ 3 := by ring
    rw [this]; exact pow_ne_zero 3 h2
  have hslope : W.slope (X / Z) (X / Z) (Y / Z) (Y / Z) = (3 * X ^ 2 + a' * Z ^ 2) / (2 * Y * Z) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
    dsimp only [W, WeierstrassCurve.Affine.negY]
    simp only [zero_mul, mul_zero, add_zero, sub_zero]
    have hd1 : Y / Z - -(Y / Z) ≠ 0 := by
      have : Y / Z - -(Y / Z) = 2 * (Y / Z) := by ring
      rw [this]; exact mul_ne_zero h2 (div_ne_zero hY_ne hZ_ne)
    have hd2 : 2 * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY_ne) hZ_ne
    rw [div_eq_div_iff hd1 hd2]
    field_simp [h2, hY_ne, hZ_ne]
    ring
  have hX_eq : (Q.1 : ZMod r) / (Q.2.2 : ZMod r) =
      W.addX (X / Z) (X / Z) (W.slope (X / Z) (X / Z) (Y / Z) (Y / Z)) := by
    rw [hQ_X, hQ_Z, hslope]
    dsimp only [W, WeierstrassCurve.Affine.addX]
    field_simp [h2, h8, hY_ne, hZ_ne]
    ring
  have hY_eq : (Q.2.1 : ZMod r) / (Q.2.2 : ZMod r) =
      W.addY (X / Z) (X / Z) (Y / Z) (W.slope (X / Z) (X / Z) (Y / Z) (Y / Z)) := by
    rw [hQ_Y, hQ_Z, hslope]
    dsimp only [W, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]
    field_simp [h2, h8, hY_ne, hZ_ne]
    ring
  have hQ_ns : W.Nonsingular ((Q.1 : ZMod r) / (Q.2.2 : ZMod r)) ((Q.2.1 : ZMod r) / (Q.2.2 : ZMod r)) := by
    rw [hX_eq, hY_eq]
    exact WeierstrassCurve.Affine.nonsingular_add hP hP (fun h => hy_ne_neg h.2)
  refine ⟨hZ_ne, hP, hQ_ns, ?_⟩
  rw [hadd]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hX_eq, hY_eq⟩

private lemma ecAdd_sound {N r a b : ℕ} [Fact r.Prime] (hN : 0 < N) (hrN : r ∣ N)
    (h2 : (2 : ZMod r) ≠ 0) (hdisc : 4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2 ≠ 0)
    (P₁ P₂ : ℕ × ℕ × ℕ) (hZ3 : ((ecAdd N P₁ P₂).2.2 : ZMod r) ≠ 0)
    (hP₁_eq : ((P₁.2.1 : ZMod r) / (P₁.2.2 : ZMod r)) ^ 2 =
      ((P₁.1 : ZMod r) / (P₁.2.2 : ZMod r)) ^ 3 + (a : ZMod r) * ((P₁.1 : ZMod r) / (P₁.2.2 : ZMod r)) + (b : ZMod r))
    (hP₂_eq : ((P₂.2.1 : ZMod r) / (P₂.2.2 : ZMod r)) ^ 2 =
      ((P₂.1 : ZMod r) / (P₂.2.2 : ZMod r)) ^ 3 + (a : ZMod r) * ((P₂.1 : ZMod r) / (P₂.2.2 : ZMod r)) + (b : ZMod r)) :
    let W : WeierstrassCurve.Affine (ZMod r) := ⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩
    let Q := ecAdd N P₁ P₂
    (P₁.2.2 : ZMod r) ≠ 0 ∧ (P₂.2.2 : ZMod r) ≠ 0 ∧
    ∃ (h₁ : W.Nonsingular ((P₁.1 : ZMod r) / (P₁.2.2 : ZMod r)) ((P₁.2.1 : ZMod r) / (P₁.2.2 : ZMod r)))
      (h₂ : W.Nonsingular ((P₂.1 : ZMod r) / (P₂.2.2 : ZMod r)) ((P₂.2.1 : ZMod r) / (P₂.2.2 : ZMod r)))
      (hQ : W.Nonsingular ((Q.1 : ZMod r) / (Q.2.2 : ZMod r)) ((Q.2.1 : ZMod r) / (Q.2.2 : ZMod r))),
      WeierstrassCurve.Affine.Point.some _ _ hQ =
        WeierstrassCurve.Affine.Point.some _ _ h₁ + WeierstrassCurve.Affine.Point.some _ _ h₂ := by
  intro W Q
  set X1 : ZMod r := (P₁.1 : ZMod r)
  set Y1 : ZMod r := (P₁.2.1 : ZMod r)
  set Z1 : ZMod r := (P₁.2.2 : ZMod r)
  set X2 : ZMod r := (P₂.1 : ZMod r)
  set Y2 : ZMod r := (P₂.2.1 : ZMod r)
  set Z2 : ZMod r := (P₂.2.2 : ZMod r)
  have hU1 : (((P₂.2.1 * P₁.2.2) % N : ℕ) : ZMod r) = Y2 * Z1 := by rw [cast_mod_zmod hrN]; push_cast; rfl
  have hU2 : (((P₁.2.1 * P₂.2.2) % N : ℕ) : ZMod r) = Y1 * Z2 := by rw [cast_mod_zmod hrN]; push_cast; rfl
  have hV1 : (((P₂.1 * P₁.2.2) % N : ℕ) : ZMod r) = X2 * Z1 := by rw [cast_mod_zmod hrN]; push_cast; rfl
  have hV2 : (((P₁.1 * P₂.2.2) % N : ℕ) : ZMod r) = X1 * Z2 := by rw [cast_mod_zmod hrN]; push_cast; rfl
  have hU : ((subMod N ((P₂.2.1 * P₁.2.2) % N) ((P₁.2.1 * P₂.2.2) % N) : ℕ) : ZMod r) = Y2 * Z1 - Y1 * Z2 := by
    rw [cast_subMod_zmod hN hrN, hU1, hU2]
  have hV : ((subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N) : ℕ) : ZMod r) = X2 * Z1 - X1 * Z2 := by
    rw [cast_subMod_zmod hN hrN, hV1, hV2]
  have hW_c : (((P₁.2.2 * P₂.2.2) % N : ℕ) : ZMod r) = Z1 * Z2 := by rw [cast_mod_zmod hrN]; push_cast; rfl
  set u := Y2 * Z1 - Y1 * Z2
  set v := X2 * Z1 - X1 * Z2
  have hV2sq : (((subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N) *
      subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N)) % N : ℕ) : ZMod r) = v ^ 2 := by
    rw [cast_mod_zmod hrN]; push_cast; rw [hV]; ring
  have hV3 : (((((subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N) *
      subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N)) % N) *
      subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N)) % N : ℕ) : ZMod r) = v ^ 3 := by
    rw [cast_mod_zmod hrN]; push_cast; rw [hV2sq, hV]; ring
  have hQ_Z : (Q.2.2 : ZMod r) = v ^ 3 * (Z1 * Z2) := by
    change (((_ * _) % N : ℕ) : ZMod r) = _
    rw [cast_mod_zmod hrN]; push_cast; rw [hV3, hW_c]
  have hv_ne : v ≠ 0 := by intro h0; apply hZ3; rw [hQ_Z, h0]; ring
  have hZ12_ne : Z1 * Z2 ≠ 0 := by intro h0; apply hZ3; rw [hQ_Z, h0]; ring
  have hZ1_ne : Z1 ≠ 0 := left_ne_zero_of_mul hZ12_ne
  have hZ2_ne : Z2 ≠ 0 := right_ne_zero_of_mul hZ12_ne
  have hA : ((subMod N (subMod N (subMod N ((P₂.2.1 * P₁.2.2) % N) ((P₁.2.1 * P₂.2.2) % N) *
      subMod N ((P₂.2.1 * P₁.2.2) % N) ((P₁.2.1 * P₂.2.2) % N) * ((P₁.2.2 * P₂.2.2) % N))
      ((((subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N) *
        subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N)) % N) *
        subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N)) % N))
      (2 * ((subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N) *
        subMod N ((P₂.1 * P₁.2.2) % N) ((P₁.1 * P₂.2.2) % N)) % N) * ((P₁.1 * P₂.2.2) % N)) : ℕ) : ZMod r) =
      u ^ 2 * (Z1 * Z2) - v ^ 3 - 2 * v ^ 2 * (X1 * Z2) := by
    rw [cast_subMod_zmod hN hrN, cast_subMod_zmod hN hrN]; push_cast
    rw [hU, hW_c, hV3, hV2sq, hV2]; ring
  have hQ_X : (Q.1 : ZMod r) = v * (u ^ 2 * (Z1 * Z2) - v ^ 3 - 2 * v ^ 2 * (X1 * Z2)) := by
    change (((_ * _) % N : ℕ) : ZMod r) = _
    rw [cast_mod_zmod hrN]; push_cast; rw [hV, hA]
  have hQ_Y : (Q.2.1 : ZMod r) =
      u * (v ^ 2 * (X1 * Z2) - (u ^ 2 * (Z1 * Z2) - v ^ 3 - 2 * v ^ 2 * (X1 * Z2))) -
      v ^ 3 * (Y1 * Z2) := by
    change ((subMod N _ _ : ℕ) : ZMod r) = _
    rw [cast_subMod_zmod hN hrN]; push_cast
    rw [hU, cast_subMod_zmod hN hrN]; push_cast; rw [hV2sq, hV2, hA, hV3, hU2]
  have h1 : W.Nonsingular (X1 / Z1) (Y1 / Z1) := shortW_nonsingular hdisc h2 hP₁_eq
  have h2_ns : W.Nonsingular (X2 / Z2) (Y2 / Z2) := shortW_nonsingular hdisc h2 hP₂_eq
  have hx_ne : X1 / Z1 ≠ X2 / Z2 := by
    intro hxeq
    apply hv_ne
    have hcross : X1 * Z2 = X2 * Z1 := by
      have := congrArg (fun t => t * (Z1 * Z2)) hxeq
      field_simp [hZ1_ne, hZ2_ne] at this
      linear_combination this
    dsimp only [v]; linear_combination -hcross
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h1) (h₂ := h2_ns) hx_ne
  have hslope : W.slope (X1 / Z1) (X2 / Z2) (Y1 / Z1) (Y2 / Z2) = u / v := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    rw [div_eq_div_iff (sub_ne_zero.mpr hx_ne) hv_ne]
    dsimp only [u, v]
    field_simp [hZ1_ne, hZ2_ne]
    ring
  have hX_eq : (Q.1 : ZMod r) / (Q.2.2 : ZMod r) =
      W.addX (X1 / Z1) (X2 / Z2) (W.slope (X1 / Z1) (X2 / Z2) (Y1 / Z1) (Y2 / Z2)) := by
    rw [hQ_X, hQ_Z, hslope]
    dsimp only [W, WeierstrassCurve.Affine.addX]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hv_ne) (mul_ne_zero hZ1_ne hZ2_ne))]
    field_simp [hZ1_ne, hZ2_ne, hv_ne]
    dsimp only [u, v]; ring
  have hY_eq : (Q.2.1 : ZMod r) / (Q.2.2 : ZMod r) =
      W.addY (X1 / Z1) (X2 / Z2) (Y1 / Z1) (W.slope (X1 / Z1) (X2 / Z2) (Y1 / Z1) (Y2 / Z2)) := by
    rw [hQ_Y, hQ_Z, hslope]
    dsimp only [W, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hv_ne) (mul_ne_zero hZ1_ne hZ2_ne))]
    field_simp [hZ1_ne, hZ2_ne, hv_ne]
    dsimp only [u, v]; ring
  have hQ_ns : W.Nonsingular ((Q.1 : ZMod r) / (Q.2.2 : ZMod r)) ((Q.2.1 : ZMod r) / (Q.2.2 : ZMod r)) := by
    rw [hX_eq, hY_eq]
    exact WeierstrassCurve.Affine.nonsingular_add h1 h2_ns (fun h => hx_ne h.1)
  refine ⟨hZ1_ne, hZ2_ne, h1, h2_ns, hQ_ns, ?_⟩
  rw [hadd]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hX_eq, hY_eq⟩

private lemma ecMulFuel_sound {N r a b xQ yQ : ℕ} [Fact r.Prime] (hN : 0 < N) (hrN : r ∣ N)
    (h2 : (2 : ZMod r) ≠ 0) (hdisc : 4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2 ≠ 0)
    (hQ_eq : (yQ : ZMod r) ^ 2 = (xQ : ZMod r) ^ 3 + (a : ZMod r) * (xQ : ZMod r) + (b : ZMod r)) :
    let W : WeierstrassCurve.Affine (ZMod r) := ⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩
    let hQ : W.Nonsingular (xQ : ZMod r) (yQ : ZMod r) := shortW_nonsingular hdisc h2 hQ_eq
    ∀ fuel n : ℕ, 1 ≤ n → n < 2 ^ (fuel + 1) →
      ((ecMulFuel N a (xQ, yQ, 1) fuel n).2.2 : ZMod r) ≠ 0 →
      ∃ hR : W.Nonsingular
          (((ecMulFuel N a (xQ, yQ, 1) fuel n).1 : ZMod r) / ((ecMulFuel N a (xQ, yQ, 1) fuel n).2.2 : ZMod r))
          (((ecMulFuel N a (xQ, yQ, 1) fuel n).2.1 : ZMod r) / ((ecMulFuel N a (xQ, yQ, 1) fuel n).2.2 : ZMod r)),
        WeierstrassCurve.Affine.Point.some _ _ hR =
          n • WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ := by
  intro W hQ fuel
  induction fuel with
  | zero =>
    intro n hn1 hn2 _
    have hn : n = 1 := by omega
    subst hn
    refine ⟨by simpa [ecMulFuel] using hQ, ?_⟩
    simp [ecMulFuel]
  | succ fuel ih =>
    intro n hn1 hn2 hZ
    unfold ecMulFuel at hZ ⊢
    by_cases hle : n ≤ 1
    · have hn : n = 1 := by omega
      subst hn
      refine ⟨by simpa using hQ, ?_⟩
      simp
    · simp only [hle, ↓reduceIte] at hZ ⊢
      have hn2_ge : 2 ≤ n := by omega
      have hhalf1 : 1 ≤ n / 2 := by omega
      have hhalf2 : n / 2 < 2 ^ (fuel + 1) := by
        have : 2 ^ (fuel + 1 + 1) = 2 * 2 ^ (fuel + 1) := by ring
        omega
      set half := ecMulFuel N a (xQ, yQ, 1) fuel (n / 2)
      set dbl := ecDbl N a half
      have hZ_half_from_dbl : (dbl.2.2 : ZMod r) ≠ 0 → (half.2.2 : ZMod r) ≠ 0 := by
        intro hZd hZh
        apply hZd
        change (((8 * ((half.2.1 * half.2.2) % N) * ((half.2.1 * half.2.2) % N) *
          ((half.2.1 * half.2.2) % N)) % N : ℕ) : ZMod r) = 0
        rw [cast_mod_zmod hrN]; push_cast; rw [cast_mod_zmod hrN]; push_cast; rw [hZh]; ring
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte] at hZ ⊢
        have hZh : (half.2.2 : ZMod r) ≠ 0 := hZ_half_from_dbl hZ
        obtain ⟨hHalf_ns, hHalf_smul⟩ := ih (n / 2) hhalf1 hhalf2 hZh
        have hHalf_eq : ((half.2.1 : ZMod r) / (half.2.2 : ZMod r)) ^ 2 =
            ((half.1 : ZMod r) / (half.2.2 : ZMod r)) ^ 3 +
            (a : ZMod r) * ((half.1 : ZMod r) / (half.2.2 : ZMod r)) + (b : ZMod r) := by
          have := (W.equation_iff _ _).mp hHalf_ns.1
          dsimp only [W] at this; linear_combination this
        obtain ⟨_, hP', hDbl_ns, hDbl_eq⟩ := ecDbl_sound hN hrN h2 hdisc half hZ hHalf_eq
        refine ⟨hDbl_ns, ?_⟩
        rw [hDbl_eq]
        have hEqP : WeierstrassCurve.Affine.Point.some _ _ hP' =
            WeierstrassCurve.Affine.Point.some _ _ hHalf_ns := rfl
        rw [hEqP, hHalf_smul, ← add_nsmul]
        congr 1; omega
      · simp only [hev, ↓reduceIte] at hZ ⊢
        have hZ_dbl : (dbl.2.2 : ZMod r) ≠ 0 := by
          intro hZd
          apply hZ
          change (((_ * ((dbl.2.2 * 1) % N)) % N : ℕ) : ZMod r) = 0
          simp only [cast_mod_zmod hrN, Nat.cast_mul, Nat.cast_one, hZd, zero_mul, mul_zero]
        have hZh : (half.2.2 : ZMod r) ≠ 0 := hZ_half_from_dbl hZ_dbl
        obtain ⟨hHalf_ns, hHalf_smul⟩ := ih (n / 2) hhalf1 hhalf2 hZh
        have hHalf_eq : ((half.2.1 : ZMod r) / (half.2.2 : ZMod r)) ^ 2 =
            ((half.1 : ZMod r) / (half.2.2 : ZMod r)) ^ 3 +
            (a : ZMod r) * ((half.1 : ZMod r) / (half.2.2 : ZMod r)) + (b : ZMod r) := by
          have := (W.equation_iff _ _).mp hHalf_ns.1
          dsimp only [W] at this; linear_combination this
        obtain ⟨_, hP', hDbl_ns, hDbl_eq⟩ := ecDbl_sound hN hrN h2 hdisc half hZ_dbl hHalf_eq
        have hDbl_curve : ((dbl.2.1 : ZMod r) / (dbl.2.2 : ZMod r)) ^ 2 =
            ((dbl.1 : ZMod r) / (dbl.2.2 : ZMod r)) ^ 3 +
            (a : ZMod r) * ((dbl.1 : ZMod r) / (dbl.2.2 : ZMod r)) + (b : ZMod r) := by
          have := (W.equation_iff _ _).mp hDbl_ns.1
          dsimp only [W] at this; linear_combination this
        have hQ_eq1 : ((yQ : ZMod r) / ((1 : ℕ) : ZMod r)) ^ 2 =
            ((xQ : ZMod r) / ((1 : ℕ) : ZMod r)) ^ 3 +
            (a : ZMod r) * ((xQ : ZMod r) / ((1 : ℕ) : ZMod r)) + (b : ZMod r) := by
          simpa using hQ_eq
        obtain ⟨_, _, h1', h2', hAdd_ns, hAdd_eq⟩ :=
          ecAdd_sound hN hrN h2 hdisc dbl (xQ, yQ, 1) hZ hDbl_curve hQ_eq1
        refine ⟨hAdd_ns, ?_⟩
        rw [hAdd_eq]
        have h1_eq : WeierstrassCurve.Affine.Point.some _ _ h1' =
            WeierstrassCurve.Affine.Point.some _ _ hDbl_ns := rfl
        have h2_eq : WeierstrassCurve.Affine.Point.some _ _ h2' =
            WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ := by
          simp
        rw [h1_eq, h2_eq, hDbl_eq]
        have hEqP : WeierstrassCurve.Affine.Point.some _ _ hP' =
            WeierstrassCurve.Affine.Point.some _ _ hHalf_ns := rfl
        rw [hEqP, hHalf_smul, ← add_nsmul]
        have hn_eq : n = n / 2 + n / 2 + 1 := by omega
        calc (n / 2 + n / 2) • WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ +
              WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ
            = (n / 2 + n / 2 + 1) • WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ := by
                rw [succ_nsmul]
          _ = n • WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ := by
                rw [← hn_eq]

private lemma ecpp_step {N a b xQ yQ q fuel : ℕ} (hq : q.Prime)
    (hv : ecVerifyStep N a b xQ yQ q fuel = true) : N.Prime := by
  unfold ecVerifyStep at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hq2⟩, hfuel⟩, hbnd⟩, hg6⟩, hgdisc⟩, hon⟩, hgZR⟩, hXR⟩, hYR⟩ := hv
  have hN0 : 0 < N := by omega
  by_contra hnotp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hr_sq : r * r ≤ N := by simpa [sq] using Nat.minFac_sq_le_self hN0 hnotp
  have : Fact r.Prime := ⟨hr⟩
  have h2_ne : (2 : ZMod r) ≠ 0 := by
    have hg2 : Nat.gcd 2 N = 1 := by
      have h26 : 2 ∣ 6 := by decide
      have : Nat.gcd 2 N ∣ Nat.gcd 6 N :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left 2 N) h26) (Nat.gcd_dvd_right 2 N)
      rw [hg6] at this; exact Nat.dvd_one.mp this
    exact zmod_ne_zero_of_gcd_eq_one hr hrN hg2
  have hdisc_ne : 4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2 ≠ 0 := by
    have h0 := zmod_ne_zero_of_gcd_eq_one hr hrN hgdisc
    simp only [cast_mod_zmod hrN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h0
    convert h0 using 1; ring
  have hQ_eq : (yQ : ZMod r) ^ 2 = (xQ : ZMod r) ^ 3 + (a : ZMod r) * (xQ : ZMod r) + (b : ZMod r) := by
    have h1 := congrArg (Nat.cast (R := ZMod r)) hon
    simp only [cast_mod_zmod hrN, Nat.cast_add, Nat.cast_mul] at h1
    linear_combination h1
  set W : WeierstrassCurve.Affine (ZMod r) := ⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩
  set hQ : W.Nonsingular (xQ : ZMod r) (yQ : ZMod r) := shortW_nonsingular hdisc_ne h2_ne hQ_eq
  set R := ecMulFuel N a (xQ, yQ, 1) fuel (q - 1)
  have hZR_ne : (R.2.2 : ZMod r) ≠ 0 := zmod_ne_zero_of_gcd_eq_one hr hrN hgZR
  obtain ⟨hR_ns, hR_smul⟩ := ecMulFuel_sound hN0 hrN h2_ne hdisc_ne hQ_eq fuel (q - 1) (by omega) hfuel hZR_ne
  have hRX_eq : (R.1 : ZMod r) / (R.2.2 : ZMod r) = (xQ : ZMod r) := by
    have h1 := congrArg (Nat.cast (R := ZMod r)) hXR
    rw [cast_mod_zmod hrN, cast_mod_zmod hrN] at h1
    push_cast at h1
    rw [div_eq_iff hZR_ne]
    exact h1
  have hRY_eq : (R.2.1 : ZMod r) / (R.2.2 : ZMod r) = -(yQ : ZMod r) := by
    have h1 := congrArg (Nat.cast (R := ZMod r)) hYR
    rw [cast_mod_zmod hrN] at h1
    push_cast at h1
    rw [div_eq_iff hZR_ne]
    linear_combination h1
  have hR_negQ : WeierstrassCurve.Affine.Point.some _ _ hR_ns =
      -WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨hRX_eq, ?_⟩
    dsimp only [W, WeierstrassCurve.Affine.negY]
    linear_combination hRY_eq
  set Qpt : W.Point := WeierstrassCurve.Affine.Point.some (W' := W) (xQ : ZMod r) (yQ : ZMod r) hQ
  have hqQ : q • Qpt = 0 := by
    have hq1 : q = (q - 1) + 1 := by omega
    rw [hq1, add_nsmul, one_nsmul, ← hR_smul, hR_negQ, neg_add_cancel]
  have hQ_ne : Qpt ≠ 0 := by simp [Qpt]
  have hord : addOrderOf Qpt = q := by
    have hdvd : addOrderOf Qpt ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hqQ
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exfalso
      have h0 := addOrderOf_nsmul_eq_zero Qpt
      rw [h1, one_nsmul] at h0
      exact hQ_ne h0
    · exact hself
  have hfin : Finite W.Point := by
    let f : W.Point → Option (ZMod r × ZMod r) := fun P =>
      match P with | .zero => none | .some x y _ => some (x, y)
    have hf : Function.Injective f := by
      rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h <;> simp_all [f]
    exact Finite.of_injective f hf
  have hdvd_card : q ∣ Nat.card W.Point := by
    rw [← hord]
    exact addOrderOf_dvd_natCard Qpt
  have hcard_pos : 0 < Nat.card W.Point := Nat.card_pos
  have hq_le_card : q ≤ Nat.card W.Point := Nat.le_of_dvd hcard_pos hdvd_card
  have hcard_le : Nat.card W.Point ≤ 2 * r + 1 := shortW_card_le (a : ZMod r) (b : ZMod r)
  have hq_le : q ≤ 2 * r + 1 := le_trans hq_le_card hcard_le
  have hsq_le : (q - 1) ^ 2 ≤ 4 * N := by
    have h1 : q - 1 ≤ 2 * r := by omega
    calc (q - 1) ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * (r * r) := by ring
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 hr_sq
  omega

private lemma powModFuel_eq {base mod : ℕ} :
    ∀ fuel e : ℕ, e < 2 ^ fuel → powModFuel base mod fuel e = base ^ e % mod := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0; simp [powModFuel]
  | succ fuel ih =>
    intro e he
    unfold powModFuel
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hhalf]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_add]
        congr 2; omega
      · simp only [hev, ↓reduceIte]
        calc (base ^ (e / 2) % mod * (base ^ (e / 2) % mod)) % mod * base % mod
            = ((base ^ (e / 2) * base ^ (e / 2)) % mod) * base % mod := by rw [← Nat.mul_mod]
          _ = (base ^ (e / 2) * base ^ (e / 2) * base) % mod := by rw [Nat.mod_mul_mod]
          _ = base ^ e % mod := by
              rw [← pow_add, ← pow_succ]; congr 2; omega

private lemma lucas_check_q (d : ℕ)
    (hd : (136202552203 - 1) / d < 2 ^ 40)
    (hne : powModFuel 2 136202552203 40 ((136202552203 - 1) / d) ≠ 1)
    (hlt : powModFuel 2 136202552203 40 ((136202552203 - 1) / d) < 136202552203) :
    (2 : ZMod 136202552203) ^ ((136202552203 - 1) / d) ≠ 1 := by
  intro h1
  have hval : ((2 ^ ((136202552203 - 1) / d) % 136202552203 : ℕ) : ZMod 136202552203) = 1 := by
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
    exact h1
  rw [← powModFuel_eq 40 _ hd] at hval
  have heq1 : powModFuel 2 136202552203 40 ((136202552203 - 1) / d) = 1 := by
    have h2 := congrArg ZMod.val hval
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h2
    exact h2
  exact hne heq1

private lemma prime_q_last : Nat.Prime 136202552203 := by
  apply lucas_primality 136202552203 (2 : ZMod 136202552203)
  · have h : ((2 ^ (136202552203 - 1) % 136202552203 : ℕ) : ZMod 136202552203) = 1 := by
      rw [← powModFuel_eq 40 _ (by decide +kernel)]
      have hc : powModFuel 2 136202552203 40 (136202552203 - 1) = 1 := by decide +kernel
      rw [hc]; rfl
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  · intro p hp hdvd
    have hfac : 136202552203 - 1 = 2 * 3 * 43 * 2693 * 196033 := by decide
    rw [hfac] at hdvd
    have hp_mem : p = 2 ∨ p = 3 ∨ p = 43 ∨ p = 2693 ∨ p = 196033 := by
      have hp2 : Nat.Prime 2 := by norm_num
      have hp3 : Nat.Prime 3 := by norm_num
      have hp43 : Nat.Prime 43 := by norm_num
      have hp2693 : Nat.Prime 2693 := by norm_num
      have hp196033 : Nat.Prime 196033 := by norm_num
      rcases hp.dvd_mul.mp hdvd with h1 | h196033
      · rcases hp.dvd_mul.mp h1 with h2 | h2693
        · rcases hp.dvd_mul.mp h2 with h3 | h43
          · rcases hp.dvd_mul.mp h3 with h4 | h3'
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp h4)
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp3).mp h3'))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp43).mp h43)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2693).mp h2693))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp196033).mp h196033))))
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl
    · exact lucas_check_q 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact lucas_check_q 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact lucas_check_q 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact lucas_check_q 2693 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact lucas_check_q 196033 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_step_10 : Nat.Prime 329821393650688475269 :=
  ecpp_step (a := 123551368096209669124) (b := 192308043281035937839) (xQ := 72027836277826618543) (yQ := 211285262974718590049) (fuel := 38) prime_q_last (by decide +kernel)


private lemma prime_step_9 : Nat.Prime 66734098683809994752055199271 :=
  ecpp_step (a := 12097994498234560452126965803) (b := 34212608097157950525907440657) (xQ := 34247651459998873449144597569) (yQ := 44014414760208661385531578319) (fuel := 70) prime_step_10 (by decide +kernel)


private lemma prime_step_8 : Nat.Prime 7377065808810719767448946894382544656697603456561 :=
  ecpp_step (a := 7302033190725640340766667275672796665180186976048) (b := 7227000572640560914084387656963048673662770495535) (xQ := 1846373039879464156810138400086444525947012974829) (yQ := 919375601350637829896141015140339966852068025485) (fuel := 97) prime_step_9 (by decide +kernel)


private lemma prime_step_7 : Nat.Prime 275040048868387486048939066164546470354469432303913487036316377 :=
  ecpp_step (a := 1) (b := 0) (xQ := 91799202401643823661753847062974357888124946637998065610148890) (yQ := 163571457000486853809467050258476330561129974216466554489429837) (fuel := 164) prime_step_8 (by decide +kernel)


private lemma prime_step_6 : Nat.Prime 134486035339402069747035548393000690371138636290657474714923862414574675733183 :=
  ecpp_step (a := 50791734621085989054001769991000596149586206040080442609978411205740504770453) (b := 79648425177351917015315534374668193584528262606496492223312129076085232079388) (xQ := 32459594112554425630391762549697923152215072307332476236950331656239483897442) (yQ := 34203250438822067938399759303058194982485609832461261676232689892011927268150) (fuel := 209) prime_step_7 (by decide +kernel)


private lemma prime_step_5 : Nat.Prime 8169024863964939784934825181936165797085877185285250791703497163652222723922812825856438367897 :=
  ecpp_step (a := 7979820248221784825134814321779333057376842915874682178445587113803500544027594386586745908306) (b := 4815334523499443323956513920768001399027137225488271816942631276272407882964480419671984046628) (xQ := 3310629344504082385047433522941211686474979408505247866667089929606330597857874608328563426820) (yQ := 1398025019776893753355829943682433322876899189389669120411623580954492714356428141783725273977) (fuel := 258) prime_step_6 (by decide +kernel)


private lemma prime_step_4 : Nat.Prime 1371672338335873339509905882800853236055088420845948079140730743507438009469152212369753469244079151740023181627 :=
  ecpp_step (a := 892073352182139587946812952067235694991180276475234086887100929508530536846973965713332781289394283356147963481) (b := 1051939680900050838467843928978441542012482991265472084304977534174833027721033381265473010607622572817439702863) (xQ := 455022728697892291854335242064715072416033649366579645031895637265336820696694871925418429596738740916860427569) (yQ := 163041852849820730611272398346279773311055240421335292707527875813217401826528177725913796608130516196878779338) (fuel := 313) prime_step_5 (by decide +kernel)


private lemma prime_step_3 : Nat.Prime 1636475388905438582084189741111026841834836070240635673126581124093052537901381583718730246182229819079151780109983765227669934019 :=
  ecpp_step (a := 601154224495875397500314598775479248020960189067988614617927759870917258820915683815043763903676260069892490652647097430572628808) (b := 801538965994500530000419465033972330694613585423984819490570346494556345094554245086725018538235013426523320870196129907430171744) (xQ := 64349118530756228290442083313990957921478979933615077939565007006599697645795549212629776423139298363474771262823501260545024937) (yQ := 944173092946461354070911050987755784733682792821296847865466150449994040566440786680545820440235886777134639793001845982009645909) (fuel := 371) prime_step_4 (by decide +kernel)


private lemma prime_step_2 : Nat.Prime 953411908372642931653525858310262516052511948806592446223336246649105418623066039325770018757663017990391163261924998971750766073515136783011 :=
  ecpp_step (a := 354475778614332644029211321706726598860019515998487480882531740967837562295149963553362395450578225522219401819587289807485355978331288614020) (b := 472634371485776858705615095608968798480026021331316641176708987957116749726866618071149860600770967362959202426116386409980474637775051485360) (xQ := 813814931771023462838215906790971588101349208089192409582463173415306432077047308028298318495878915162123960289250117358060829086326594372258) (yQ := 568212297807452415400292545583232673945340981018960097950445933798902873288603913878451936459788687287346936091294005596722427328363150010876) (fuel := 431) prime_step_3 (by decide +kernel)


private lemma prime_step_1 : Nat.Prime 4695553648735266438393614852178042891558621347872467797649931014746844189828548590445375975609335434409255475111662650237755046079356228775772921 :=
  ecpp_step (a := 1972870035015686056858409173520877280560250797635661634878036888676114564823905092236204913058122589570365212102401573282932412422345016425360448) (b := 4445615789167301663501349350465946781412581430338752955018645268948639169768302455121053925778305349319747124809376149013791639001134163467422246) (xQ := 2801980327373209804248096549019620812103049321645809432281992085971468487049884094638530166218682387136703698964708412723147491335298084239435059) (yQ := 268598687175244447495893325243751185366865320174738734362344867648142490460061547328396642492059612920451184530422294762266659386985454076535378) (fuel := 470) prime_step_2 (by decide +kernel)


private lemma prime_step_0 : Nat.Prime 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275663694519 :=
  ecpp_step (a := 1643671329078639040713761416924420915508488858604156745585472114329878807572371043689990329924622152393854086234802046331788004618423530693544423870315123) (b := 1095780886052426027142507611282947277005659239069437830390314742886585871714914029126660219949748101595902724156534697554525336412282353795696282580210082) (xQ := 1563133550171925323620527737699705148589662546338754257693349846411627744657527744662114677597145482668741686120031482475381670165135714898440312753371616) (yQ := 943114373654110995619659106324455971699248050934909919071665700789967570574884070984455983570484688517168379482712158435104320990274936815591064344140795) (fuel := 482) prime_step_1 (by decide +kernel)

private lemma primorial_379_add_409 : primorial 379 + 409 = 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275663694519 := by
  decide +kernel

end OeisA005234R1H1R1H1

theorem OMA.solution : OMA.R_oeis_a005234_R1_H1_R1.H1 := by
  change (primorial 379 + 409).Prime
  rw [OeisA005234R1H1R1H1.primorial_379_add_409]
  exact OeisA005234R1H1R1H1.prime_step_0
