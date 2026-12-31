import OMAReductions.R_mse_4632595_R2_H2_R1_H2_R1
import Mathlib

-- Step mse-4632595.R2.H2.R1.H2.R1.H1:
-- For every 330 < m <= 660 with 2 not dividing m and 3 not dividing m,
-- there exists n >= 1 with (Nat.fib (m + n) - Nat.fib n).Prime.
-- Credit: @bigdegenenergy

namespace OMA.P_mse_4632595_R2_H2_R1_H2_R1_H1

open WeierstrassCurve WeierstrassCurve.Affine

/- -- Part 1: Fast structural computable primitives -/

private def fibAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | n + 1, a, b => fibAux n b (a + b)

private lemma fibAux_eq (n k : ℕ) :
    fibAux n (Nat.fib k) (Nat.fib (k + 1)) = Nat.fib (k + n) := by
  induction n generalizing k with
  | zero => simp [fibAux]
  | succ n ih =>
    simp only [fibAux, ← Nat.fib_add_two]
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih (k + 1)

private lemma fibAux_zero (n : ℕ) : fibAux n 0 1 = Nat.fib n := by
  simpa using fibAux_eq n 0

private def subMod (a b N : ℕ) : ℕ := (a + N - b % N) % N

private lemma natCast_mod_eq {p N : ℕ} (hp : p ∣ N) (x : ℕ) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  rcases hp with ⟨k, rfl⟩
  have h1 : x = (p * k) * (x / (p * k)) + x % (p * k) := (Nat.div_add_mod x (p * k)).symm
  have h2 := congrArg (Nat.cast (R := ZMod p)) h1
  push_cast at h2
  rw [ZMod.natCast_self, zero_mul, zero_mul, zero_add] at h2
  exact h2.symm

private lemma subMod_cast {p N : ℕ} (hp : p ∣ N) (hN : 0 < N) (a b : ℕ) :
    ((subMod a b N : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hlt : b % N < N := Nat.mod_lt b hN
  have hle : b % N ≤ a + N := by omega
  dsimp only [subMod]
  rw [natCast_mod_eq hp, Nat.cast_sub hle, Nat.cast_add, natCast_mod_eq hp]
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hp
  rw [hN0, add_zero]

private lemma ne_zero_of_mul_mod_eq_one {p N a inv : ℕ} [Fact p.Prime]
    (hp : p ∣ N) (h : (a * inv) % N = 1) : (a : ZMod p) ≠ 0 := by
  intro ha0
  have h1 : (((a * inv) % N : ℕ) : ZMod p) = (1 : ZMod p) := by rw [h]; simp
  rw [natCast_mod_eq hp, Nat.cast_mul, ha0, zero_mul] at h1
  exact zero_ne_one h1

private def modPowGo : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc => if e == 0 then some acc else none
  | fuel + 1, b, e, m, acc =>
    if e == 0 then some acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      modPowGo fuel ((b * b) % m) (e / 2) m acc'

private def modPow (b e m : ℕ) : Option ℕ :=
  modPowGo 2000 (b % m) e m (1 % m)

private lemma modPowGo_cast {p m : ℕ} (hp : p ∣ m) :
    ∀ (fuel b e acc res : ℕ),
      modPowGo fuel b e m acc = some res →
      (res : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc res h
    dsimp only [modPowGo] at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp [he] at h
  | succ fuel ih =>
    intro b e acc res h
    dsimp only [modPowGo] at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he
      rw [hbeq0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · have hbeq1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [hbeq1] at h
        simp only [↓reduceIte] at h
        have hrec := ih ((b * b) % m) (e / 2) ((acc * b) % m) res h
        rw [hrec, natCast_mod_eq hp, natCast_mod_eq hp, Nat.cast_mul, Nat.cast_mul]
        rw [hodd] at hdiv
        conv_rhs => rw [hdiv, pow_add, pow_one, mul_comm 2, pow_mul, sq]
        ring
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        rw [hbeq1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hrec := ih ((b * b) % m) (e / 2) acc res h
        rw [hrec, natCast_mod_eq hp, Nat.cast_mul]
        have hev : e % 2 = 0 := by omega
        rw [hev, add_zero] at hdiv
        conv_rhs => rw [hdiv, pow_mul, sq]

private lemma modPow_cast {p m b e res : ℕ} (hp : p ∣ m) (h : modPow b e m = some res) :
    (res : ZMod p) = (b : ZMod p) ^ e := by
  have h1 := modPowGo_cast hp 2000 (b % m) e (1 % m) res h
  rw [h1, natCast_mod_eq hp, natCast_mod_eq hp]
  simp

/- -- Part 2: Rule 1 (`small` trial division) -/

private def noDivFrom (N : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (d * d > N)
  | k + 1, d =>
    if d * d > N then true
    else if N % d == 0 then false
    else noDivFrom N k (d + 1)

private lemma noDivFrom_sound (N : ℕ) :
    ∀ (k d : ℕ), noDivFrom N k d = true → ∀ m : ℕ, d ≤ m → m * m ≤ N → ¬ m ∣ N := by
  intro k
  induction k with
  | zero =>
    intro d h m hdm hm2 _
    simp only [noDivFrom, decide_eq_true_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ k ih =>
    intro d h m hdm hm2 hdvd
    dsimp only [noDivFrom] at h
    by_cases hgt : d * d > N
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hgt] at h
      by_cases hmod : N % d = 0
      · have hb : (N % d == 0) = true := beq_iff_eq.mpr hmod
        rw [hb] at h
        simp at h
      · have hb : (N % d == 0) = false := beq_false_of_ne hmod
        rw [hb] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases eq_or_lt_of_le hdm with rfl | hlt
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hm2 hdvd

private lemma prime_of_small {N : ℕ} (h2 : 2 ≤ N) (hnd : noDivFrom N 100 2 = true) :
    Nat.Prime N := by
  by_contra hnp
  have hne1 : N ≠ 1 := by omega
  have hminP : N.minFac.Prime := Nat.minFac_prime hne1
  have hminD : N.minFac ∣ N := Nat.minFac_dvd N
  have hminSq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact noDivFrom_sound N 100 2 hnd N.minFac hminP.two_le hminSq hminD

/- -- Part 3: Rule 2 (Classic Pocklington `F^2 > N`) -/

private lemma pow_dvd_of_dvd_and_not_dvd_div {q e M d : ℕ}
    (hq : q.Prime) (hqe : q ^ e ∣ M) (hM : 0 < M) (hdM : d ∣ M) (hnd : ¬ d ∣ M / q) :
    q ^ e ∣ d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' hdM
  rw [hq.pow_dvd_iff_le_factorization hd0]
  by_contra hlt
  push Not at hlt
  apply hnd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hpq : p = q
  · subst hpq
    have hpk_le : k ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd0).mp hpk
    have hM_ge : e ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization hM.ne').mp hqe
    have hqM : p ∣ M := dvd_trans (dvd_pow_self p (by omega)) hqe
    have hMdiv0 : M / p ≠ 0 := by
      have : p ≤ M := Nat.le_of_dvd hM hqM
      exact (Nat.div_pos this hp.pos).ne'
    rw [hp.pow_dvd_iff_le_factorization hMdiv0]
    have hfac : (M / p).factorization p = M.factorization p - 1 := by
      rw [Nat.factorization_div hqM, Finsupp.tsub_apply, hp.factorization_self]
    omega
  · have hpkM : p ^ k ∣ M := dvd_trans hpk hdM
    have hqM : q ∣ M := dvd_trans (dvd_pow_self q (by omega)) hqe
    have hcop : Nat.Coprime (p ^ k) q := (hp.coprime_iff_not_dvd.mpr fun h =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).pow_left k
    have hmul : p ^ k ∣ q * (M / q) := by rwa [Nat.mul_div_cancel' hqM]
    exact hcop.dvd_of_dvd_mul_left hmul

private lemma pocklington_pow_dvd {p N q e a r : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 2 ≤ N) (hq : q.Prime) (hqe : q ^ e ∣ N - 1)
    (hpow1 : modPow a (N - 1) N = some 1)
    (hpowq : modPow a ((N - 1) / q) N = some r)
    (hr1 : 1 ≤ r) (hrne : ((r - 1 : ℕ) : ZMod p) ≠ 0) :
    q ^ e ∣ p - 1 := by
  have ha_pow1 : (a : ZMod p) ^ (N - 1) = 1 := by
    have := modPow_cast hpN hpow1
    simpa using this.symm
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N - 1 ≠ 0)] at ha_pow1
    exact zero_ne_one ha_pow1
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
  have hu1 : u ^ (N - 1) = 1 := Units.ext (by simpa [u] using ha_pow1)
  have hord_dvd_N : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu1
  have hord_dvd_p : orderOf u ∣ p - 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    rw [← hcard]
    exact orderOf_dvd_card
  have hnot_dvd : ¬ orderOf u ∣ (N - 1) / q := by
    intro hdvd
    have huq : u ^ ((N - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    have haq : (a : ZMod p) ^ ((N - 1) / q) = 1 := congrArg Units.val huq
    have hr_eq : (r : ZMod p) = 1 := (modPow_cast hpN hpowq).trans haq
    apply hrne
    rw [Nat.cast_sub hr1, hr_eq, Nat.cast_one, sub_self]
  have hqe_ord : q ^ e ∣ orderOf u :=
    pow_dvd_of_dvd_and_not_dvd_div hq hqe (by omega) hord_dvd_N hnot_dvd
  exact dvd_trans hqe_ord hord_dvd_p

/- -- Part 4: Rule 3 (Jacobian ECPP with trivial `2p + 1` bound) -/

private def jacDbl (P : ℕ × ℕ × ℕ) (A N : ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  let XX := (X * X) % N
  let YY := (Y * Y) % N
  let YYYY := (YY * YY) % N
  let ZZ := (Z * Z) % N
  let S := (4 * X * YY) % N
  let M := (3 * XX + A * ((ZZ * ZZ) % N)) % N
  let X3 := subMod ((M * M) % N) ((2 * S) % N) N
  let Y3 := subMod ((M * subMod S X3 N) % N) ((8 * YYYY) % N) N
  let Z3 := (2 * Y * Z) % N
  (X3, Y3, Z3)

private def jacAdd (P1 P2 : ℕ × ℕ × ℕ) (N : ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  let Z1Z1 := (Z1 * Z1) % N
  let Z2Z2 := (Z2 * Z2) % N
  let U1 := (X1 * Z2Z2) % N
  let U2 := (X2 * Z1Z1) % N
  let S1 := (Y1 * ((Z2 * Z2Z2) % N)) % N
  let S2 := (Y2 * ((Z1 * Z1Z1) % N)) % N
  let H := subMod U2 U1 N
  let R := subMod S2 S1 N
  let HH := (H * H) % N
  let HHH := (H * HH) % N
  let V := (U1 * HH) % N
  let X3 := subMod (subMod ((R * R) % N) HHH N) ((2 * V) % N) N
  let Y3 := subMod ((R * subMod V X3 N) % N) ((S1 * HHH) % N) N
  let Z3 := (H * ((Z1 * Z2) % N)) % N
  (X3, Y3, Z3)

private def jacMulGo (A N : ℕ) :
    ℕ → ℕ → (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)
  | 0, k, _, acc => if k == 0 then acc else none
  | fuel + 1, k, base, acc =>
    if k == 0 then acc
    else if k == 1 then
      match acc with
      | none => some base
      | some P => some (jacAdd P base N)
    else
      let acc' := if k % 2 == 1 then
        match acc with
        | none => some base
        | some P => some (jacAdd P base N)
      else acc
      jacMulGo A N fuel (k / 2) (jacDbl base A N) acc'

private def shortW (p A B : ℕ) : Affine (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (A : ZMod p), a₆ := (B : ZMod p) }

private def JacRep {p A B : ℕ} [Fact p.Prime] (T : ℕ × ℕ × ℕ)
    (P : (shortW p A B).Point) : Prop :=
  (T.2.2 : ZMod p) ≠ 0 →
    ∃ h : (shortW p A B).Nonsingular
        ((T.1 : ZMod p) / (T.2.2 : ZMod p) ^ 2)
        ((T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3),
      P = Point.some _ _ h

private lemma jacRep_dbl {p N A B : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N) {T : ℕ × ℕ × ℕ} {P : (shortW p A B).Point}
    (hP : JacRep T P) : JacRep (jacDbl T A N) (P + P) := by
  rcases T with ⟨X, Y, Z⟩
  intro hZ3
  have hZ3' : (2 : ZMod p) * (Y : ZMod p) * (Z : ZMod p) ≠ 0 := by
    simpa [jacDbl, natCast_mod_eq hpN] using hZ3
  have h2Y : (2 : ZMod p) * (Y : ZMod p) ≠ 0 := left_ne_zero_of_mul hZ3'
  have h2 : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul h2Y
  have hY : (Y : ZMod p) ≠ 0 := right_ne_zero_of_mul h2Y
  have hZ : (Z : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ3'
  obtain ⟨hns, rfl⟩ := hP hZ
  set x : ZMod p := (X : ZMod p) / (Z : ZMod p) ^ 2
  set y : ZMod p := (Y : ZMod p) / (Z : ZMod p) ^ 3
  have hnegY : ∀ u v : ZMod p, (shortW p A B).negY u v = -v := fun u v => by
    simp [shortW, Affine.negY]
  have hyneg : y ≠ (shortW p A B).negY x y := by
    rw [hnegY]
    intro heq
    apply h2Y
    have h2y : (2 : ZMod p) * y = 0 := by
      have : y + y = 0 := by linear_combination heq
      linear_combination this
    have hmul : (2 : ZMod p) * (Y : ZMod p) = (2 : ZMod p) * y * (Z : ZMod p) ^ 3 := by
      dsimp only [y]; field_simp [hZ]
    rw [hmul, h2y, zero_mul]
  have hadd := Point.add_self_of_Y_ne (h₁ := hns) hyneg
  generalize_proofs hns' at hadd
  have hZ3eq : ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) = 2 * (Y : ZMod p) * (Z : ZMod p) := by
    simp only [jacDbl, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat]
  have hX3eq : ((jacDbl (X, Y, Z) A N).1 : ZMod p) =
      (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) ^ 2 -
        2 * (4 * (X : ZMod p) * (Y : ZMod p) ^ 2) := by
    simp only [jacDbl, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat]
    ring
  have hY3eq : ((jacDbl (X, Y, Z) A N).2.1 : ZMod p) =
      (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
        (4 * (X : ZMod p) * (Y : ZMod p) ^ 2 - ((jacDbl (X, Y, Z) A N).1 : ZMod p)) -
        8 * (Y : ZMod p) ^ 4 := by
    simp only [jacDbl, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat]
    ring
  have hsl : (shortW p A B).slope x x y y =
      (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) /
        (2 * (Y : ZMod p) * (Z : ZMod p)) := by
    rw [Affine.slope, if_pos rfl, if_neg hyneg, hnegY]
    change (3 * x ^ 2 + 2 * 0 * x + (A : ZMod p) - 0 * y) / (y - -y) = _
    have hy2 : y - -y = 2 * y := by ring
    rw [hy2]
    have h2y : (2 : ZMod p) * y ≠ 0 := by
      dsimp only [y]; exact mul_ne_zero h2 (div_ne_zero hY (pow_ne_zero 3 hZ))
    have hden : (2 : ZMod p) * (Y : ZMod p) * (Z : ZMod p) ≠ 0 :=
      mul_ne_zero h2Y hZ
    rw [div_eq_div_iff h2y hden]
    have hxZ : x * (Z : ZMod p) ^ 2 = (X : ZMod p) := by
      dsimp only [x]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hZ)
    have hyZ : y * (Z : ZMod p) ^ 3 = (Y : ZMod p) := by
      dsimp only [y]; exact div_mul_cancel₀ _ (pow_ne_zero 3 hZ)
    apply mul_right_cancel₀ (pow_ne_zero 4 hZ)
    calc (3 * x ^ 2 + 2 * 0 * x + (A : ZMod p) - 0 * y) *
            (2 * (Y : ZMod p) * (Z : ZMod p)) * (Z : ZMod p) ^ 4
        = (3 * (x * (Z : ZMod p) ^ 2) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
            (2 * (Y : ZMod p) * (Z : ZMod p)) := by ring
      _ = (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
            (2 * (y * (Z : ZMod p) ^ 3) * (Z : ZMod p)) := by rw [hxZ, hyZ]
      _ = (3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4) *
            (2 * y) * (Z : ZMod p) ^ 4 := by ring
  have hXeq : (shortW p A B).addX x x ((shortW p A B).slope x x y y) =
      ((jacDbl (X, Y, Z) A N).1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 2 := by
    rw [Affine.addX, hsl, hX3eq, hZ3eq]
    change _ + 0 * _ - 0 - x - x = _
    dsimp only [x]
    field_simp [hZ, h2, hY]
    ring
  have hYeq : (shortW p A B).addY x x y ((shortW p A B).slope x x y y) =
      ((jacDbl (X, Y, Z) A N).2.1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 3 := by
    rw [Affine.addY, Affine.negAddY, hnegY, hXeq, hsl, hY3eq, hX3eq, hZ3eq]
    dsimp only [x, y]
    field_simp [hZ, h2, hY]
    ring
  have hns'' : (shortW p A B).Nonsingular
      (((jacDbl (X, Y, Z) A N).1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 2)
      (((jacDbl (X, Y, Z) A N).2.1 : ZMod p) / ((jacDbl (X, Y, Z) A N).2.2 : ZMod p) ^ 3) := by
    rwa [hXeq, hYeq] at hns'
  refine ⟨hns'', ?_⟩
  rw [hadd]
  congr 1

private lemma jacRep_add {p N A B : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N)
    {T1 T2 : ℕ × ℕ × ℕ} {P1 P2 : (shortW p A B).Point}
    (hP1 : JacRep T1 P1) (hP2 : JacRep T2 P2) :
    JacRep (jacAdd T1 T2 N) (P1 + P2) := by
  rcases T1 with ⟨X1, Y1, Z1⟩
  rcases T2 with ⟨X2, Y2, Z2⟩
  intro hZ3
  have hZ3eq : ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) =
      ((X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - (X1 : ZMod p) * (Z2 : ZMod p) ^ 2) *
        ((Z1 : ZMod p) * (Z2 : ZMod p)) := by
    simp only [jacAdd, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul]
    ring
  rw [hZ3eq] at hZ3
  have hHne : (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 ≠ 0 :=
    left_ne_zero_of_mul hZ3
  have hZ12 : (Z1 : ZMod p) * (Z2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ3
  have hZ1 : (Z1 : ZMod p) ≠ 0 := left_ne_zero_of_mul hZ12
  have hZ2 : (Z2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ12
  obtain ⟨hns1, rfl⟩ := hP1 hZ1
  obtain ⟨hns2, rfl⟩ := hP2 hZ2
  set x1 : ZMod p := (X1 : ZMod p) / (Z1 : ZMod p) ^ 2
  set y1 : ZMod p := (Y1 : ZMod p) / (Z1 : ZMod p) ^ 3
  set x2 : ZMod p := (X2 : ZMod p) / (Z2 : ZMod p) ^ 2
  set y2 : ZMod p := (Y2 : ZMod p) / (Z2 : ZMod p) ^ 3
  have hxne : x1 ≠ x2 := by
    intro heq
    apply hHne
    have hmul : (X1 : ZMod p) * (Z2 : ZMod p) ^ 2 = (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 := by
      have : x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) =
          x2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by rw [heq]
      dsimp only [x1, x2] at this
      field_simp [hZ1, hZ2] at this
      linear_combination this
    linear_combination -hmul
  have hadd := Point.add_of_X_ne (h₁ := hns1) (h₂ := hns2) hxne
  generalize_proofs hns' at hadd
  set H : ZMod p := (X2 : ZMod p) * (Z1 : ZMod p) ^ 2 - (X1 : ZMod p) * (Z2 : ZMod p) ^ 2
  set R : ZMod p := (Y2 : ZMod p) * (Z1 : ZMod p) ^ 3 - (Y1 : ZMod p) * (Z2 : ZMod p) ^ 3
  set U1 : ZMod p := (X1 : ZMod p) * (Z2 : ZMod p) ^ 2
  set S1 : ZMod p := (Y1 : ZMod p) * (Z2 : ZMod p) ^ 3
  have hHne' : H ≠ 0 := hHne
  have hZ3ne : H * ((Z1 : ZMod p) * (Z2 : ZMod p)) ≠ 0 := mul_ne_zero hHne' hZ12
  have hX3eq : ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).1 : ZMod p) =
      R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2 := by
    simp only [jacAdd, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat,
      H, R, U1]
    ring
  have hY3eq : ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.1 : ZMod p) =
      R * (U1 * H ^ 2 - (R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2)) - S1 * H ^ 3 := by
    simp only [jacAdd, subMod_cast hpN hN, natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_ofNat,
      H, R, U1, S1]
    ring
  have hnegY : ∀ u v : ZMod p, (shortW p A B).negY u v = -v := fun u v => by
    simp [shortW, Affine.negY]
  have hsl : (shortW p A B).slope x1 x2 y1 y2 = R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) := by
    rw [Affine.slope, if_neg hxne]
    rw [div_eq_div_iff (sub_ne_zero.mpr hxne) hZ3ne]
    have hmul1 : (y1 - y2) * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3) = -R := by
      dsimp only [y1, y2, R]; field_simp [hZ1, hZ2]; ring
    have hmul2 : (x1 - x2) * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = -H := by
      dsimp only [x1, x2, H]; field_simp [hZ1, hZ2]; ring
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2))
    calc (y1 - y2) * (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) *
            ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)
        = ((y1 - y2) * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3)) * H := by ring
      _ = (-R) * H := by rw [hmul1]
      _ = R * (-H) := by ring
      _ = R * ((x1 - x2) * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) := by rw [hmul2]
      _ = R * (x1 - x2) * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by ring
  have hXeq : (shortW p A B).addX x1 x2 ((shortW p A B).slope x1 x2 y1 y2) =
      ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 2 := by
    rw [Affine.addX, hsl, hX3eq, hZ3eq]
    change _ + 0 * _ - 0 - x1 - x2 = _
    have hx1 : x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = U1 := by
      dsimp only [x1, U1]; field_simp [hZ1, hZ2]
    have hx2 : x2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = U1 + H := by
      dsimp only [x2, U1, H]; field_simp [hZ1, hZ2]; ring
    rw [eq_div_iff (pow_ne_zero 2 hZ3ne)]
    have hden2 : (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) ^ 2 =
        H ^ 2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by ring
    calc ((R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p)))) ^ 2 +
            0 * (R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p)))) - 0 - x1 - x2) *
            (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) ^ 2
        = (R / (H * ((Z1 : ZMod p) * (Z2 : ZMod p))) *
            (H * ((Z1 : ZMod p) * (Z2 : ZMod p)))) ^ 2 -
          H ^ 2 * (x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) -
          H ^ 2 * (x2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) := by
            rw [hden2]; ring
      _ = R ^ 2 - H ^ 2 * U1 - H ^ 2 * (U1 + H) := by
            rw [div_mul_cancel₀ R hZ3ne, hx1, hx2]
      _ = R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2 := by ring
  have hYeq : (shortW p A B).addY x1 x2 y1 ((shortW p A B).slope x1 x2 y1 y2) =
      ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 3 := by
    rw [Affine.addY, Affine.negAddY, hnegY, hXeq, hsl, hY3eq, hX3eq, hZ3eq]
    have hx1 : x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) = U1 := by
      dsimp only [x1, U1]; field_simp [hZ1, hZ2]
    have hy1 : y1 * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3) = S1 := by
      dsimp only [y1, S1]; field_simp [hZ1, hZ2]
    rw [eq_div_iff (pow_ne_zero 3 hZ3ne)]
    set D := H * ((Z1 : ZMod p) * (Z2 : ZMod p))
    have hD : D ≠ 0 := hZ3ne
    have hD2 : D ^ 2 = H ^ 2 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2) := by
      dsimp only [D]; ring
    have hD3 : D ^ 3 = H ^ 3 * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3) := by
      dsimp only [D]; ring
    set X3 := R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2
    calc -(R / D * (X3 / D ^ 2 - x1) + y1) * D ^ 3
        = (R / D * D) * (x1 * D ^ 2 - (X3 / D ^ 2 * D ^ 2)) - y1 * D ^ 3 := by ring
      _ = R * (x1 * D ^ 2 - X3) - y1 * D ^ 3 := by
            rw [div_mul_cancel₀ R hD, div_mul_cancel₀ X3 (pow_ne_zero 2 hD)]
      _ = R * (H ^ 2 * (x1 * ((Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2)) - X3) -
            H ^ 3 * (y1 * ((Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3)) := by
            rw [hD2, hD3]; ring
      _ = R * (U1 * H ^ 2 - X3) - S1 * H ^ 3 := by rw [hx1, hy1]; ring
  have hns'' : (shortW p A B).Nonsingular
      (((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 2)
      (((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.1 : ZMod p) /
        ((jacAdd (X1, Y1, Z1) (X2, Y2, Z2) N).2.2 : ZMod p) ^ 3) := by
    rwa [hXeq, hYeq] at hns'
  refine ⟨hns'', ?_⟩
  rw [hadd]
  congr 1

private lemma jacRep_mulGo {p N A B : ℕ} [Fact p.Prime]
    (hpN : p ∣ N) (hN : 0 < N) :
    ∀ (fuel k : ℕ) (base : ℕ × ℕ × ℕ) (acc : Option (ℕ × ℕ × ℕ))
      (P_base P_acc : (shortW p A B).Point) (out : ℕ × ℕ × ℕ),
      JacRep base P_base →
      (match acc with | none => P_acc = 0 | some T => JacRep T P_acc) →
      jacMulGo A N fuel k base acc = some out →
      JacRep out (P_acc + k • P_base) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k base acc Pb Pa out _ hacc h
    dsimp only [jacMulGo] at h
    by_cases hk : k = 0
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases acc with
      | none => exact absurd h (by simp)
      | some T =>
        injection h with hT; subst hT
        simpa using hacc
    · simp [hk] at h
  | succ fuel ih =>
    intro k base acc Pb Pa out hb hacc h
    dsimp only [jacMulGo] at h
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases acc with
      | none => exact absurd h (by simp)
      | some T =>
        injection h with hT; subst hT
        simpa using hacc
    · have hb0 : (k == 0) = false := beq_false_of_ne hk0
      rw [hb0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk1 : k = 1
      · subst hk1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases acc with
        | none =>
          injection h with hT; subst hT
          simpa [hacc] using hb
        | some T =>
          injection h with hT; subst hT
          simpa using jacRep_add hpN hN hacc hb
      · have hb1 : (k == 1) = false := beq_false_of_ne hk1
        rw [hb1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hdbl : JacRep (jacDbl base A N) (Pb + Pb) := jacRep_dbl hpN hN hb
        have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        by_cases hodd : k % 2 = 1
        · have hbo : (k % 2 == 1) = true := beq_iff_eq.mpr hodd
          rw [hbo] at h
          simp only [↓reduceIte] at h
          have hsmul : Pa + k • Pb = (Pa + Pb) + (k / 2) • (Pb + Pb) := by
            rw [← two_smul ℕ Pb, ← mul_nsmul, add_assoc]
            conv_lhs => rw [hdiv, hodd, add_nsmul, one_nsmul, add_comm ((2 * (k / 2)) • Pb)]
          rw [hsmul]
          cases acc with
          | none =>
            have hPa0 : Pa = 0 := hacc
            have hacc' : JacRep base (Pa + Pb) := by simpa [hPa0] using hb
            exact ih (k / 2) (jacDbl base A N) (some base) (Pb + Pb) (Pa + Pb) out hdbl hacc' h
          | some T =>
            have hacc' : JacRep (jacAdd T base N) (Pa + Pb) := jacRep_add hpN hN hacc hb
            exact ih (k / 2) (jacDbl base A N) (some (jacAdd T base N)) (Pb + Pb) (Pa + Pb) out
              hdbl hacc' h
        · have hbo : (k % 2 == 1) = false := beq_false_of_ne hodd
          rw [hbo] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hev : k % 2 = 0 := by omega
          have hsmul : Pa + k • Pb = Pa + (k / 2) • (Pb + Pb) := by
            rw [← two_smul ℕ Pb, ← mul_nsmul]
            conv_lhs => rw [hdiv, hev, add_zero]
          rw [hsmul]
          exact ih (k / 2) (jacDbl base A N) acc (Pb + Pb) Pa out hdbl hacc h

private lemma card_point_le_two_mul_add_one (p A B : ℕ) [Fact p.Prime] :
    Finite (shortW p A B).Point ∧ Nat.card (shortW p A B).Point ≤ 2 * p + 1 := by
  classical
  set W := shortW p A B
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p))
  let f : W.Point → Option S
    | Point.zero => none
    | Point.some x y h =>
      some ⟨(x, y), by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq := (W.equation_iff x y).mp h.1
        simp only [W, shortW, zero_mul, add_zero] at heq
        exact heq⟩
  have hfinj : Function.Injective f := by
    intro P1 P2 h
    cases P1 with
    | zero =>
      cases P2 with
      | zero => rfl
      | some _ _ _ => simp [f] at h
    | some x1 y1 h1 =>
      cases P2 with
      | zero => simp [f] at h
      | some x2 y2 h2 =>
        simp only [f, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  have hfin : Finite W.Point := Finite.of_injective f hfinj
  refine ⟨hfin, ?_⟩
  have hle1 : Nat.card W.Point ≤ Nat.card (Option S) :=
    Nat.card_le_card_of_injective f hfinj
  have hopt : Nat.card (Option S) = S.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  have hS : S.card ≤ 2 * p := by
    let fiber (x : ZMod p) : Finset (ZMod p) :=
      Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p))
    have hfib : ∀ x : ZMod p, (fiber x).card ≤ 2 := by
      intro x
      by_cases hne : (fiber x).Nonempty
      · obtain ⟨y0, hy0⟩ := hne
        have hy0' : y0 ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p) := (Finset.mem_filter.mp hy0).2
        have hsub : fiber x ⊆ ({y0, -y0} : Finset (ZMod p)) := by
          intro y hy
          have hy' : y ^ 2 = y0 ^ 2 := ((Finset.mem_filter.mp hy).2).trans hy0'.symm
          have hfac : (y - y0) * (y + y0) = 0 := by linear_combination hy'
          rcases mul_eq_zero.mp hfac with h1 | h2
          · simp [sub_eq_zero.mp h1]
          · simp [eq_neg_of_add_eq_zero_left h2]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hSsub : S ⊆ Finset.univ.biUnion (fun x : ZMod p => (fiber x).image (fun y => (x, y))) := by
      intro xy hxy
      rw [Finset.mem_biUnion]
      refine ⟨xy.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨xy.2, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩
    calc S.card
        ≤ (Finset.univ.biUnion (fun x : ZMod p => (fiber x).image (fun y => (x, y)))).card :=
          Finset.card_le_card hSsub
      _ ≤ ∑ x : ZMod p, ((fiber x).image (fun y => (x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ x : ZMod p, (fiber x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _x : ZMod p, 2 := Finset.sum_le_sum fun x _ => hfib x
      _ = 2 * p := by simp [ZMod.card, mul_comm]
  omega

private lemma ecpp_prime {N A B x y m q invZ : ℕ}
    (hq : q.Prime) (hN5 : 5 ≤ N) (hN2 : N % 2 ≠ 0) (hN3 : N % 3 ≠ 0)
    (hq3 : 3 ≤ q) (hqOdd : q % 2 = 1) (hqBound : 4 * N < (q - 1) * (q - 1))
    (hcurve : (y * y) % N = (x * x * x + A * x + B) % N)
    (_hm1 : 1 ≤ m)
    {TQ T1 : ℕ × ℕ × ℕ}
    (hQ : jacMulGo A N 2000 m (x % N, y % N, 1) none = some TQ)
    (hQ1 : jacMulGo A N 2000 (q / 2) TQ none = some T1)
    (hXeq : (T1.1 * ((jacAdd T1 TQ N).2.2 * (jacAdd T1 TQ N).2.2 % N)) % N =
            ((jacAdd T1 TQ N).1 * (T1.2.2 * T1.2.2 % N)) % N)
    (hYeq : (T1.2.1 * ((jacAdd T1 TQ N).2.2 * ((jacAdd T1 TQ N).2.2 * (jacAdd T1 TQ N).2.2 % N) % N) +
             (jacAdd T1 TQ N).2.1 * (T1.2.2 * (T1.2.2 * T1.2.2 % N) % N)) % N = 0)
    (hinv : (((((4 * (((A * A) % N * A) % N) + 27 * ((B * B) % N)) % N * TQ.2.2) % N *
               T1.2.2) % N * (jacAdd T1 TQ N).2.2) % N * invZ) % N = 1) :
    Nat.Prime N := by
  by_contra hnp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hpSq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hpN; exact hN2 (Nat.mod_eq_zero_of_dvd hpN)
  have hp_ne3 : p ≠ 3 := by
    intro h3; rw [h3] at hpN; exact hN3 (Nat.mod_eq_zero_of_dvd hpN)
  have hprod_ne := ne_zero_of_mul_mod_eq_one hpN hinv
  simp only [natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hprod_ne
  set T2 := jacAdd T1 TQ N
  have hZ2_ne : (T2.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hprod_ne
  have h123 : ((4 * ((A : ZMod p) * (A : ZMod p) * (A : ZMod p)) +
      27 * ((B : ZMod p) * (B : ZMod p))) * (TQ.2.2 : ZMod p) * (T1.2.2 : ZMod p)) ≠ 0 :=
    left_ne_zero_of_mul hprod_ne
  have hZ1_ne : (T1.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul h123
  have h12 : (4 * ((A : ZMod p) * (A : ZMod p) * (A : ZMod p)) +
      27 * ((B : ZMod p) * (B : ZMod p))) * (TQ.2.2 : ZMod p) ≠ 0 :=
    left_ne_zero_of_mul h123
  have hZQ_ne : (TQ.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul h12
  have hΔ427 : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0 := by
    convert left_ne_zero_of_mul h12 using 1
    ring
  set W := shortW p A B
  have hΔ_ne : W.Δ ≠ 0 := by
    have hΔeq : W.Δ = (-16 : ZMod p) * (4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2) := by
      simp only [W, shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      ring
    rw [hΔeq]
    refine mul_ne_zero ?_ hΔ427
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd
      have := hp.two_le
      omega
    have h16 : (-16 : ZMod p) = -((2 : ZMod p) ^ 4) := by norm_num
    rw [h16]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  have hEqP : W.Equation (x : ZMod p) (y : ZMod p) := by
    rw [W.equation_iff]
    simp only [W, shortW, zero_mul, add_zero]
    have h1 := congrArg (Nat.cast (R := ZMod p)) hcurve
    simp only [natCast_mod_eq hpN, Nat.cast_mul, Nat.cast_add] at h1
    linear_combination h1
  have hnsP : W.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ_ne).mp hEqP
  let P : W.Point := Point.some (x : ZMod p) (y : ZMod p) hnsP
  have hrepP : JacRep (x % N, y % N, 1) P := by
    intro _
    have hx : ((x % N : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) ^ 2 = (x : ZMod p) := by
      simp [natCast_mod_eq hpN]
    have hy : ((y % N : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) ^ 3 = (y : ZMod p) := by
      simp [natCast_mod_eq hpN]
    refine ⟨by rwa [hx, hy], ?_⟩
    simp only [P, hx, hy]
  have hrepQ : JacRep TQ (m • P) := by
    simpa using jacRep_mulGo hpN (by omega) 2000 m (x % N, y % N, 1) none P 0 TQ hrepP rfl hQ
  obtain ⟨hnsQ, hQ_eq⟩ := hrepQ hZQ_ne
  have hQ_ne0 : m • P ≠ 0 := by rw [hQ_eq]; exact Point.some_ne_zero _
  have hrepQ1 : JacRep T1 ((q / 2) • (m • P)) := by
    simpa using jacRep_mulGo hpN (by omega) 2000 (q / 2) TQ none (m • P) 0 T1 hrepQ rfl hQ1
  have hrepQ2 : JacRep T2 ((q / 2) • (m • P) + m • P) :=
    jacRep_add hpN (by omega) hrepQ1 hrepQ
  obtain ⟨hns1, hQ1_eq⟩ := hrepQ1 hZ1_ne
  obtain ⟨hns2, hQ2_eq⟩ := hrepQ2 hZ2_ne
  have hx12 : (T1.1 : ZMod p) / (T1.2.2 : ZMod p) ^ 2 = (T2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 2 := by
    have h1 := congrArg (Nat.cast (R := ZMod p)) hXeq
    simp only [natCast_mod_eq hpN, Nat.cast_mul] at h1
    field_simp [hZ1_ne, hZ2_ne]
    linear_combination h1
  have hy12 : (T1.2.1 : ZMod p) / (T1.2.2 : ZMod p) ^ 3 =
      W.negY ((T2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 2) ((T2.2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 3) := by
    have hneg : W.negY ((T2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 2)
        ((T2.2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 3) =
        -((T2.2.1 : ZMod p) / (T2.2.2 : ZMod p) ^ 3) := by
      simp [W, shortW, Affine.negY]
    rw [hneg]
    have h1 := congrArg (Nat.cast (R := ZMod p)) hYeq
    simp only [natCast_mod_eq hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at h1
    field_simp [hZ1_ne, hZ2_ne]
    linear_combination h1
  have hqQ : q • (m • P) = 0 := by
    have hqsplit : q = q / 2 + (q / 2 + 1) := by omega
    rw [hqsplit, add_nsmul, add_nsmul, one_nsmul, hQ2_eq, hQ1_eq]
    exact Point.add_of_Y_eq hx12 hy12
  have : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf (m • P) = q := addOrderOf_eq_prime hqQ hQ_ne0
  obtain ⟨hfin, hcard_le⟩ := card_point_le_two_mul_add_one p A B
  let : Fintype W.Point := Fintype.ofFinite W.Point
  have hdvd : q ∣ Fintype.card W.Point := hord ▸ addOrderOf_dvd_card
  have hpos : 0 < Fintype.card W.Point := Fintype.card_pos_iff.mpr ⟨0⟩
  have hq_le : q ≤ 2 * p + 1 := by
    calc q ≤ Fintype.card W.Point := Nat.le_of_dvd hpos hdvd
      _ = Nat.card W.Point := (Nat.card_eq_fintype_card).symm
      _ ≤ 2 * p + 1 := hcard_le
  have hqm1 : q - 1 ≤ 2 * p := by omega
  have hsq : (q - 1) * (q - 1) ≤ 4 * (p * p) := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hqm1 hqm1
      _ = 4 * (p * p) := by ring
  omega

/- -- Part 5: Certificate datatype & verified checker -/

private inductive Cert where
  | small (N : ℕ)
  | pock (N F R invR : ℕ) (wits : List (ℕ × ℕ × ℕ))
  | ecpp (N A B x y m qIdx invZ : ℕ)

private def Cert.val : Cert → ℕ
  | .small N => N
  | .pock N _ _ _ _ => N
  | .ecpp N _ _ _ _ _ _ _ => N

private def getCert (cs : List (List Cert)) (i : ℕ) : Cert :=
  (cs.getD (i / 50) []).getD (i % 50) (.small 0)

private def getVal (cs : List (List Cert)) (i : ℕ) : ℕ :=
  (getCert cs i).val

private def checkPockWits (cs : List (List Cert)) (idx N : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, prodF, prodR => some (prodF, prodR)
  | (qIdx, e, a) :: rest, prevQ, prodF, prodR =>
    if qIdx < idx then
      let q := getVal cs qIdx
      if prevQ < q && 1 ≤ e then
        if modPow a (N - 1) N == some 1 then
          match modPow a ((N - 1) / q) N with
          | some r =>
            if 1 ≤ r then
              checkPockWits cs idx N rest q (prodF * q ^ e) ((prodR * (r - 1)) % N)
            else none
          | none => none
        else none
      else none
    else none

private def checkCert (cs : List (List Cert)) (idx : ℕ) (c : Cert) : Bool :=
  match c with
  | .small N => decide (2 ≤ N) && noDivFrom N 100 2
  | .pock N F R invR wits =>
    if decide (2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F) then
      match checkPockWits cs idx N wits 0 1 1 with
      | some (prodF, prodR) => (prodF == F) && ((prodR * invR) % N == 1)
      | none => false
    else false
  | .ecpp N A B x y m qIdx invZ =>
    if decide (qIdx < idx) then
      let q := getVal cs qIdx
      if decide (5 ≤ N ∧ N % 2 ≠ 0 ∧ N % 3 ≠ 0 ∧ 3 ≤ q ∧ q % 2 = 1 ∧
          4 * N < (q - 1) * (q - 1) ∧ 1 ≤ m ∧
          (y * y) % N = (x * x * x + A * x + B) % N) then
        match jacMulGo A N 2000 m (x % N, y % N, 1) none with
        | some TQ =>
          match jacMulGo A N 2000 (q / 2) TQ none with
          | some T1 =>
            let T2 := jacAdd T1 TQ N
            let delta := (4 * (((A * A) % N * A) % N) + 27 * ((B * B) % N)) % N
            let prodZ := ((((delta * TQ.2.2) % N) * T1.2.2) % N * T2.2.2) % N
            ((T1.1 * ((T2.2.2 * T2.2.2) % N)) % N == (T2.1 * ((T1.2.2 * T1.2.2) % N)) % N) &&
            ((T1.2.1 * ((T2.2.2 * ((T2.2.2 * T2.2.2) % N)) % N) +
              T2.2.1 * ((T1.2.2 * ((T1.2.2 * T1.2.2) % N)) % N)) % N == 0) &&
            ((prodZ * invZ) % N == 1)
          | none => false
        | none => false
      else false
    else false

private lemma checkPockWits_dvd_and_zero (cs : List (List Cert)) (idx N p : ℕ) (hpN : p ∣ N) :
    ∀ (ws : List (ℕ × ℕ × ℕ)) (pq pf pr of_ or_ : ℕ),
      checkPockWits cs idx N ws pq pf pr = some (of_, or_) →
      pf ∣ of_ ∧ ((pr : ZMod p) = 0 → (or_ : ZMod p) = 0) := by
  intro ws
  induction ws with
  | nil =>
    intro pq pf pr of_ or_ hw
    simp only [checkPockWits, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    exact ⟨dvd_refl _, id⟩
  | cons w' ws' ih' =>
    rcases w' with ⟨qi', e', a'⟩
    intro pq pf pr of_ or_ hw
    dsimp only [checkPockWits] at hw
    by_cases c1 : qi' < idx
    · rw [if_pos c1] at hw
      by_cases c2 : (pq < getVal cs qi' && 1 ≤ e') = true
      · rw [if_pos c2] at hw
        by_cases c3 : (modPow a' (N - 1) N == some 1) = true
        · rw [if_pos c3] at hw
          cases hm' : modPow a' ((N - 1) / getVal cs qi') N with
          | none => rw [hm'] at hw; exact absurd hw (by simp)
          | some r' =>
            rw [hm'] at hw
            dsimp only at hw
            by_cases c4 : 1 ≤ r'
            · rw [if_pos c4] at hw
              obtain ⟨hd, hz⟩ := ih' _ _ _ _ _ hw
              refine ⟨dvd_trans (dvd_mul_right pf _) hd, fun hpr0 => hz ?_⟩
              rw [natCast_mod_eq hpN, Nat.cast_mul, hpr0, zero_mul]
            · rw [if_neg c4] at hw; exact absurd hw (by simp)
        · rw [if_neg c3] at hw; exact absurd hw (by simp)
      · rw [if_neg c2] at hw; exact absurd hw (by simp)
    · rw [if_neg c1] at hw; exact absurd hw (by simp)

private lemma checkPockWits_sound (cs : List (List Cert)) (idx N p : ℕ) [Fact p.Prime]
    (hprev : ∀ j < idx, Nat.Prime (getVal cs j))
    (hpN : p ∣ N) (hN : 2 ≤ N) :
    ∀ (wits : List (ℕ × ℕ × ℕ)) (prevQ prodF prodR outF outR : ℕ),
      (∀ q : ℕ, q.Prime → q ∣ prodF → q ≤ prevQ) →
      prodF ∣ p - 1 →
      checkPockWits cs idx N wits prevQ prodF prodR = some (outF, outR) →
      outF ∣ N - 1 →
      (outR : ZMod p) ≠ 0 →
      outF ∣ p - 1 := by
  intro wits
  induction wits with
  | nil =>
    intro prevQ prodF prodR outF outR _ hFdvd h _ _
    simp only [checkPockWits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hFdvd
  | cons w rest ih =>
    rcases w with ⟨qIdx, e, a⟩
    intro prevQ prodF prodR outF outR hbound hFdvd h houtF houtR
    dsimp only [checkPockWits] at h
    by_cases hqi : qIdx < idx
    · rw [if_pos hqi] at h
      by_cases hqe_b : (prevQ < getVal cs qIdx && 1 ≤ e) = true
      · rw [if_pos hqe_b] at h
        have hqe : prevQ < getVal cs qIdx ∧ 1 ≤ e := by
          simpa [Bool.and_eq_true] using hqe_b
        by_cases hpow1_b : (modPow a (N - 1) N == some 1) = true
        · rw [if_pos hpow1_b] at h
          have hpow1 : modPow a (N - 1) N = some 1 := beq_iff_eq.mp hpow1_b
          cases hmq : modPow a ((N - 1) / getVal cs qIdx) N with
          | none => rw [hmq] at h; exact absurd h (by simp)
          | some r =>
            rw [hmq] at h
            dsimp only at h
            by_cases hr1 : 1 ≤ r
            · rw [if_pos hr1] at h
              set q := getVal cs qIdx
              have hqP : q.Prime := hprev qIdx hqi
              obtain ⟨hpf_dvd, hzero⟩ := checkPockWits_dvd_and_zero cs idx N p hpN rest q
                (prodF * q ^ e) ((prodR * (r - 1)) % N) outF outR h
              have hr_ne0 : ((r - 1 : ℕ) : ZMod p) ≠ 0 := by
                intro h0
                apply houtR
                apply hzero
                rw [natCast_mod_eq hpN, Nat.cast_mul, h0, mul_zero]
              have hqe_dvd_N : q ^ e ∣ N - 1 :=
                dvd_trans (dvd_mul_left (q ^ e) prodF) (dvd_trans hpf_dvd houtF)
              have hqe_dvd_p : q ^ e ∣ p - 1 :=
                pocklington_pow_dvd hpN hN hqP hqe_dvd_N hpow1 hmq hr1 hr_ne0
              have hcop : Nat.Coprime prodF (q ^ e) := by
                refine (hqP.coprime_iff_not_dvd.mpr fun hd => ?_).symm.pow_right e
                have hle := hbound q hqP hd
                omega
              have hmul_dvd : prodF * q ^ e ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd hFdvd hqe_dvd_p
              have hbound' : ∀ q' : ℕ, q'.Prime → q' ∣ prodF * q ^ e → q' ≤ q := by
                intro q' hq' hd
                rcases hq'.dvd_mul.mp hd with h1 | h2
                · exact le_trans (hbound q' hq' h1) hqe.1.le
                · have hdq : q' ∣ q := hq'.dvd_of_dvd_pow h2
                  rw [(Nat.prime_dvd_prime_iff_eq hq' hqP).mp hdq]
              exact ih q (prodF * q ^ e) ((prodR * (r - 1)) % N) outF outR hbound' hmul_dvd h
                houtF houtR
            · rw [if_neg hr1] at h; exact absurd h (by simp)
        · rw [if_neg hpow1_b] at h; exact absurd h (by simp)
      · rw [if_neg hqe_b] at h; exact absurd h (by simp)
    · rw [if_neg hqi] at h; exact absurd h (by simp)

private lemma checkCert_sound (cs : List (List Cert)) (idx : ℕ) (c : Cert)
    (hprev : ∀ j < idx, Nat.Prime (getVal cs j))
    (hchk : checkCert cs idx c = true) : Nat.Prime c.val := by
  cases c with
  | small N =>
    dsimp only [Cert.val]
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact prime_of_small hchk.1 hchk.2
  | pock N F R invR wits =>
    dsimp only [Cert.val]
    dsimp only [checkCert] at hchk
    by_cases hcond : 2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F
    · have hdb : decide (2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F) = true :=
        decide_eq_true hcond
      rw [hdb, if_pos rfl] at hchk
      rcases hcond with ⟨hN2, hR1, hNR, hF2⟩
      cases hcw : checkPockWits cs idx N wits 0 1 1 with
      | none => rw [hcw] at hchk; exact absurd hchk Bool.false_ne_true
      | some fr =>
        rcases fr with ⟨prodF, prodR⟩
        rw [hcw] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨rfl, hinv⟩
        by_contra hnp
        let p := N.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have : Fact p.Prime := ⟨hp⟩
        have hpN : p ∣ N := Nat.minFac_dvd N
        have hpSq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hprodR_ne : (prodR : ZMod p) ≠ 0 := ne_zero_of_mul_mod_eq_one hpN hinv
        have hF_dvd_N1 : prodF ∣ N - 1 := ⟨R, by rw [hNR]; simp⟩
        have hF_dvd_p1 : prodF ∣ p - 1 :=
          checkPockWits_sound cs idx N p hprev hpN hN2 wits 0 1 1 prodF prodR
            (fun q hq hd => absurd (Nat.le_of_dvd (by decide) hd) (by have := hq.two_le; omega))
            (one_dvd _) hcw hF_dvd_N1 hprodR_ne
        have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
        have hF_le : prodF ≤ p - 1 := Nat.le_of_dvd hp1_pos hF_dvd_p1
        have hF_lt : prodF < p := by omega
        have : prodF * prodF < p * p := Nat.mul_lt_mul'' hF_lt hF_lt
        omega
    · have hdb : decide (2 ≤ N ∧ 1 ≤ R ∧ N = F * R + 1 ∧ N < F * F) = false :=
        decide_eq_false hcond
      rw [hdb] at hchk
      simp at hchk
  | ecpp N A B x y m qIdx invZ =>
    dsimp only [Cert.val]
    dsimp only [checkCert] at hchk
    by_cases hqi : qIdx < idx
    · rw [decide_eq_true hqi, if_pos rfl] at hchk
      set q := getVal cs qIdx
      by_cases hcond : 5 ≤ N ∧ N % 2 ≠ 0 ∧ N % 3 ≠ 0 ∧ 3 ≤ q ∧ q % 2 = 1 ∧
          4 * N < (q - 1) * (q - 1) ∧ 1 ≤ m ∧
          (y * y) % N = (x * x * x + A * x + B) % N
      · rw [decide_eq_true hcond, if_pos rfl] at hchk
        rcases hcond with ⟨hN5, hN2, hN3, hq3, hqOdd, hqBound, hm1, hcurve⟩
        cases hQ : jacMulGo A N 2000 m (x % N, y % N, 1) none with
        | none => rw [hQ] at hchk; exact absurd hchk Bool.false_ne_true
        | some TQ =>
          rw [hQ] at hchk
          dsimp only at hchk
          cases hQ1 : jacMulGo A N 2000 (q / 2) TQ none with
          | none => rw [hQ1] at hchk; exact absurd hchk Bool.false_ne_true
          | some T1 =>
            rw [hQ1] at hchk
            dsimp only at hchk
            simp only [Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨hXeq, hYeq⟩, hinv⟩
            exact ecpp_prime (hprev qIdx hqi) hN5 hN2 hN3 hq3 hqOdd hqBound hcurve hm1
              hQ hQ1 hXeq hYeq hinv
      · rw [decide_eq_false hcond] at hchk; simp at hchk
    · rw [decide_eq_false hqi] at hchk; simp at hchk

private def checkRange (cs : List (List Cert)) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k + 1 => checkCert cs i (getCert cs i) && checkRange cs (i + 1) k

private lemma checkRange_sound (cs : List (List Cert)) :
    ∀ (k i : ℕ), checkRange cs i k = true →
      ∀ j, i ≤ j → j < i + k → checkCert cs j (getCert cs j) = true := by
  intro k
  induction k with
  | zero => intro i _ j h1 h2; omega
  | succ k ih =>
    intro i h j h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (i + 1) h.2 j hlt (by omega)

private lemma all_primes_of_checks (cs : List (List Cert)) (n : ℕ)
    (h : ∀ j < n, checkCert cs j (getCert cs j) = true) :
    ∀ j < n, Nat.Prime (getVal cs j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjn
    exact checkCert_sound cs j (getCert cs j) (fun i hij => ih i hij (lt_trans hij hjn))
      (h j hjn)

/- -- Part 6: Target verifier for `m ∈ [30, 330]` -/

private def checkTargets (cs : List (List Cert)) (nCerts : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (m, n, idx) :: rest =>
    decide (1 ≤ n ∧ idx < nCerts) &&
    (fibAux (m + n) 0 1 - fibAux n 0 1 == getVal cs idx) &&
    checkTargets cs nCerts rest

private lemma checkTargets_sound (cs : List (List Cert)) (nCerts : ℕ)
    (hP : ∀ j < nCerts, Nat.Prime (getVal cs j)) :
    ∀ (ts : List (ℕ × ℕ × ℕ)), checkTargets cs nCerts ts = true →
      ∀ m n idx, (m, n, idx) ∈ ts → 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ hm; simp at hm
  | cons t rest ih =>
    rcases t with ⟨m0, n0, idx0⟩
    intro h m n idx hm
    simp only [checkTargets, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · injection heq with hm0 h2
      injection h2 with hn0 hidx0
      subst hm0; subst hn0; subst hidx0
      refine ⟨h.1.1.1, ?_⟩
      rw [← fibAux_zero (m + n), ← fibAux_zero n, h.1.2]
      exact hP idx h.1.1.2
    · exact ih h.2 m n idx hrest

private def hasTarget (ts : List (ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  ts.any (fun t => t.1 == m)

private def checkAllAdmissible (ts : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | m, k + 1 =>
    (if m % 2 != 0 && m % 3 != 0 then hasTarget ts m else true) &&
    checkAllAdmissible ts (m + 1) k

private lemma checkAllAdmissible_sound (ts : List (ℕ × ℕ × ℕ)) :
    ∀ (k m0 : ℕ), checkAllAdmissible ts m0 k = true →
      ∀ m, m0 ≤ m → m < m0 + k → ¬ 2 ∣ m → ¬ 3 ∣ m →
        ∃ n idx, (m, n, idx) ∈ ts := by
  intro k
  induction k with
  | zero => intro m0 _ m h1 h2 _ _; omega
  | succ k ih =>
    intro m0 h m h1 h2 hd2 hd3
    simp only [checkAllAdmissible, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · have hm2 : m0 % 2 ≠ 0 := fun h0 => hd2 (Nat.dvd_of_mod_eq_zero h0)
      have hm3 : m0 % 3 ≠ 0 := fun h0 => hd3 (Nat.dvd_of_mod_eq_zero h0)
      have hcond : (m0 % 2 != 0) = true ∧ (m0 % 3 != 0) = true := by
        rw [bne_iff_ne, bne_iff_ne]
        exact ⟨hm2, hm3⟩
      have hhas : hasTarget ts m0 = true := by
        have h1' := h.1
        rw [if_pos hcond] at h1'
        exact h1'
      simp only [hasTarget, List.any_eq_true, beq_iff_eq] at hhas
      rcases hhas with ⟨⟨m', n, idx⟩, hmem, hm'⟩
      dsimp only at hm'
      subst hm'
      exact ⟨n, idx, hmem⟩
    · exact ih (m0 + 1) h.2 m hlt (by omega) hd2 hd3


/- Certified DAG table and kernel verification -/

private def certC0 : List Cert := [
  .small 2,
  .small 199,
  .small 3,
  .small 43,
  .pock 22963 258 89 15417 [(0, 1, 2), (2, 1, 3), (3, 1, 2)],
  .small 7,
  .small 19,
  .small 139,
  .pock 43148659 110922 389 40438933 [(0, 1, 2), (2, 1, 2), (5, 1, 3), (6, 1, 2), (7, 1, 2)],
  .pock 262668834801651866405177 1577389669334264 166521209 158252788997132779949324 [(0, 3, 3), (1, 1, 2), (4, 1, 2), (8, 1, 2)],
  .ecpp 14358496255593685198856703513047459 841335484039757121678009583614523 5907946063917571228522913949168517 1 5614422797465778065714983391655337 54663874633 9 13562824914028285713630325884175125,
  .ecpp 40520039625054800321201285571342567861575789166949 2866316617498954867910983741575747200645623094883 3821755489998606490547978322100996267527497459844 2 2112804481807774120688000824913597183603803091277 2822025294554733 10 29447034351220517080085804756221539907861227383035,
  .ecpp 27158506638004161847771165934536482854882033914822650780457 0 1 1 550106939718200729449195039646385492531914274302419067785 670248768 11 12429607189435082561279021372108711241376405713546253723385,
  .ecpp 15081757395525810379937340630186225597713909340371535071294763708617 5904604665969350278718660519892696886062495456297252729981493026875 11809209331938700557437321039785393772124990912594505459962986053750 1 10037913764479713767487748696128394051053218515424485200089195849180 555323516 12 12936215598545710085062262231015875212535106806274009922029805116941,
  .ecpp 1009964413952523587800059581873569146754999760008262717069143738049009152179361 549725044387954520081133940138941485475484070798079349868605796431594712367631 51116452917162430969549432460836855930863066878128352538579458178444797015784 1 930615976624342385808249980848414182315658158718806605845828297640995538706589 66965963413 13 876671789849167326636537622360895852706688829353607050828088055803144261286487,
  .ecpp 47868906083755836949416643615929705450367777110528465370349242201151397976612224216933568399163 18395715174762430394681908087221329486614385121421097143482906455138188266472250974385903405897 8571318205097961543103662910985204165363254458385307734527461206467118363092259893536681741475 2 46351186583547696152576411394897100212851054098291470403969177238130850208492944780708016883864 47396626477580089 14 26896776444260869344314172895489654445142090564192536551166612791646379272851090103973765817144,
  .ecpp 1372663405162659898240168058498451669833698506293077109588696521876720693143730570161753448935201323140374139 379583789837576966503485247976798805686378517965395541706579943436485119461581990419513068892074767371553943 963666188170989254751369683468548964193070859384886425471672098540887056996686177279935241501166797542196637 6 468879335164502509895718421025934012854708481349444298546414459574789915819645695897078564717008474238420467 28675470518606 15 1048644390947874589190000218959431532444761278117767165157459095851497756940203747910495287738076745135892101,
  .ecpp 3206362566281301118819796980708220468785727873685059432185530027885346356312403158649409990796175795108304191062900236047011181 27429598826174808581886100822624654335698755406040299807451692021730756626428812807150354376556283129291956927929390171680587 1105360320528666784382447127999573028709507631769740210471778931990756460939372803292670469434133642541824006258205932244577843 1 2040211114867762321729345102082508516789496166650719344365248596361802112861323443171614376499132768035002862478422017309517760 2335869488632101200 16 3114378099893903822779101750773017042717249580398348387703098487163152887545397301556009644111353811740561892919520094933648088,
  .small 13,
  .small 179,
  .pock 13963 13962 1 11103 [(0, 1, 2), (2, 1, 2), (18, 1, 3), (19, 1, 2)],
  .small 5,
  .small 293,
  .small 11,
  .pock 12541 660 19 2490 [(0, 2, 2), (2, 1, 2), (21, 1, 3), (23, 1, 2)],
  .small 17,
  .pock 21013 204 103 1696 [(0, 2, 2), (2, 1, 2), (25, 1, 2)],
  .pock 98584170541 1260780 78193 95847884756 [(0, 2, 2), (2, 1, 2), (21, 1, 2), (26, 1, 2)],
  .pock 724497632494243067 724497632494243066 1 78674055589921804 [(0, 1, 2), (22, 1, 3), (24, 1, 2), (27, 1, 2)],
  .pock 16105582370347023379411 16105582370347023379410 1 9231721072107613401774 [(0, 1, 2), (2, 2, 2), (21, 1, 2), (18, 1, 2), (6, 1, 2), (28, 1, 2)],
  .ecpp 11521876643618941043055479660022511 6058643160960523387525161014926022 595409678302105731994842369829533 1 4253656126838133383329352029856631 715396461840 29 4325620265283582799437066002802222,
  .pock 18340315847533045211396937524189952604603 18340315847533045211396937524189952604602 1 9632285231152373786837371511602612073220 [(0, 1, 2), (2, 1, 2), (6, 1, 2), (20, 1, 2), (30, 1, 2)],
  .ecpp 1863778287335362391318074440031816398338244615667112005570351 1002961994518109237782501317433845051361345344193372537126048 142145701700856084246928194835873704384446072719633068681745 1 461179555899979783221574672518225818144136330582641945102795 101621929678275366090 31 1390827878234048658260921324694520378776147692985287260655555,
  .ecpp 15724936373306738850502209021801200707269409950591555632673123507524772059 2367846841621278161563185605629503844237507317647412959946423493421617267 12061855476618678008043596418287136367671278178825979061746364667297592884 2 8091870728394377608510497352745457293415600093334867266755776884712662811 8437128214316 32 7969535081382765165204003804210600345579054137756068492635428952154480452,
  .ecpp 700255371043198036921047182849392835926327328594472705408345558339441953440388508177419 209225971687916999864685724194785096764540874660115896386070948044262668341782485558309 606320895154076691190488604696118621793912135503059067862944337589136414521447329157152 1 77938438141027767953975379402467891898593251520928257200017245861748244940643911063437 44531523334612 33 41528536964250458785613362506824581366257762008876968397398699426110900878363683104502,
  .ecpp 7802663758566420990668464504153121842242657360543059528243645869205467368332758583276692348985352103 745707266527441607109391852926667933392336913459894204935890023961020106661132937348468425214744053 497138177684961071406261235284445288928224608973262803290593349307346737774088624898978950143162702 3 3347483687784893555191669661964353035633476939494559388527304898495111630402216434441587834761672489 11142597516878 34 453126056865304572397149995034941292519232956803797346425705071576651443108562819899447684181892661,
  .ecpp 1988985378357115263924628289781290954621742500244457316167717001075041157130362071600745777739924380841890314140418351 910958979621129108643475076214531086341062129621100420136717555527572049992702240422975095416116741533384610466202495 1933296238652162915045402243997214693975203086577038490869623037735075471415376208015813915437360748250183283071080564 1 252309601737221444368885788815128044060900991943309085124275805512582359383797052496670342183279110299345564921795829 254911071385517505 35 1822106484913062035374787007599317849334281251638017678881858327988377039818336823250716476241189750567947125216817476,
  .ecpp 1850396003878206249719555080065002137093080148206633914664051493415880243337596355911646096379465653835441445937136751012093383 1397443799562082907219049108905518497717350749133417973369483245070065124269968970647237400096968530078164190891253469258548610 1548427867667457354719217765958679710842593882157823287134339327852003497292511432402040298857800904663923275906547896509730201 4 1180064672035538968518049496907406591918621377930998263160176433999388631727014858117663687552942487243062385612850908597772447 930321572 36 463869402024814287344426990002737974149085424807530224542358861662883733800304718052777510541280446945601411515966492147552048,
  .ecpp 1694802834386127890852380744721626517145325826476519973609678703334328215484091928667699955224805539437654903784706703098719178886114976167 802267758929308048803058638090910095319508450222366950500124205392554024612720808140792203730854841424384295845966032368647203526069814817 534845172619538699202039092060606730213005633481577967000082803595036016408480538760528135820569894282922863897310688245764802350713209878 2 1246893161266733177506303882706403017297766230012728208411685445732892144724838206353527434616173413668607723000816197952162710393330532357 915913583273 37 747226808812621398807921183088923145605940416944136412290244982443272052544695157944823892788908770888824308706939551332838553727418152164,
  .ecpp 17820838603259298589078480048809996414450646975601342844834653111855944525741485113657737610804234486626928318108986249958727045817662701390366798149891 5205080202124521553021570762442258813014723834238047815034403157641238505178565100961620099722463777119410651678854404543649135162219997630159204472618 3470053468083014368681047174961505875343149222825365210022935438427492336785710067307746733148309184746273767785902936362432756774813331753439469648412 1 10455127314385050705912665484353494812981027414498411919199303411912215574336405464311949066244729441493533512624096566544387143010065388133403497375104 10514992211300 38 10439295689297686042752627158854903527288053227112215294956110730597229728296907849256661115981329244045808603711236103472086114966527786709071676984416,
  .ecpp 369958028708204161301793386280226941440921235831821797999548915560717228504562584648641190550554754909195497795203532390064438426035914290186532064068084764556445487472620661 86523596866412040831503314079408718958923870539229880211130513899935630848787233249144835795319596197021195570827327020693235433493342940767464621588398159111887050894401475 57682397910941360554335542719605812639282580359486586807420342599957087232524822166096557196879730798014130380551551347128823622328895293844976414392265439407924700596267650 1 177442790147326430982064333320489116731673139046343000588901351524009947965052550634334827550056985850845433158689624047367233923229450069503075247826354420418477638514821429 20759855186643214118021 39 318529715967836845838405050840151997231642893473562478943311401204321913613433193187906177942698049201539754266574067678130247070024439550962179124624940569910059239853417217,
  .ecpp 24102245710859920684503285758169769604808048027255331491517761904539948255929878516561791433642280653831416486451670261217356410902793617489570013528764783433737646753813990656798489381715112839 5923281987844553358523533447335375124706004912440805377164204613236477082533087816393412602791071204814529377319859748462923561960161910784598775477201086312853268150878502055892432382634088718 20017018465802982695351212803670096486342701959797424579121311011850950225641977555303469357622234572430630575847686673120186648575303685516112526003977246497727276603128328475127281176232801038 2 4656080118099056481636812582933454535931304052292404138404206977777806391402148789484695982848612814185971134768326365289493904818894494193448826726151889412205804630271646355299320376118127186 65148594814981051671 40 18276375435713637822875085607179726493490605243215967551899137548694911762667006976565915857241719990621212074412651251263625406438821873895989581316555492430136460973396610607034901714810267172,
  .small 83,
  .small 197,
  .small 523,
  .small 787,
  .small 37,
  .pock 25087 222 113 7202 [(0, 1, 3), (2, 1, 2), (46, 1, 2)],
  .small 823,
  .pock 27983 27982 1 25674 [(0, 1, 5), (25, 1, 2), (48, 1, 2)]
]

private def certC1 : List Cert := [
  .pock 71074086654869239466894476246511 3984590449564538590 17837237616889 56800475545531489326237565516898 [(0, 1, 7), (21, 1, 2), (5, 1, 2), (43, 1, 2), (44, 1, 2), (45, 1, 2), (47, 1, 2), (49, 1, 2)],
  .ecpp 4624128008352980597161102304826942442464173 1052821022435061802041519816695227636003062 1403761363246749069388693088926970181337416 1 1855551219527766051635361398192689787372118 65060674375 50 793403464275670442481315031877433130611065,
  .pock 3838026246932973895643714913006362227245263591 3838026246932973895643714913006362227245263590 1 546402716608891037098596854484206971175305004 [(0, 1, 7), (21, 1, 2), (42, 1, 2), (51, 1, 2)],
  .ecpp 24149356154788209543227544256553830176884521831723912128019 21760971784706433534137697252007141424578608247516522014547 22557099908067025537167646253522704342013912775585652052371 4 11828975597034267761466686585871827095047711707965081340078 6292128974909 52 20495338328892097872970193142159576063207025468672402748607,
  .ecpp 4731545019714213948194481810143054715343145316065431504462252003530901 2943012399360991349218163027992041532220707936695853496788357023437418 1962008266240660899478775351994694354813805291130568997858904682291612 3 4559020719385325858635370660636118118202249363753293710357876238703143 195928412724 53 813358962503721484874761498436780211901132288930100084197380050091301,
  .ecpp 139779071825445910972473035974998499112912960021926275736845257852496644134160802271 62920078190412339534176023170881446233854348499586421239023318483668691279878542300 88539742735423530013608360772253797193540552340366372738297298273278008897972628957 1 121765452810118894939474260402078976572278923698775826407269257904160466393387632081 29541951147680 54 52860962960307872078926836282530066005848163727068453167232078173142000479516142094,
  .ecpp 166135971269358529373723738553653532713514712581282812199222188809608927700100149127487784825846643 29817951565668359213977013427286931884992068897454734361003565336893972144762601729175166267674497 130635948556684592391800501320626976399004520985825031040150502764335266563241833904441967395680760 2 33264964781673975084015141550000221816515170946634108823535077812338933294784518741576721467653354 1188561127926409 55 129772059673068212817138567409902056352681222404984140524761237468836206632720238544231513672987841,
  .ecpp 24223405268052415056560029389092669786429926759488041056658256392184216331185575975738692337335373639766312751 15536062438632972415137123356424031971500266218983131353508203511674383336537958987357671123392338467210784275 2282906536404509924571405774585131385523535226159407216786050210388183447296780666325549969816434431551751933 2 13918332635106878068533040507195893371412740850984812617473359400691757208362431286314404481395133029874239574 145804698904 56 292271510564997676582152453938691782256290451576002666208442338457137081012588234642165532381532115453005235,
  .ecpp 467801993911057346969253632393329698441821925792111695787002567703451051366070501328491274595056618857944369357635768063459889 390289474074549682448020521803555606270131269847970630306679442469761218377236860213671540403292782721845533808032872532704957 106076901340688245870165782974383934973932198052786723545494649946231830751513509459332515033492050222816470126155588919936873 1 294009701818436956295857206674185094866089312912038238154571936269537590257657346650369865455345717335939538888037695411498042 19311983130960888 57 398505377315274843090440788125494095509546663929557911599857375722229477900250477037624279925333726381956157039098764349266455,
  .small 863,
  .pock 31069 31068 1 1801 [(0, 2, 2), (2, 2, 2), (59, 1, 2)],
  .small 31,
  .small 719,
  .pock 267469 267468 1 78674 [(0, 2, 2), (2, 1, 2), (61, 1, 2), (62, 1, 2)],
  .pock 192961 576 335 120517 [(0, 6, 7), (2, 2, 3)],
  .pock 13893193 13893192 1 8985536 [(0, 3, 5), (2, 2, 2), (64, 1, 2)],
  .pock 28469713333141347415904623672733 461809421945138692 61648186416871 4069337999891255071403490607590 [(0, 2, 2), (60, 1, 2), (63, 1, 2), (65, 1, 2)],
  .ecpp 934183069689808661676094292863567971555957691698259 97197046749510873392050570007008576711004661664201 376192387729610136153398477625861708325989005008887 3 656785426658198733642225085416302457427731640129384 32813223609186616509 66 607362599854318584694552053836994720902450804767842,
  .ecpp 1544414936186975747604210204928254449134226402097644920447677299411 989325361559055208024249698937255711490825823416064736425164330984 804295503349748361497596196940256132276358963855538008417660008175 1 1254494909210862124166460910426930665521971670836157517154396392671 1653225140014357 67 674587583514546631026887559480566222140574563256528278886632344384,
  .ecpp 15249886978931842957476579634861752539849597556366370431207320251774153189515390151 8871547361396141491027262116807971521112696999417555743785350594659637923422645629 5914364907597427660684841411205314347408464666278370495856900396439758615615097086 2 13492484888027001133342101840439424110752539190258837571974703367047003909954362536 9874216197741825 68 1171193085016462205675783156517758441178494845317988624765338780891864074524258326,
  .ecpp 58862946015416301747026825317522119034248266775780326163274658457903023346813034419910274569 0 11 1 20166642862167999702661132855695201361752669281802704956094645236156640742535219707692019180 3859893919 69 8464974210393444245849381946248193168120828257060846810664854889284174114500600064681968337,
  .ecpp 31558808719548843572638818168880714484860192530817264878702887601776195362797422089296877100333376053 5 0 1 22089557845404583282849929059102163035718515282028200528231407382971941645507113344448089603349187330 536140490 70 11043646465126332630507180859217581653585584163882356899695104868138067157392003881834674772660907006,
  .ecpp 4654683669341605951078583513940491481410644317152775761745276688300776490663436515202375659498594788927012186547 191843395328707551521754348178596619143977978152994508376568572082450510049295194508259869490050921885249348316 1807352416885478719055200302218292652662185409921584598417183658876859510286872431078471712486266158822669859937 2 4211034815163513113773380754577522293496008302835896467823543501254999535414883390419468705718063629246147188932 147492375606 71 2786499587565480509769926463358619387494330135795525542314152170033874887362789159361256261507175208604875097823,
  .small 5861,
  .small 1031,
  .small 23,
  .small 7559,
  .small 457,
  .pock 16453 16452 1 2683 [(0, 2, 2), (2, 2, 2), (77, 1, 2)],
  .pock 3850003 3850002 1 1775962 [(0, 1, 2), (2, 2, 2), (18, 1, 2), (78, 1, 2)],
  .pock 27027021061 27027021060 1 14459054910 [(0, 2, 2), (2, 3, 2), (21, 1, 2), (18, 1, 2), (79, 1, 2)],
  .pock 1783783390027 1783783390026 1 123724511844 [(0, 1, 2), (2, 1, 2), (23, 1, 2), (80, 1, 2)],
  .pock 50239963072067710519 50239963072067710518 1 9846421478013100973 [(0, 1, 3), (2, 4, 2), (75, 1, 2), (76, 1, 2), (81, 1, 2)],
  .pock 19683012732374687627133821 19683012732374687627133820 1 7593864203007655082333648 [(0, 2, 2), (21, 1, 2), (6, 1, 2), (74, 1, 2), (82, 1, 2)],
  .pock 3230139853484545237113677096669 3230139853484545237113677096668 1 3079349548479965008950424657181 [(0, 2, 2), (5, 1, 2), (73, 1, 2), (83, 1, 2)],
  .ecpp 30332108768143007155253179272319821515147 21503913224149475387138105152035722194863 14335942149432983591425403434690481463242 2 6469474664911318752026883875727375491304 9390339163 84 7877660348515737058988191677308924542977,
  .ecpp 1367577814029445551539211918122281406473353151621949 280884722625843766626507357697732798077067816730819 643115753093711028264075544505915667542496261694529 1 1066899355405404369848864961119878016491940561071968 45086803047 85 612297183310982722419744986617041909916536482186278,
  .ecpp 69362907070206748494476200566565775354902428015845969798000696945226974501 63160206781542319569280812815208347606307839436829914995996503868512585605 14850701971849677597898216520378688120174691233260583529994641546123139639 3 23605486619183936444042852121317093736616260516420936881393715420107543107 50719532269856846254000 86 47110909952304698114364385077518249752654295038969779297278273960293018029,
  .small 2837,
  .pock 22697 22696 1 17045 [(0, 3, 3), (88, 1, 2)],
  .pock 3404551 3404550 1 1686749 [(0, 1, 3), (2, 1, 2), (21, 2, 2), (89, 1, 2)],
  .pock 973295946345188701 39833246700 24434261 584119891726172138 [(0, 2, 2), (2, 2, 3), (21, 2, 2), (18, 1, 2), (90, 1, 2)],
  .ecpp 1207505097540567947319633696721 0 2 1 1168459138933763141323016875172 1240635083373 91 606940240357657567563522530627,
  .pock 57960244681947261471342417442609 57960244681947261471342417442608 1 12209423777006282052771775444393 [(0, 4, 7), (2, 1, 3), (92, 1, 2)],
  .ecpp 2031520064614287898415954954776291154149966031723 196508154098020556804062470716728271827422889526 808178790936776337341359965403249232601603936925 1 37284549806748822355135958102184218273512223633 35050232720067184 93 1382182651561220099363614793485469900183419475516,
  .ecpp 12956956254496485619675331557008612130986850683113560851328510601 2897847974325035631393341451663290062166488486786810676318264510 6250884067715518960820671486778397418439942552229060734655013207 1 9879572700073912889218022677703880895235273793217189297726813557 6377961251865136 94 3581617446189941891940750414197544104546199275687392789386479081,
  .ecpp 79757008057644623350300078764807923712509139103039448418553259155159833055572871 20381806778403113823173359020217648755024228910102925822669371359425879122341307 40763613556806227646346718040435297510048457820205851645338742718851758244682614 5 20127373403795189525800773007316268210177459998652285339739097772397543283072049 6155535797997801 95 20427614142317478654063647804876934393475558217104904174757304437283034501384834,
  .small 41,
  .small 61,
  .pock 15107 182 83 10975 [(0, 1, 2), (5, 1, 2), (18, 1, 2)]
]

private def certC2 : List Cert := [
  .small 281,
  .small 577,
  .pock 415013 1196 347 378804 [(0, 2, 2), (18, 1, 2), (75, 1, 3)],
  .pock 43161353 43161352 1 36980369 [(0, 3, 3), (18, 1, 2), (102, 1, 2)],
  .pock 100761991355327 100761991355326 1 2685514902217 [(0, 1, 5), (5, 1, 3), (25, 2, 2), (101, 1, 2), (103, 1, 2)],
  .ecpp 2314883697524070516506285941 1773115032114180442287845046 1182076688076120294858563364 1 1731748340280087792430185565 22973778767043 104 1897755198882077339015046512,
  .pock 52038585520341105211061307953681 52038585520341105211061307953680 1 48349519528916162033961210742774 [(0, 4, 3), (21, 1, 2), (100, 1, 2), (105, 1, 2)],
  .ecpp 1872841631662746566109186140330846784276633998263169 1051084589198480215673522833859148705461376223515040 76442515578071288412619842462483542215372816255637 1 524019332633213231587844352514581177207776964463464 35989479977903718528 106 476265373850554243416733946700792830017218956761482,
  .pock 141521678684704620095805798059934468055075683278431993803167 141521678684704620095805798059934468055075683278431993803166 1 113559266859162779426546587059255971909576851728139540512607 [(0, 1, 5), (97, 1, 2), (98, 1, 2), (99, 1, 2), (107, 1, 2)],
  .ecpp 305465097662819335864598338812818574699542840447167172482708801912568941 217380390981996602917071975144951479797042956890655366313217932793364478 188018822088389025267896520588995781496209662371818097590054309753629657 2 194215887888485313448884538064978177854674157456715627082806488485851228 2158433255610 108 149427130486117259778365201024260988847195860530721429725132347524589695,
  .ecpp 81697653146783494798402548852031021834885300421112262318125235085762930718895263241 2 0 1 6377465081509072692961460363342191572905509761637479718932459557018287994741029951 267453315524 109 42728835617466945633083161397463549686317161880851803742399569533042863360385309482,
  .ecpp 2126605711655195304383528862872912932309656215016543260689045000077158651723046942254940669457 184342335838980831086730587688826651929488628382272510312335861676405246163025118759800613754 831763461111052322185663346083522078722877823927029427104572241143323048016365726591513965655 1 1303617919307246032907091323378388604405216201781860180294793171771676199167895417978112850406 26030193399 110 2122853969760347611678008323918249407245119978134908453485874901375291878459215476202584625043,
  .ecpp 490081649314009182763491583663654630828607128888803310273593612774292317147035798374123807071751586056281184063 341705703782613277897699265030954920315557890797034887483417977909938904498655225964073101927053753874147047807 391164352293078579519630037908521490486574303494291028413476522864723375381448750100756670308619697934858426559 1 9169455566640909707405314614486374597717696203325208808546533165590670251843210080884343689978437162168243581 230452521888773284 111 387136110961960869085006224708676083741915553760238281557852546905685512866121589747081632299143366929221487234,
  .ecpp 4004211132877159169999433154092803693975668344911345639252315102063196757769440310078843249342432716514458464055617447556200421 3473229610149217603829404823730473267413336592775205218570011695129180969920069525062696508005948542354473498604633694664918046 3296235769239903748439395380276363125225892675396491745009243892817842373970279263390647594227120484301145176787639110367823921 1 3858547337094229323768346909854749248122324573772046845347134405957699418188729809947067841047979826794705272423381668455630040 8170497994532229 112 2508493576336619327093750690572886408103238905973039163170585168369681650567499825885984779408871243846718812494458012545735819,
  .ecpp 881663400978390714350681923178167921980923279923050390610123158690139836616783429799366131138751298148845913796816146705154916038914425895369 294326172342330354401476702982768345982228398546174728026642868364695663771808668351623677723858256881360135598933203866387274196792997050731 688952928879771408359692616576688000568136122800197354511842436857535139965291184912963418077041720215231138064149917178248484044957935213079 1 778877634173529536385498383507078410699399529129029182834542742851213807252193745375161956084279735775461052732471085844205684299964869068931 220184044177732 113 708374480845969700131925750559331245475621012583659209491330986085824783789773756296332369563296404622359269572831793232803145757528831590369,
  .ecpp 261880723375469663500180678755189410933442117042048081437253450256876276884146783202981400851812785563443002909438947454181176991144411839808688020750583449 5327354303687090285856078628113794544366947026073017435363374626207374599873099075936213006272170877397080409412897480007585244318830089110315636677072885 10654708607374180571712157256227589088733894052146034870726749252414749199746198151872426012544341754794160818825794960015170488637660178220631273354145770 1 191890264366489534755663952491410080919067398423375883360668921985105563323183358221709901896456597859667029315056042701240180352003958823494280409939210025 297030276049633 114 254904105424150473667328368396869984983936584019133079839788656828353648364188049204751660744116838858152662910140173840606908344424154171551662759366152660,
  .ecpp 191784979453113629880043502108472093135882150839500749149980926015997123632404107675458652631244208154060443887629894644683206996095069473267701901361791935669022809819 145650299017373583983044124125424002256648014622590870634382811294248871862218705049722790906832281465490516235969775714213478186362579435476501776963120231869155019493 97100199344915722655362749416949334837765343081727247089588540862832581241479136699815193937888187643660344157313183809475652124241719623651001184642080154579436679662 2 143017329709042775572502110843926984593003866397857402250772856970666261152032847345151623669278034263494792472860706525978298027542386912683995064996555903347296780030 732337137996 115 130329774221655207241560405111688031886927387510569567874625742634532185794793965127542022291231085163388785921266527685166387809584673824539821754547697270383451921516,
  .ecpp 29495924660760642489647013020148855916737375061568504064137515306653075806828538089415513658645172701040193434366981694775393095182713285547677510323588732878182789203308333488213339 26816144546016675672774835238999638989641841733528068411896208620059703815657559149210249869222487383250836727088144564372526158228801756941952454905922812379719696270126002241005386 6258934733928258407386100631850662736118413916468920485057429520093195947381540776198152833651477143294255535083877724387975115789022390374925762884308350294776805823526336166460509 1 7816901948209933184117114512845238838550206003164907893078683773373245760062847594026269841870491259270485228499963449533886297563887590298907765864530897577908716894341921452661096 153796844491524 116 28622099166047517221022755380227228599980706713712043516652720427481454894090640364613214128712837800810475696357692371394237788417965143371572220300024817201968245581251014229493604,
  .small 379,
  .pock 2816281063 139482 20191 334354366 [(0, 1, 3), (2, 5, 3), (5, 1, 2), (97, 1, 2)],
  .pock 33795372757 33795372756 1 27850340632 [(0, 2, 2), (2, 1, 3), (119, 1, 2)],
  .pock 674031676770495473 674031676770495472 1 586696674051348550 [(0, 4, 3), (23, 1, 3), (18, 1, 2), (75, 1, 2), (118, 1, 2), (120, 1, 2)],
  .ecpp 9160149843877096545288311369927 1430628947298959352704327222695 7822146438955563357443861198959 2 2197671110965519376009317113955 13590088061983 121 5274116044590459243319612815558,
  .ecpp 21800433125608570130727621995471487164564640343 11508895442513758256987986975438391106624226755 7672596961675838837991991316958927404416151170 1 17974907407807193643604978312817236367172829824 2379921016268156 122 2310828735078001475668005821140882914403751832,
  .ecpp 822732456962729987309567239350228359406693925853422594832968573 87005102127784061737746442751322850623713457836076229880295375 58003401418522707825164295167548567082475638557384153253530250 1 220162324731572966737481934154369558575738660097735481917129822 37739271152199321 123 224459589211998016653691122223657818857006642943999917205430886,
  .ecpp 1129313777330612672327565554414404060751895995627544862688111132154489057607 162878494683581554695207516541391245654555158934038927479704115674716563915 325756989367163109390415033082782491309110317868077854959408231349433127830 1 17136666624227328057320508950368607164244448570511220126453277385416887710 1372637930804 124 798837874227013829320169825302931618708082791803055526883711407811594780193,
  .ecpp 30733003883898893479710702850249523131206122421290551044197350114785730580342071395316403 8267357769937714035477732930476479906640243458358861684403965527954056179507223884120190 11023143693250285380636977240635306542186991277811815579205287370605408239342965178826920 2 6391171918911580949846556162665924471688743368224373421634458279590860198819908479129749 27213874921940 125 26327373304992012421150067489265470705702052595692087763124535566092686832828179280039801,
  .ecpp 1353115517301658525483775112229449649337318406917342546403694263004444190708865462183678369090349662951671 1007336869149564593406937671755384697847908365782294209035891259993099751150955543038814279197501137277348 190520331692439684286458760760296425499177683926231154155178336619651536341574326902205405953839764122054 1 911065478579621203185129920088719778538994711731383391457756985416614242584516503394577523544181514211295 44028091832915803 126 208010836642608548882910275839223075760152303087874482459182270807233166088679573687150608407921071481086,
  .ecpp 19942542987444745970947248655584443918234851978353483887552744922443908897002668599437623012959749811382440045439068223 19922081876287648761682761006146243637621257025303313142714337131615692101528799750354082564168584778024200415328025204 13226824954439506616416540272262295010111251475401753442240470645535216613088882902679947179335949763060827929922568752 4 8845330109139514728406573442518746913317881301851571250765920013108731493526854409629448716033997694370471055159790345 14738241290155 127 1376300109819665279813136324492994754263015768900205569126566012542989386765117918576145796984644375111150341342971948,
  .ecpp 150630789224125052274565479647241274612622184456338070874396423364572570502213770362012813651863334080046399414699938783208453779 99805852205365825903736165583762042271414602922988309130520050581077851533539863843538247994169925721718702042219425034542397007 82864206532446083780126394229268964824345409078538388549227926319912945210648561670713392774938789602276136251392587118320378083 2 149247982974828867417156236834445982555985987852464840952685345555111775322762290424192023610247733827987381897734724682342099094 7553238788 128 57523839591410967102306473922264201579264770862501820007280865496623355072049036374043312267811361297570293399924430492284031335,
  .small 97,
  .small 2683,
  .pock 49957 276 181 30620 [(0, 2, 2), (2, 1, 5), (75, 1, 2)],
  .pock 12223952855646760035089 208021747312 58762860199 6139663189746485414762 [(0, 4, 3), (130, 1, 2), (131, 1, 2), (132, 1, 2)],
  .ecpp 101576287550791836744151161287552809 14 0 1 92508305397086426023573700757179568 8309610544994 133 3311725299811562865429941816326092,
  .ecpp 50184387854536055334981353850933632735742755705533 0 6 2 37972796192515599965142154781556608086629701301118 494056133223436 134 33686922843728683978822594347379599120786069540026,
  .ecpp 5586471007709120811538299186683395474698305713151766238934605472269 974263960528121254702412103057957652359259252386393370055385740978 3161175616607201943449315866305075361378447574232446573052049478727 1 4290572977220805121954779601816694913218549773425499003357658042443 111318903080017785 135 3013173282515431296058764390041094614208531409688766005633274894671,
  .ecpp 50277092457380697022216366067319090878795970470009576712280008298384351269737 4183675899716066128108450793846890731041756268237421057974362870705536668425 19548148085604276426144422551670957446959827668828139609409578013265141535529 3 43466866346923434127008372778210507348680550935286969674415896218492064622721 8999794752 136 9193520589431585085352632245107219143110713826164164273602961053495921912348,
  .ecpp 1502177430354098988746075193250556979878698872951196992044038569921771026985481950296340197 531694077637292749996153447383021372965967597140885596440531955757560458034947086227304604 708925436849723666661537929844028497287956796187847461920709274343413944046596114969739472 1 566949651497884632517844318847436259291166230484522496793654548995101970715590256795142720 29877969407787 137 157298100220731089916407122230474322925787755647331285060467863333181822761109489072466916,
  .ecpp 65824900466094493219922256050198036374780094496107241457898172602361771383130643075601161933022230078856009 38567206608487768486055265263562684745567823152116322996719744300417422643422636819356713860861840034988581 11309512750881043752188274476927333116355551808125404535541315998473073903714630563112265788701449991121153 2 8369294296854086221559789455253820682439924124790815787719752501462177182375590431377753512908242939567200 43819657475866880 138 5418231809837178335700374173433162899352611497624115533341128190669725153514589793367866709481662714994090,
  .ecpp 5508001072306380838624522839486964718570638839911550930467270644543075397423128974092358683622776649219977981930493977696043484369 1173476539538842147704142374879469932081688811272909607159625457182067954804458890700264007416104763600209876704464801716838318833 4454318407896815324219110142910956433768218434122973691751264067816762234818391909861748460692587608546791905756639186275254535468 1 4488860035106901403450322452640391716061869484120493306527204308303564641171588976046106868378450962188513916373055481960434741238 83676557553527588364364 139 1519960357204041028874803747391238357419138890695307122535623554717295734601738431436312264530750896089707848381127821942810373655,
  .ecpp 3573738143885559459576277059838545923766193315082427297305196759414595291128193052501558851369267099379703051960442161661029952926157275146653 387459546730746119162263627093917541341551521743747841385909897810052512653793169620170130936349598703468568306482305904346958960030468358786 2640798460410870385825693791288308976738496557884116759127404438149765202521324148081152654870411132055447746844616311710251274590791829003626 1 1945154694836403663359501262831082540132955566874668547609103577788679515025535944040980068021133299410121939629504343077763577318676625492419 648826697194 140 629720280672340265326117690453270848643480939807534878662878253178242439798419438503430597362702028474091227932085037814447513243179537783600,
  .small 4217,
  .small 67,
  .pock 60703 402 151 20099 [(0, 1, 3), (2, 1, 3), (143, 1, 2)],
  .small 727,
  .small 47,
  .pock 126633511 215730 587 110029632 [(0, 1, 3), (2, 3, 2), (21, 1, 2), (25, 1, 2), (146, 1, 2)],
  .pock 4287304148417 4287304148416 1 430453934676 [(0, 6, 3), (75, 2, 2), (147, 1, 2)],
  .pock 3459725828648066491 3459725828648066490 1 1837660951783886481 [(0, 1, 2), (2, 1, 2), (21, 1, 2), (46, 1, 2), (145, 1, 2), (148, 1, 2)]
]

private def certC3 : List Cert := [
  .ecpp 7988526479108203518948895747039 4112939151465732470925672157465 5404801594013222820266746687323 3 5950227597674715451194029294133 2309005648066 149 2784708885453400451112580516626,
  .pock 3668621218847587098637267007134348862113267 3668621218847587098637267007134348862113266 1 325457834352315146026070289667128773632377 [(0, 1, 2), (2, 1, 3), (18, 1, 2), (75, 1, 2), (142, 1, 2), (144, 1, 2), (150, 1, 2)],
  .ecpp 2624174545477293315354827915691860589081967462408678199 1310507683288942438337239630997621443191111448447540953 861035073261661204170098472545276817995096036910642130 4 1654919721789182218936313148444207942469027732936648528 715302667933 151 2590281218053226862588452379058810782899753483662717586,
  .ecpp 647192263258235400023602099461533558185621324532795357343381747221 301947821991665961115765747096025913347088115824875986436302433412 402597095988887948154354329461367884462784154433167981915069911216 1 245626514289838772845985662647906162211166048119274552143898986536 246626987665 152 150145298306976088248382256479747638599427591309348125245959724714,
  .ecpp 79757008057644623350300078764807923712509139103039448418553259155159833079655663 69629134018578639432801656064514854034730200804240788301911575452917314593350180 46419422679052426288534437376343236023153467202827192201274383635278209728900120 4 78528380751002286536228156039483550129100699628707577941057865248767990745659644 123235416406424 153 53414405364597270649030413865488372212467269281921622620643156458846611743678013,
  .small 1367,
  .small 3583,
  .small 4261,
  .small 8929,
  .pock 24784811 5270 4703 10128407 [(0, 1, 2), (21, 1, 3), (25, 1, 2), (61, 1, 2)],
  .pock 4510835603 4510835602 1 2607309820 [(0, 1, 2), (5, 1, 2), (18, 1, 2), (159, 1, 2)],
  .pock 52199317424546353 52199317424546352 1 26112138750306898 [(0, 4, 5), (2, 4, 2), (158, 1, 2), (160, 1, 2)],
  .ecpp 1790929167982315704223499573 1426478438367460247782218521 1547962014905745399929312205 1 1529213966973960665368186986 34309436528 161 1155721836473229477754094787,
  .pock 4709510957616975711084141772216044606559 4709510957616975711084141772216044606558 1 3168349807876978598713600027957399489990 [(0, 1, 3), (2, 2, 2), (5, 1, 2), (155, 1, 2), (156, 1, 2), (157, 1, 2), (162, 1, 2)],
  .ecpp 570810606897363631448714399080852948102596649949491 46014247349129601335736566325896746679637411808506 61352329798839468447648755101195662239516549078008 1 168347381568184177058559887527115537870793081680381 121203796325 163 279741163314283469003305553044878100950008736994553,
  .ecpp 1368815276268206543839594923194234123682889628278613455876124582057 657171638879383775183450902279371840862386808112363800142756561587 1350657943431726879348697216982403976363517624260651504012587429096 3 1152225950998336108293369824913917283568218322322238561722712320608 2398020043300160 164 349357775986147953260394406145670831934129032870144523443567821882,
  .ecpp 4385505359884337094613676616887179099596916350608621503688665726247346508439216947471 1814866522850442244514563043129392413586448099160000077248318332792327975371388396059 3629733045700884489029126086258784827172896198320000154496636665584655950742776792118 1 4179318886078475011768607959287266271030374972122260234182673556194333034806505085028 3203869386847081300 165 1895226216801452435609843857429754341386976837633720086920298358747474395430806758361,
  .ecpp 65938849882602758342540847044204311918953203708924689648585068534451718155790374310252196881393 30982627065175279041615602477407252519293675126249947331589022534139256185450612453453230032355 61965254130350558083231204954814505038587350252499894663178045068278512370901224906906460064710 1 17667697608672884330676643241020011078285701096832507393903821579577225791384860864419939450888 15035633176 166 3072454740946795655345494125921987192454687298414662260426660334456812493476581668283763663365,
  .ecpp 1111763678667790303166256550603000973614266996940298224319906003978323774884191536580482278016652549145614129 610893950734560950746843303497792296728011633371208623995222964312987126614216760214122318840867619210216354 407262633823040633831228868998528197818674422247472415996815309541991417742811173476081545893911746140144236 4 284420915956569483618069438374854089596770534586872894555756096054214741912528440454290868877546838923473160 16860525784832 167 1076614095523926472325629764986515313435801032084168903615418159826382214779261251143430946425726720731111216,
  .ecpp 11449921622079721154497199899966677907638995896622219388843656194870204440334248332032470554437233979069957495843016370279174861551 5399403756765034807705787292431200979677995762071577167063230496533116559245265981641212776489788923978557216581375214584805310723 7416243045203263589969591494943026622331662473588457907656705729312145852941593431771632035805603942342357309668588933149595160999 3 8909206724207470606245847485591329067166018356456771535603204581133841069627597512099183738549826679184720947971523442545104300365 10298880815930225427057 168 2109326429991062769141191644679891343358536405165429956543673381957560463363660187802501057219473317368561991318371059938814477440,
  .small 677,
  .pock 89659 306 293 78447 [(0, 1, 2), (2, 2, 5), (25, 1, 2)],
  .pock 1082984518941407 121398286 8920921 563092000201790 [(0, 1, 5), (170, 1, 2), (171, 1, 2)],
  .ecpp 154746572114505018759760567 45301817156428162166892909 30201211437618774777928606 2 21335860364725637366349643 142888997403 172 149241636989425450940448063,
  .ecpp 37092342672849575971520105595136824386609 9515445496991105302488666015031904780866 19030890993982210604977332030063809561732 1 2850519537524420117080736677664547677654 239697346222332 173 26797997705296391175892162911284165162479,
  .pock 1632063077605381342746884646186020273010797 1632063077605381342746884646186020273010796 1 238018702083065173293774468570839894424170 [(0, 2, 2), (23, 1, 2), (174, 1, 2)],
  .ecpp 47620008051926629325433462835515849105599996974704218759197437967 47138503376275342805931808414917060645043338946672936528721414337 31425668917516895203954538943278040430028892631115291019147609558 3 35662586579866107086525450397246592062047806416978474478878995327 29177798766084660544050 175 5423311325112037872612369518205538136406803933288122294655763128,
  .ecpp 4444705723234237498833973519982908519933430818636409166351397897095281987215631 2316441765760552849267690833732583699964697267469266676066523817073122540958447 439081552669359132636619010791937386657248671371623100157182719785580554302947 1 4133223210860955034026059617787980491179368905668528349958038668916914408708101 93336937666780 176 4288629291576551620078105489083930532245577958932172608720921901224529270060117,
  .small 3917,
  .small 1847,
  .small 3863,
  .pock 1282517 1282516 1 1097754 [(0, 2, 2), (42, 1, 2), (180, 1, 2)],
  .pock 449889468541924771 213192800910 2110247 133605220699473439 [(0, 1, 2), (2, 2, 2), (21, 1, 2), (179, 1, 2), (181, 1, 2)],
  .pock 264332557241807899201051 264332557241807899201050 1 25234915067582300677114 [(0, 1, 2), (2, 1, 5), (21, 2, 2), (178, 1, 2), (182, 1, 2)],
  .ecpp 2099715640678427359147419135637941783545664193 1366481607425643201984828326367549414688448076 355507410061955954987922816615947815203498534 4 1301186490700560081771652903765350628107414836 7943462063803345590592 183 55589079657555495595134898617094584381723652,
  .ecpp 409063311792736303833971732130153952327956393110320581323 181774508353702993074673868623097136116987794854021623935 393891880097626197939097067168834058963296125309561470172 2 22250041199095943309747240296814834187634987052076223232 194818433443 184 90027642833193067432996752008373525724027201815306706432,
  .ecpp 5644102057503976609690928690240574846500513991535624052404116712501547 1089991441815511665501475785682154821192457620509916398801341911437980 5216056627423333293795920174403256325923619488370304566671200356918338 1 5576354176526367633718267672491539695217523482374919195390757434380686 13797624706964 185 1609860539977973180348445493408152838125037694257875123447206512176914,
  .ecpp 2315700212878644019141884587055058551781936851295739770295042651311250305217884141 2272574715456091672558692717276045469215353236774256479588692420162313692255118491 1515049810304061115039128478184030312810235491182837653059128280108209128170078994 1 2148676238623798293412210538991262625022736514340058559899654224539588794707353951 410286736364 186 1776666049981970407380616422895670701785023030704365274689798631493800103386348490,
  .small 653,
  .small 3797,
  .pock 22783 22782 1 22726 [(0, 1, 3), (2, 1, 2), (189, 1, 2)],
  .pock 250846525751 5695750 44041 138346969678 [(0, 1, 17), (21, 3, 2), (190, 1, 2)],
  .pock 40637137171663 40637137171662 1 15193312032212 [(0, 1, 3), (2, 4, 2), (191, 1, 2)],
  .ecpp 11641404592882000858754897 1945125119242535725314937 3890250238485071450629874 1 11281215854457258305450991 286472064794 192 4778428564657194227034873,
  .pock 1733218881406643815854864084949 1733218881406643815854864084948 1 450549812102210571016697317354 [(0, 2, 2), (2, 1, 2), (6, 1, 2), (188, 1, 2), (193, 1, 2)],
  .ecpp 477252110643051687857261142248623014458691147271 319082059199000052668646579494121360663258071903 53637335918316139160010672246539902289274998845 1 142411513561645822349714726807876741663083544454 275355937881154376 194 128441563882382106435322036657031397916886440187,
  .ecpp 158566133633333316132303490728438621320902566366800299777003 14108586175956510170276936521222873115365476377754099588258 9405724117304340113517957680815248743576984251836066392172 1 12474192057463925836615287672848818864659728611802827680903 332248155843 195 34067237548125457226530180793178146176852796335274583132231,
  .ecpp 29791819949734937213958853633358174326600282674062133769203366589560889 0 14 1 6422208429378726221980476623413883609845492452906080547454490927402827 187882615708 196 18581534003325293400783537379535240536078370561460114957318363951124803,
  .ecpp 32321971806357207789263583752117595508249366951010312553326038059520631634729275789 26010127381804901352520775595630001167434761089846462695656193077819930949414622018 2358198036049327347430783708722406048330314502118304374215552710905942964490220235 1 16020233056151781241335550268944430396054227232430130661053877245521795817541245849 1084927737241 197 3571572493651844266130600064095957290191105472207724641394039111081906314174869775,
  .ecpp 170150101853166408691485747510926045527206627303977503247467726608530880791327910818919729112063 70052195740613145425867528384305599216927838444377357566703164259389193857478692633340753104774 140104391481226290851735056768611198433855676888754715133406328518778387714957385266681506209548 1 94720554193701882628158681714372030525611409134751532749636199562862103554070202224074958996451 5264224066296 198 41223715434827272432931140117078591309744396780298799699979781689146773520294895421826951569844
]

private def certC4 : List Cert := [
  .ecpp 1486632806301705737192398415370540046042802197198324400075815108497058386030146794694202435483634878490477121224783 0 4 5 544226451355452845607615640589721658760139203292870181897113331371176320712222239277592208120722354535877386826509 8737184345529324999 199 147406684777463410391203644768582016381638849042425847287466933086261108628508770749209720363166477686805857856751,
  .ecpp 314808798368157640777617364478182021860864889078788123076338454433529381766284021092056700163003125466783920713799064293074866947 272680919885623442556966198868492279144225447119407096589834509287432651686602695434855682285861012866526391079781740300512132809 153702027602059496224210022172535024285057336773350713402220376094223947737947579851769776272479266844179240963842944205299599114 1 279221425805266389372539750205115554521305757707023799039661382980301455030139819578446892872307704086794048375442698514486948524 211759620152139 200 85851931964244512243369935423101970876374500587039041140349958026359459985059488303886238465308630359728825309419773385432677910,
  .ecpp 7718427636284090429140972718374297145611784907176703343064794720086140212755893777685502177619092737565429552181692982779123716366408752490163 5925820321862699937543928895483356668821317420959652033668600358563520479377022091175321308935417673988880286612509026734067335844289320516367 3950546881241799958362619263655571112547544947306434689112400239042346986251348060783547539290278449325920191075006017822711557229526213677578 6 2124601998413863598070949847331617030218335684664893771385283480974622108513086425428460605536021368097662655725738985680756570029424338981065 24517826935884 201 6416084619665679782395601900174383948056347940336962934478554125794124670665490126958759409366807542710434060549809490220704403006081639266978,
  .ecpp 186153011975506670690012217978325337342835453484761495979377663251817548723823285633925173554026463924272637454093215340558608562769231987234927130412037 127228901442785322405411228277196756177255642720489283304103189178435925449351750409379443896789642947667282720661193066087395916602007441133671654302593 169638535257047096540548304369595674903007523627319044405470918904581233932469000545839258529052857263556376960881590754783194555469343254844895539070124 1 94739959082255553218040117648521170132602536839463085919394116580241693650085732124845605990232154461918289800658469362573163489815739224231426051531522 24117996663 202 93306302050959886942344855442988643153783196616348843543778284786055806435363470475781504802005191769784673073631798832099922484207032489443286514187580,
  .ecpp 5962737802929204885538428889622514275252540690221349130143101429977619394237872533874416622468324312447588316349135653351111105603899481050988636442831570798685709 3802776941678242023027975683634185572263660662517111687209806328943516425279461103398664527618517590116410285281438949170772464582692331598504029648538231219764193 4522763895428562977198126752296961806593287338418524168187571362621550748265598246890581892568453164226802962304004517230885344923094714749332231913302677746071365 2 2641748477244313964223728304473917039107551972950455092332813547513067794321331668726528965841903636606456437333447751172082610173589898192897530508818978016550767 32031379668 203 4602647264468013726503181629938820076607091789399451272988657057371768476982823051514995320466265596818887098573540325806724183587796632076424353163640664403945769,
  .ecpp 386025394696439319646727815406485041713723718837183915186128468412400827380631415786851712911661033774561055142748655729795918548139098789591792192612141622733080430229737983 224032654078882827126286929936236977748365981203592560639751539167275233411392860993279524363797072412502103092633737916448517380230510220081394998551258581014462570577374822 232074987334356997558652679245476536876254978895729981884333839341049674863800982261796130663775529675592270118447585415100499869916235680815593738354673106404101328284932096 4 180262672393230689083903632795885412551785160901931082988748269273711988534222260219104982252222749472734131356035655857740796699787922577864184375792284051717586800421326527 64739622545 204 48298048297399369892896886717062849402345774291731897954828499856510602046800820962528337551299559832278164542653600010571669993500463184601307142381007612628849129554072195,
  .ecpp 30280675608066123644418556133663606529108057722505684564042590636010967554610146285002802298933851446525244136265865314292500291604185147062789813679937247562972007429372714065189904109 25075793733195460420607356454131529689888848435590837806810919423909882498589209761542192107292545341474888165625825668264289068359037285407493567585636401211173230635182733749494094809 13247274572216531464530771183066301900446426099117327366386165474539198295045515492054387943767492824283021463323857348157385230075926282501464880994223703239582969227328502289198857006 2 27242086769814180141718108272283045840662351513137781080773498522791415339471319585470132947098524568494921999093520160288134279557617776999976286382048405527625146816393376585447263267 78442185473 205 23055429934539979766796978744744710934714509121306834167014785768571821223163323210863439922428921097234831655039903481016368262476931262686383112024568256354181145267457639465962223045,
  .ecpp 1048589515631721795682570180352637030496482930872649350768230871134423795448594755703362040809766262825487557573635107685008400651520020997702098026007342137153166803171754468239213901354939 203731786230367861252639321910492052407877023861643029633570799890810572990052944359082149905579843801177525338902560179684096949999195084608007164224574643843943440859915445421796586110551 485351029364152506062616274724540378437412326198645136678457490305348313809566881473842113540308650142614202750480076014792198183839470388972704118152163808280351228297195119694269024525347 1 743899421634007793190060601683359674193099284528308273223951738467658803404488453521239397868855736257107357416256857860030881925093922457499684193090910681204143161340825010259870391618954 34629 206 604142391641373696842699766912640227298693621089355540144167251125511431712618444196523573096582536133619230247278284937326933723938358832032012979929334874139908885382097536014797441375167,
  .ecpp 589926567003737181324149922734171785874301532096016810422932839073726802896445556618596667235357419686807138994477205547953404279360880336596523818214371280407474978362122054165937757745467649953519 299094542067541030855617612328371251284088883463607903883377093498195866963127200785415249284029997569968686862511760395119149020311278454362470369393148984820566076465663611347048562680738903326704 215921395641050448011249012064055600910478391971469930609894091510793773368369157094744495521425149286239594036100470747982553536064205447165147420739286035014358400115519411287684443685846248950914 1 330558460851414588602034089191871119853076046932015874743913456941524077775546651636144178055202341223775273172418329466694758039267853631294739690816369281061456390474856654866181156388251833882056 562590564 207 209324524684163135812574546951805991759348836397762238218144309840709787633123332992559482582387372570637033314813718832643621775677759200969999948414698909062599048870185002959061082916371302343074,
  .pock 29327 682 43 20735 [(0, 1, 5), (23, 1, 3), (61, 1, 2)],
  .small 1619,
  .pock 420941 420940 1 111517 [(0, 2, 2), (21, 1, 3), (18, 1, 2), (210, 1, 2)],
  .small 103,
  .pock 3813209557 690924 5519 3235335399 [(0, 2, 2), (2, 1, 2), (18, 1, 2), (3, 1, 2), (212, 1, 2)],
  .pock 22879257343 22879257342 1 18122947609 [(0, 1, 3), (2, 1, 2), (213, 1, 2)],
  .pock 673839887266037 673839887266036 1 635129545053178 [(0, 2, 2), (46, 1, 2), (1, 1, 2), (214, 1, 2)],
  .pock 1701881015913917284903 1701881015913917284902 1 1226238122046031350575 [(0, 1, 3), (2, 1, 2), (211, 1, 2), (215, 1, 2)],
  .ecpp 8343834827699363136373189176443091247 0 3 1 2 4902713379888481 216 589461082922688746726763280076597921,
  .pock 716480557608398044066819567566256260338251633 716480557608398044066819567566256260338251632 1 91749121106767971885301069386835081169347601 [(0, 4, 5), (2, 1, 2), (98, 1, 2), (209, 1, 2), (217, 1, 2)],
  .ecpp 25711725225274469290105564338403402743793988478265735076269 16719626027017441147496995538223589220666145216123194016275 2575842276253471001629475579347925232512767317993550985427 1 10132536957145180256362354963082300519232666614506714697439 35886145063168 218 21256349652112147647675323830443478393820631316413495345022,
  .ecpp 15131511774067507882894173297692873114221522497161164623673729677679067 5551652270894921541129179599876009501609725278232100681329780403691945 8744938771952450321717510832481630705813657684541788662111096828354319 2 8687646175526771102396633699554563912199127732425959559538568803424739 588506280364 219 6122400894748555640174833062964718931542076072219364100097761235175052,
  .ecpp 30426494351370208579668087122456470034405424684257631513794437992404526955899226231 15424039248616588126409598207630531783536090474871353301950744980447024648271791901 140528048620989224383703097601531177555585421828358363369017322829840780214785857 1 13077327011597160813519817079604858706947647680893412439494003243895471397217837312 2010803335825 220 1821030347599114575221726361411776736084627167340389591592679496554376216285876070,
  .ecpp 6757214636136263077649543548534660692055214690754342691385916202184675586569644670391873645834661 0 4 1 516160280560208038694224780795527047707376640107537817992243626975965302911428046144618132995830 222083246203221 221 1747674827512683813476707169956649152828628738810501421059611117203005222646811028946385787781516,
  .small 89,
  .small 647,
  .small 887,
  .small 1039,
  .pock 10391 10390 1 4345 [(0, 1, 19), (21, 1, 2), (226, 1, 2)],
  .small 29,
  .small 71,
  .pock 1317919518578909 2375781268 554731 1184177980630073 [(0, 2, 2), (5, 3, 2), (228, 3, 2), (229, 1, 2)],
  .pock 24294046046939808625307 24294046046939808625306 1 7046673295362609063343 [(0, 1, 2), (225, 1, 2), (227, 1, 2), (230, 1, 2)],
  .pock 145764276281638851751843 145764276281638851751842 1 122057299427614191723081 [(0, 1, 2), (2, 1, 3), (231, 1, 2)],
  .ecpp 26348578958380608712345167612350966580991499 3568545944270472051950273164567014026739097 13540920911820832306715420090206340895982629 2 25590791581221887366096507027943358999539788 180761566760508100140 232 13094511351281774840084116360639366086002554,
  .pock 52697157916761217424690335224701933161982999 52697157916761217424690335224701933161982998 1 43914298263967681187241946020584944301652499 [(0, 1, 7), (233, 1, 2)],
  .pock 406617699538995398517436438814697529913706582209879 406617699538995398517436438814697529913706582209878 1 136317152773761440539184994967037534439527891288525 [(0, 1, 11), (143, 1, 2), (223, 1, 2), (224, 1, 2), (234, 1, 2)],
  .ecpp 1311587612026761849328041827348802383886586072873728002837399257532399 790020608413780529127417007116530090879054769040900492937146921203579 1063587615210785437271862378512868989662416776443412961365220450551904 2 1043258140554797164536255324499604120013911318045175906287843560709810 3225603837495957655 235 876920913216222960270753960479518462858053971050836564568094512110993,
  .ecpp 71595290258141023529419478265841198609672291858222516033432673629145939784716917853 40711997047528892147350574698288476697817659972720776681709982203167721846759614958 6552469224611173843521114087157169857308685391479358219991527184793002605868208042 1 48145892401263591754720992618051724703983440206733616057237213681376295000257650743 54586738698688 236 25889706447734310164974357776287430257000926361791736393160661072219896435025471516,
  .ecpp 10201391699797317336359582643678770559393737864087608607032964538036732623447451749124876155196977 5177668259618141140370411120369650266213712920237274152963337311422536217453147038254104364027360 3451778839745427426913607413579766844142475280158182768642224874281690811635431358836069576018240 1 9164973128415809827007457982052342014651465926481433100945551454349791704127987544072189673813635 142486910284400 237 9413311642448667305502492179267810165666548764902867334476010868730124066662168497331268114565055,
  .ecpp 72639767602615659833415769076743441675530755653534070653184546540063470576806345867056579989642760297465431 61724176065604322381691894512033298936944892035574699379141578424256776525701147292622803190787099954096763 50808584528592984929968019947323156198359028417615328105098610308450082474595948718189026391931439610728095 2 35921402213671360299965520949922803859238220149072601276790779362274412283330222777634651353944148171234582 7120574304 238 35974209076512406482137337896348637106045514202591667245560992619867993701285016793050187706312934358241013,
  .small 911,
  .small 5303,
  .pock 10607 10606 1 8839 [(0, 1, 5), (241, 1, 2)],
  .small 163,
  .pock 2116393 3912 541 1581641 [(0, 3, 5), (2, 1, 3), (243, 1, 2)],
  .small 151,
  .small 5479,
  .pock 2538149083837206929 165849680656 15303913 1183852969702486254 [(0, 4, 3), (23, 1, 2), (25, 1, 3), (143, 1, 2), (245, 1, 2), (246, 1, 2)],
  .pock 20305192670697655433 20305192670697655432 1 10232224541900583228 [(0, 3, 3), (247, 1, 2)],
  .ecpp 22299354798695666993446888703579 1170593356035173619831506282287 8993909407612120490924304610909 5 18796155135803843247789678681577 1098209465940 248 18506555936129334588045424446206
]

private def certC5 : List Cert := [
  .ecpp 173768088235031754162350745252856976403022099 75697482426379138603019695568676822541801802 166310380440940595176913627214355865963215934 8 70976233420765181563691902762144855524253844 7792516411515 249 133442826401770995154171708727165941648693128,
  .pock 298508410160432507389842110724430280748158382084348266315677 298508410160432507389842110724430280748158382084348266315676 1 145633685958083629358151689784908606647182451522911410048610 [(0, 2, 2), (2, 1, 3), (5, 1, 2), (240, 1, 2), (242, 1, 2), (244, 1, 2), (250, 1, 2)],
  .ecpp 5647930889003249323306580858977586424563030740333368246270621419911109819981 1 0 3 2220523227381617040038912378195147823505869348079936442009395246853149615759 18920508423758596 251 1682120269469668123938120070063103274996736341604299686263509345107360287123,
  .ecpp 240096429449348928530894810398630248865816766662999539843046788666050160638129142066733 199222770902780722269541440748338978647063674010840077294898891102983283935842325110680 52783037452070838669396023699349236142770193786226871582250331179972135744518502718209 4 113410379435557033483899206922674137468280861247675543368694924397273323301917365597834 42510511224 252 224168527542627990290305286905201252947506118094336147858452965900066614054804517084249,
  .small 9151,
  .small 3733,
  .small 1759,
  .pock 9622049 6368 1511 9556122 [(0, 5, 3), (1, 1, 2)],
  .pock 4115157916321 4115157916320 1 2221569717041 [(0, 5, 19), (2, 5, 2), (21, 1, 2), (23, 1, 2), (257, 1, 2)],
  .ecpp 25597918113857782603627 19743342891098049959175 726539074272950675273 2 14718931021782547260592 6220397524 258 19568534994050521032436,
  .pock 60786096249072383459702855551 60786096249072383459702855550 1 26656015610399997107302452680 [(0, 1, 3), (2, 3, 2), (21, 2, 2), (256, 1, 2), (259, 1, 2)],
  .pock 1361486983786723244730424558631299 1361486983786723244730424558631298 1 531084981333485184263653647998890 [(0, 1, 2), (2, 1, 2), (255, 1, 2), (260, 1, 2)],
  .pock 3925861332618854343412626519058936979491 3925861332618854343412626519058936979490 1 3043633065807916712794026203499803025319 [(0, 1, 2), (2, 2, 2), (21, 1, 2), (5, 1, 2), (75, 1, 2), (1, 1, 2), (261, 1, 2)],
  .ecpp 140770067280409488934224336500544523589215587510349 0 10 1 7623451918090072927910752721589336560947258153774 35857116529 262 121555574652791845886569046581720389165936296913878,
  .pock 5152747542732108932948347613265931741459647365228814797 5152747542732108932948347613265931741459647365228814796 1 3761813789121427662502231873464309383078866584556557817 [(0, 2, 2), (254, 1, 2), (263, 1, 2)],
  .ecpp 3830357231017123877029475455276982150966502554564832252140324832135071 1627215094712316746616771110116572109072304089306364355195019392721014 1084810063141544497744514073411048072714869392870909570130012928480676 7 2620063352768815986107287617512956098460120082004274897553744082868180 743362099394875 264 1007929630804585236333922084861930564067263344221519640547536254821368,
  .ecpp 167164341262646141532343406106440544553838717004416586854489233364869755525015677131 31876827215563324191362851034925663979031555247454802327447653443767759322952514996 98223883374966479432598270082047733489988312664745265388093282379980264272275245705 4 92296097694964321345369623722609641909750990434536338974661999578710618577695906325 43641971539625 265 133741280061945902625289939376672658276153511825355830206503620778698430561098775627,
  .ecpp 2244661544603472032436332649584708114319787957314032873538930901437280496774780477383863263 464533227045077466412409947842504691840576406928169518547919769249258973550993739655694815 1806129847765699665899161731618141870773576242828134928057900447124359646883849478026372052 3 506256509567395176096977270683175047508395725213601720093990055751975788259057473401631106 13427873 266 1646529622224733389435233012041364070868815648355771251816291777419097902446759266079537720,
  .pock 1507153 1507152 1 1449765 [(0, 4, 5), (2, 1, 2), (25, 1, 2), (179, 1, 2)],
  .pock 14705532127400211218636971 13154145024930 1117939029829 1194314358329308890810751 [(0, 1, 2), (2, 1, 2), (21, 1, 2), (5, 1, 3), (18, 1, 2), (75, 1, 2), (7, 1, 2), (268, 1, 2)],
  .ecpp 13609527882842934662545562728771875634360873277 3710987875568481905245407512550537094574455282 11547010505607611045193980160881608485956885706 1 9590125622671332036557696450154523346027998397 925469936411540180064 269 12505305684885916409345582790332183050837109055,
  .pock 81657167297057607975273376372631253806165239663 81657167297057607975273376372631253806165239662 1 27939632808607870046725149721818021874626443115 [(0, 1, 3), (2, 1, 3), (270, 1, 2)],
  .ecpp 4692890357892204070332214656978040154864683124740567223108509 2094572373480666773648312696873758492331206748322332848974682 2960678368284512539209613350241852379842365540461744307019291 1 4630596266904440708020875857001690677560319834830932523916666 57470648483557 271 1549713143933597706073618169802695247309926854390890952767019,
  .ecpp 106981490221592213256866524869463310995442357575824159842368501564064125186607 71455451967498337768765748806311918816676986157839871149309914182405637952647 95542852929538174886730462861755314728333477091700690707875045189266626260014 2 49294474741618257982100314798577991013799415066759773908884527234236905767540 22796503234233367 272 76895917785379229691060746760918711692520749423835182358454644784680247149990,
  .ecpp 803677476917628070018411422242968709044304157720823589981753707709299422982981289147 269007883195822391030704310268007175084840937340278377804768818951873420346207019712 715123573408966974032743821673983922752763396707401311857681684440781895552792205906 2 728519615375328457243555931908509836210484800651975190445459695359595285808374373331 7512304 273 434398177292965739129394851279485686842717279727172221345154796760095866707112897705,
  .ecpp 4048075506598755342460460098432195208198709276580434935765176967026774733585835795769302449197225461911377 1952209021638459060827452323398125376990034172170285351719505195068451249086254826016980739958783083589069 2650831183291891154705121581742815320726259206973668546401395785721225743919448482601087976371597209696505 2 2855002695456284828540722575807484753225349479747030426319278060766919484359018552588819895688986926232945 5036940343437866232192 274 444114901348720828620048598272919360649955617262011067525690709076499750106020206436115257210107565373287,
  .small 461,
  .small 73,
  .small 4241,
  .pock 619187 619186 1 271506 [(0, 1, 2), (277, 1, 2), (278, 1, 2)],
  .pock 27244229 27244228 1 17535351 [(0, 2, 2), (23, 1, 2), (279, 1, 2)],
  .pock 1362211451 1362211450 1 1318648798 [(0, 1, 2), (21, 2, 2), (280, 1, 2)],
  .pock 14166999090401 14166999090400 1 8320686563892 [(0, 5, 3), (21, 2, 2), (18, 1, 2), (281, 1, 2)],
  .pock 16458086183300649721 16458086183300649720 1 783576415114347927 [(0, 3, 13), (2, 2, 3), (21, 1, 2), (5, 1, 2), (276, 1, 2), (282, 1, 2)],
  .pock 29097896372075548706729 29097896372075548706728 1 7368088838292713516592 [(0, 3, 3), (18, 1, 2), (25, 1, 3), (283, 1, 2)],
  .ecpp 55969152576547040224690632385053779 41593116154947533168898651366393519 27728744103298355445932434244262346 1 12954917652548927461972292393682755 1923477623979 284 40555888158177827997706824679784719,
  .ecpp 282464198783962164663454857501937006863341179703 107571815489048123829857786906135721856873024576 170263252440852302990556051352494401614015962118 1 37289976129982477698233702077602793352305025016 5046783554524 285 164869450148934990079355023723579583691001967807,
  .ecpp 443231716989851146957018392673945877829125111005451583709427 280299332817136752460680298200998106047273723930733088354875 373732443756182336614240397601330808063031631907644117806500 1 357421215915393785939805124700018167883973417541246710466437 1569160689737 286 393095353720077236038348567487406329376480926917833678406616,
  .ecpp 122771595111040777114090619406563142559500306593640048120976858760823881 116038061930234953950358323611545583244416062088317968658630612698744736 109304528749429130786626027816528023929331817582995889196284366636665591 2 82660258204137560612906178216682698298025376082086750101464675227492214 276991899282 287 67852824862485442832854370060531073132561686688830593797533283889874173,
  .ecpp 346855907520621607921157518038199430932439924890150177481053337368470362560991449 250062974782733646576239941974359988640793714065454762710109650273069555800869227 282327285695362967024545800662306469404675784340353234300424212638203158054243301 1 213726252073902531453831059033857765395163860170305262663829082356108652164245401 2825213008 288 33806960551791800122808944368147809982103851373068152001221675152668975067382996,
  .ecpp 1788096004088619912451171656229540971570459745400479969762369836627520926482112805739353819 956832727141595630322558049364541189398436587843755040775591683093306530905634123878600530 41856483398190449397981480833180469075471143429010037262937843186364045109718480672615747 1 71000390861709512878244978718682599964992315941888203182361532630411771425040677375733083 5155155110 289 308188297702347575291681495743190682137823472101038560408886224521802899610943160895485828,
  .ecpp 254283016469026534729001658247408037593490833720896935158980411779118813644025401490331615984548473267 249093567153332115652899583589297669479337959563327609951654280926483735814555495337467705454251565634 77841739735416286141531119871655521712293112363539878109891962789526167442048592292958657954453614245 3 32882257326537411820985382678806540270379739225955451800325815263813519155148626952400710159689619092 142208816466 290 199827531149163474134905982298237530429383070609004050646364113305447368950977255852555157799912301363,
  .ecpp 5521577958796399352092495436683350598124375604156506038828319671569975838863744969104312824180167593553014783 3457485781269861051914034453377258096755876372770862885560831578002406416407342047005253319719412334576835694 2304990520846574034609356302251505397837250915180575257040554385334937610938228031336835546479608223051223796 1 1159696322298295579703288495359517883621875037795161826377878518903864374451151429803372867877361449665960080 21714301 291 2211452916802469609830294631160335475262056471802473083099679880074075077790375790937944774452588589127199332,
  .pock 91961 4840 19 87839 [(0, 3, 3), (21, 1, 3), (23, 2, 2)],
  .pock 551767 551766 1 358584 [(0, 1, 3), (2, 1, 2), (293, 1, 2)],
  .small 101,
  .small 353,
  .small 107,
  .pock 10273 10272 1 751 [(0, 5, 5), (2, 1, 2), (297, 1, 2)],
  .small 257
]

private def certC6 : List Cert := [
  .pock 26729 26728 1 5170 [(0, 3, 3), (18, 1, 2), (299, 1, 2)],
  .pock 276790761331014729156187 58739105502606 4712205931 187345680397043513328881 [(0, 1, 2), (2, 1, 5), (295, 1, 2), (296, 1, 2), (298, 1, 2), (300, 1, 2)],
  .pock 63227739315034621681801238625607 63227739315034621681801238625606 1 29419564858556555400487482924576 [(0, 1, 3), (2, 2, 2), (75, 1, 2), (294, 1, 2), (301, 1, 2)],
  .ecpp 8211903765351613817015856085586221528653493 0 2 1 7562837195475373403487457361258782876220003 129878180911 302 7010827264270790491076007126772535792827530,
  .ecpp 12766459937523176162422165375304452224084360423802847248617749 5166875943783138034524532546093532446924849439545143832587755 7700070608363150743823743489163839039311353100964378304597753 2 599970179569858876601868418308654611897546115961394549738354 1554628537098613611 303 10395615949643818954913641520616842180452268623212819949647820,
  .ecpp 5314118931018697897514190221311763239795153075827086994566745175884630527329897 1975143788274293604815707535240003422565346984203501719814566919530429505494703 4859508479528661001553265171034511108240333373353725809587541396943373355216400 1 4925546468977096309423931436647007793410506074221018557449213257845022755937916 416256265011997628 304 5074939090238834177993913115967637386370467797989585137716559162542038691385640,
  .ecpp 11279421434798829164267456416982623413744225016940372471505281055817787346703464228316573 7947169838858603968237926610079718953742023114429419481470195108374242640123454816896340 6836419306878528902894750007778750800407955813592435151458499792559727737930118346422929 1 6382713736032017927856675717938524133853384511230252579933791752029600913975238211953299 2122538389 305 5651424529760762625301776350463436445882707944540219905459988363587807016901755004004314,
  .small 1129,
  .small 619,
  .small 53,
  .pock 4756751 13250 359 3177656 [(0, 1, 19), (21, 3, 2), (309, 1, 2)],
  .pock 94221723809 94221723808 1 73251932941 [(0, 5, 3), (308, 1, 2), (310, 1, 2)],
  .pock 38295477424929961 38295477424929960 1 21066046118493190 [(0, 3, 7), (2, 2, 3), (21, 1, 2), (307, 1, 2), (311, 1, 2)],
  .ecpp 2074080864404005589732779503271 1414556955035691588541614141845 251677681889125862450149593473 2 1732025006855776167505385740347 54159942736575 312 1265290943266574255103677052414,
  .ecpp 648173976121788692523993793977674462457443 575892754209819362954004915061789199158832 599986494847142472810667874700417620258369 2 352233726283251670098819792713115247650141 312511429639 313 519897564130415370767872041491419222980997,
  .ecpp 6097165331322539599055522058270466003581116623303009 4159840744069602194134761562274711471739152873922311 5185871032572217841499335821317566193093441290597097 1 1059157305572687698065845896718165039935677490478344 9406680237 314 5436244205822763455096975649140521830949152465953349,
  .ecpp 60469492791943477567179827174589734236860548965534647471855911549 46637050922351493994867848705514008449852555563153597199006359234 21869739368506340281703913490958855108563041440515031284104537946 2 526921708911753374589699441636763974482272484166927211437913123 9917640330548 315 36475105430603772656986152329536702694517919733007464683146313001,
  .ecpp 76471134119555226202187219840626211113204888751510678534476704801945769049 15603461014303199751165385351967310751263956799459576333773798429550006543 10402307342868799834110256901311540500842637866306384222515865619700004362 3 37454188476112789964584335172607685280513847501975754138024794802748483874 1264623376 316 53642380740620996845872268788911806487887953719300166799416383990316029851,
  .ecpp 4259926388051076280860352406866714619233697628541757543989841913185855048210228195911 2450528545439183649784567119251572422088187989831686164199430527803346233680684088130 641130702827291018708781831636430224942678351121614784409019142420837419151139980349 3 313394128447947255744291123515621263271047905546639895141370059578359051331733444600 55706332031 317 931337250054967244849162975559722280121647927682102813392781301731063323514717351153,
  .ecpp 28624020537229717283244863695841661789309459371299941322398704536965075971940465646703488997951423 10492619280200999817873311488926468133887039772177581120807816872877437458831541870798820773445273 6351377063440282109666174600579898656980673202625329080294018372626382224164673922625913580199487 1 4763927236530426016371370355758596650727337875732937671057719256307532449480066791772618806802801 6719369756604 318 9082830970126395450765427084347057140013490505814248764427961124398018669898516362398101322587724,
  .pock 1940143 2346 827 288388 [(0, 1, 3), (2, 1, 2), (25, 1, 2), (75, 1, 2)],
  .small 389,
  .small 113,
  .small 233,
  .pock 40465111 48930 827 31743708 [(0, 1, 3), (2, 1, 3), (21, 1, 3), (5, 1, 2), (323, 1, 2)],
  .pock 152595390324997 152595390324996 1 96510205740500 [(0, 2, 2), (2, 4, 2), (212, 1, 2), (322, 1, 2), (324, 1, 2)],
  .pock 70163055280652970607 70163055280652970606 1 6640552774072142400 [(0, 1, 3), (2, 1, 2), (43, 1, 2), (321, 1, 2), (325, 1, 2)],
  .ecpp 114565222276254912335233166610527501 113111902617339645264236548601704506 36250647880197948017082231525078507 1 23525760405472485875223108868970292 1632842552508479 326 72323987150276647034302125223652825,
  .ecpp 24477411879536709094397173246795978063185020077 23904840841418891337803087322894317757613440657 15936560560945927558535391548596211838408960438 1 15414983937133748260237783704128983515152711115 213654819440 327 23903487288832041992617063044551712809342326050,
  .pock 88330803528131980270107687703878790037442072397486880461 88330803528131980270107687703878790037442072397486880460 1 29420188394033975192193980774371153251798776723213685010 [(0, 2, 2), (2, 1, 2), (21, 1, 2), (61, 1, 2), (320, 1, 2), (328, 1, 2)],
  .ecpp 34387716576931088779446544101802044265843651010167159098994290624449 4751600109500822673246781779261155458202935333153856610589122326459 14630305598644244708646702553441451727416507225491624106724178425789 1 18470162848329769225706846369074915951099883238418018428178279246255 389306054099 329 16254231049682283009343833657291177193404893648759991788169282164761,
  .ecpp 21755247875247314637307989371617010634961635968958864107731874576966472763531321 330328849545817678893132492682064971663680302755182309179174611785870203404825 7471968524779649998364751452327046859429665524823076242030074600179404390113657 1 6690887858531228507768444771804424616332862457166617946881300970973304576838168 632645899200 330 20717853402560972775726168120876963377350132317888048204009834573700944441830106,
  .ecpp 631596340344338403191439624971999661535744247076659618991205638085874967421390935848910678997 6 0 1 385342115630104023738394111398057872691850342049583272583412345459172873525106534519181371040 29031907334090 331 420830089296146736628619891951341094489079305964551911828350857723110129201750307998471019759,
  .ecpp 72639767602615659833415769076743441675530755653534070653184546540063470576806357692171253782046749496330421 71730456735243217022199675637331567869817568816298119436839742958849001954275193557870758539187334496272081 47214097245247182807322388131946462709402921319374778813663292918423022221162686282380175530885279664142494 1 50964067788109365494938796359055310630598086968056090744657100876199964423787605176090830639075377922631056 115009798129947 332 48047737113858527441311026929521981207977055613790151149450579062108451551339347301347383932283905478328999,
  .small 59,
  .small 877,
  .small 9059,
  .pock 18119 18118 1 15099 [(0, 1, 17), (336, 1, 2)],
  .pock 1205513 11704 103 1087214 [(0, 3, 3), (5, 1, 2), (23, 1, 2), (6, 1, 2)],
  .pock 2411027 2411026 1 2009189 [(0, 1, 2), (338, 1, 2)],
  .small 1811,
  .pock 14489 14488 1 12756 [(0, 3, 3), (340, 1, 2)],
  .pock 45988087 45988086 1 37479946 [(0, 1, 3), (2, 1, 3), (75, 2, 2), (341, 1, 2)],
  .pock 887028155482793 887028155482792 1 356224329195734 [(0, 3, 3), (339, 1, 2), (342, 1, 2)],
  .pock 251148262585661130603119663 251148262585661130603119662 1 7941530595030027682451794 [(0, 1, 5), (334, 1, 2), (245, 1, 2), (335, 1, 2), (337, 1, 2), (343, 1, 2)],
  .ecpp 15047858536409389222853634694107708973 860461193716976239169612546374983817 11179187282562227800795239857905117738 2 12308394903552457510126488836440916287 59916235858 344 4656996219293482348530313404511123033,
  .ecpp 3043608290145727536315458429704334067765218559989957 4 0 3 1759948239358015436533850698366069724287657315152740 202261888811720 345 3042320153133915308730698027915421112318782017326561,
  .ecpp 4023518993355914750089050181509240229728594380735744533718035349 3 0 1 4023518993355914750089050181509240229728594380735744533718035347 1321956904370 346 3462687929954429304366132776546739405733717484247135955219663230,
  .ecpp 3764272084926330284418161922028177495195861251843324391312475467600280597 3000747148286230826679041085426804295480070906641820911390703655882496199 3255255460499597312592081364293928695385334355042322071364627593121757665 1 974153684625509901156377229597835058642427315534965912317069683079871937 935567122 347 2186800441999613956750154131152831322943961627329250828853695802025699053,
  .ecpp 5416580603835576431600422113162987558577063454270355559319402177775627491403873634528987 1270477262014721715113506196175300913666836176629600132732397102098794618211210501672729 5305023418576679907884956337009059590607157205019703883189464254648811151884196425249630 1 903695165929242066651911205480010479021857954186385888190962038865498752575182034186610 1438945028847877 348 4924312917315212205925817504562679297097644715618708482082854192106524447047325768322564
]

private def certC7 : List Cert := [
  .ecpp 6757214636136263077649543548534660692055214690754342691385916202184675586569652210495068182323367 4008998517037784424580051829705072180174360479792553902844015322488791614733610947060786966803744 1260782397939305771510560110875483668293506268830765114302114442792907642897569683626505751284121 1 4034825340697076350490219735804896730471980702398293663046725649139881389560304867565386574252889 1247505600 349 3811199365643414185278503545596721210706696946383337585418631084195531559639705374267516989948572,
  .small 7741,
  .small 193,
  .small 191,
  .pock 79357 79356 1 15208 [(0, 2, 2), (2, 1, 7), (25, 1, 2), (321, 1, 2)],
  .pock 2221997 2221996 1 509114 [(0, 2, 2), (5, 1, 3), (354, 1, 2)],
  .pock 27161691329 27161691328 1 25520462344 [(0, 6, 3), (353, 1, 2), (355, 1, 2)],
  .pock 1237160716653293 1237160716653292 1 1151453987027055 [(0, 2, 2), (334, 1, 2), (352, 1, 2), (356, 1, 2)],
  .pock 2474321433306587 2474321433306586 1 2061934527755489 [(0, 1, 2), (357, 1, 2)],
  .pock 24133689991185125358421 24133689991185125358420 1 12476665041329698106604 [(0, 2, 2), (2, 2, 3), (21, 1, 2), (5, 1, 2), (351, 1, 2), (358, 1, 2)],
  .ecpp 511230326377432155456295706708641 324419522234172567910586451995378 321087008878796954184713460324935 1 115149015773652910316034075302784 21183264000 359 151258144570758686200946509801164,
  .pock 18404291749587557596426645441511077 18404291749587557596426645441511076 1 14538925194107309720602996260562361 [(0, 2, 2), (2, 2, 2), (360, 1, 2)],
  .pock 73617166998350230385706581766044309 73617166998350230385706581766044308 1 71163261431738556039516362373842832 [(0, 2, 2), (361, 1, 2)],
  .ecpp 723357141367228653945501937354813031225386607184533 4 0 3 50602537409602587894745338590550751618660165840794 9825930158157800 362 138040150904976995045538840727053089748299152192177,
  .ecpp 976137240717822717295611491713661891054668864913049243702561535291 626049453774960764291580834551652975196933849714509496179148507190 91987222277366270429183392463214686446399611505323249551911826363 5 416878393703526654572953821125908090099619568019975528627368849457 1349454073091489 363 91637859027156719151139508190736814784637922944250961592645673579,
  .ecpp 8269366108663463411004717981412027167937978847386801205243459016220834185059487057691 6666121659024628668054823678893368839460207438199564236879931247769856128772443648543 1687625736461931308368309792124903503660812009670775756172134493106292690828466746465 2 6849728233084490700061717140599682932800384355018613204957992829667723151890233971549 8471519949984096438 364 3173285786549713037616252984103562600865549008214245871927613111032302890070224669056,
  .small 6553,
  .pock 1087799 1087798 1 856815 [(0, 1, 11), (42, 1, 2), (366, 1, 2)],
  .pock 2175599 2175598 1 1812999 [(0, 1, 17), (367, 1, 2)],
  .small 2647,
  .small 2857,
  .pock 2609693 3148 829 974958 [(0, 2, 2), (45, 1, 2)],
  .pock 59647143209 59647143208 1 58721289724 [(0, 3, 3), (370, 1, 2), (371, 1, 2)],
  .pock 5052351618375137 5052351618375136 1 3772231878211263 [(0, 5, 3), (369, 1, 2), (372, 1, 2)],
  .pock 1722918369085631922496827082871 1722918369085631922496827082870 1 224228830906409918004840627166 [(0, 1, 7), (21, 1, 2), (5, 1, 2), (6, 1, 2), (143, 1, 2), (256, 1, 2), (368, 1, 2), (373, 1, 2)],
  .ecpp 22619707474597634679743131409191851449201933 3973809237296189058535607919906146815632254 20378217299460008531209564832669430053644294 2 18331627581814972965886713247877285836872793 13128716879722 374 18226824681741945782027799556641861301936111,
  .ecpp 3950159961397411382110683049967040471332298661759533082014353 2707899981856685993429452977047950342454322314343208765712258 1465640002315960604748222904128860213576345966926884449410163 3 1588714952544931763156033312715193674633850031161753042910569 174633556416833276 375 455603953185109365856559763758888728613096367126317101145257,
  .ecpp 32245738112542388731247978327910544017911097937017926512920427073382221339 8938855606113656143347506904074508953776292385296515825279550462011822427 16707816441589900339314330712019853975154560902536986054493175999135288731 1 28514817760219619073345044349132865788418193917016173146710202164856446923 8163147423816 376 7313107403570105695548092488216108467406931841755431947130367648140629764,
  .ecpp 229629551798660423578079375115228835397068264757177730239339488476935991257346244956331117 72797695454905940094127821663017199440909203851798713041401300627481790320127382237771162 97063593939874586792170428884022932587878938469064950721868400836642387093503176317028216 2 86485609191744935890320921017911240900795444955626622042073773759747298157437969510648351 7121237262338960 377 112663776897941866627860357668611021281274100825698500241294436139011189786364157238038706,
  .ecpp 375227912870153459297270694243612154273185564816489173450183632685499804468679430424716456359438997264761303117 77807787571932420179686216754235519585982621923337601508675898719868321658028640528209903334493483746843819879 176947829338006099885547709250694397815050269554388125489178476708412149261578903827045421009475321586149647625 3 294438959156325748750763535565115496995855457833953316245697906639602272560727741657678491226601796761653887573 1634057593768043945300 378 320766741785415677221914369039179979491949665444982958391884619071184437194731179459685538712439453529017334170,
  .ecpp 40677889548301243392265471595387954536802288326030221203682770614258402375793189179010803695088537900076554678006903898094296879 3320644044759285174878814007786771798922635781716752751321042499123134887819852177878432954701105134700126912490359501885248380 10792093145467676818356145525307008346498566290579446441793388122150188385414519578104907102778591687775412465593668381127055827 5 3340929237735676452506505251624591840949865020261310430712393730769551505311658042972071076959801357063379484327703791848277654 108408484958254452 379 8565715447073592206550369884338994444699571259349377277855005752479794748696794752012548570667142495610953680057381660129564933,
  .ecpp 144341524734117676699215823709808018283788757639944849319560976484670530585708044891766654528987863147790000964616111103095717521928712400651427 43858253603424503951713327345109377673349672603599892502489345108304980619529220749843232662575324895697145354372315241381857089742803514390425 77352677313655561534214159466675591210162700949048211441513222233760163941588828797151039951379504313061430557786913861953143900471439809810759 1 79182779922651341729724169224374954799705696878061600290870762560717357491591435761028863347854365144707853642815397348615520828518374008238968 3548402494252447 380 130542549333873370347056386930719655721709338708761725553363270132565313407433296089085137109531620308233340574451661257606222454648531355755911,
  .ecpp 3869776656395993339799126940704591931247998053767731241332360786017708984237296270361753795200045760130523320498259653755536290388085487264069068545647602253213 1722880126192138598540804041700731292127948105044439836346169725728960751823028026543058758255491832737356754240492192831441603359745187712491649849128793677443 2297173501589518131387738722267641722837264140059253115128226300971947669097370702057411677673989110316475672320656257108588804479660250283322199798838391569924 1 1273985533653841475556999834951830839604719322273883695418000352639442889960480177574650504914438165357022230761991447079107575608041163390327259977319537942041 26809864060423792 381 643816925111508313464780898708155340613727753095242716676243838233543873125383345282302222533159526339880221833236834381883767002183984690101138777137762509369,
  .ecpp 6249489894358201814634783500025788402047891578743173357328628054199657303016984712996536966046299553398979609544517228006088844878007598443480596689298718072301657218963 219402111809891730104332940863320472762858352107733192831360321941972047816158033835237934014657714104572467739673192425514230441065864176616370679770595160767244818547 146268074539927820069555293908880315175238901405155461887573547961314698544105355890158622676438476069714978493115461617009486960710576117744247119847063440511496545698 4 5088391947816876436220767278606018065212448862094698294996553640301537515502723085125810797405642895941773760600315491699495007654565927020710853881194953237224740214320 1614948471 382 1723088041300006463721277119531777065108265203821335486285353827709880122347213506210192142273523908708827317441306227937264760581786023910820692592173597992774275733740,
  .ecpp 1205788500769473512301537242724954037481052957041212391756546893124892094855221726454940741194138486172124760025414346889079327651448356621726066096688956715398760048068852208354901 427431956982518240216016370819692692292612787637806820086152831147377360556501344051889135044519486039720493012318147398188393167549661068468331252813777896062181346340993741989234 167979775720199816187509413517938910563132731170004962862688143821539115790261216584205266327979819328919070674619414234558081672916762550715752971522051622949988445765040919867345 1 405374012892988165054881322262850995907017741571985335504351498149306970301620995320178527085013287869789009556733714425954303889649758673579835903003524482176988402995673532638772 192941907444 383 932603291075535732496227644744183204953561979374384372256939136884476939723285793924420391543480449247430277936027364287557675186223079950412284763910410630659287555146901242431197,
  .ecpp 368720458850368265754479820732639055853413441838110571041372739436752476485882500462375836695879737463949844368534281215388293902711758889804062989109445224992223613050620409389562023273109608309 128833557938544688656603445868845596338629646473434602611170265738904159994103191173409346783284837298911298123874652553211737910848131878054033994693353849920423621889152944518899708793713850507 208795858242485881022562237490110082843557578261659925421237756971520265491362960936398176754149804020590813538761195440603923241469340881970710326165384308277690285609642099475787146953512436441 2 156056000561349754686489055559567649335027204723917950903250721667597558663780585235449862996579934752467623581601277511455175301560487107236779753515578090096314162675912800680686816044757996470 305791984759408 384 351280343215871662901289262259082421501413275998455129163355084812946921628738792052213425570304179265446936463429349725175620023344729453540025355907240700444592617374397059722592916277165928037,
  .ecpp 16376443765567250076310588992155986703917144535482953803463973152881129918605170034046232417065781898872074413035148211422366771502306081983779963556620585852667627695098593211290733189935842081402378152551 10776554543283786630585981907842846078577247691356203096551184134613115394270078225383877409986871123493931198999278477673462315096196743377835996543329046370244381304914258003433814108671485188023991131440 5176665321000323184861374823529705453237350847229452389638395116345100869934986416721522402907960348115787984963408743924557858690087404771892029530037506887821134914729922795576895027407128294645604110329 1 198276057256079391616703741931836843232641394611958464196953300237521273193798001478381911960049245863949786601446926584459004835428164794586398416110146710812770847954406666913523157913062902972579307405 44414253054 385 11046891363305987352814026045227653851033234813757522642127148000287063894348176928625090373576658269089565820128885245066185445904187005647574446110929275289497286448930166698674142953696382218555505820772,
  .ecpp 3274969035801814845838877986802303479455008332683824526985689603428362285421633078074671798817678004514403301936129320438329152332193789204476574239176903273661186594192830428093093967836604179518638481986627285739 0 5 1 322501424461743193436414395921721026657862325557984190121293867903584403309615721855634631355677348363919265039304637740777307286831166543264785685852171187687882055535264441162841481272702520206276277229449959138 199980477 386 2040646593255260734040464393202818138853897552522218589867083151101350124278036683758485582325286726935397766306137470591319552530382476628824081674347084620546396324746752352983290323253624659081620120808123337784,
  .ecpp 49501350762612217859842698748605052157863937260269069292653609153044910007201136943971160073608882677878089035027113577366381814197916072154591785375381425650975350872927058481309537904412483147298430668772801852530901298647 14135498742718008544980767436730377910382987053761679380279232731004927888249603685184908745512916412519312001479905045873393495954523996425448031037717866885658669361291992139168404700670939045548059661713248683452554925582 47118329142393361816602558122434593034609956845872264600930775770016426294165345617283029151709721375064373338266350152911311653181746654751493436792392889618862231204306640463894682335569796818493532205710828944841849751940 2 5949966915932398871724006450003002994482082356760199308197013414312777018681722338010135538655770078481782554045821390496264860309048124007631906480262115512020837928365735810697441424441527345585363596051961031570809443053 15115059172 387 3853078526709754759474892429265620869844753754640022395002391722608132524074356301584318410014373497187028061381718138606736334203070561933068098761013817293666724174000510570502036723538797892470504362124172936863813864954,
  .ecpp 13234375617555095724398912988290370354544583929684767985388194685082394546340731527922911167280096558733598020839325121942850256547930706453199345517219654920277429571998315522741033707544716772743044854940688330194150829819078689973 9085608482355030621893208861254327480575331760779562584181017797849919856625484761730043767909488841646259251124454028021571857955328621141332292733607640285311026652394429966211282620834234482262056801654497189591757261009503593437 7702686103955008921057974152242313189252247704477827450445292168772428293387069172999087968119286269283812994552830330047812391757794592704043275139070302073655559012526468114034698925264073718768394117225766809390959404739645227925 3 9167046415335015991917038528377273958662379262736806630530097564735042832622233103427543449612059270315712795031887955844972664126722892964063319552683526010654140773278150108464900014174783553396684354556364030008028446489332594396 267353828 388 11657660974416711092054325975755273024555154094588318347694162641427437693613972116924880389880809252033667096541998772434834237795114150032963919758409980436507433894993387663942306430836380867074071832996853669016877909730008286341,
  .ecpp 2540763055956469836599241098606565999356051939828030117602879256609059936225043792635827446293309941138322687496188388487607795273155857428069522140770043063452947194389967726802069136816909697980173380471637307953203888346118018283675967370301221 766261874018617887228342553548011968059761696138612257689757236120192679178981461271122563167823633041716366070279037797849970003015258589417792391660806638184222169736656933479989104754306099390845940142239823033505934580575275355394339365646398 510841249345745258152228369032007978706507797425741505126504824080128452785987640847415042111882422027810910713519358531899980002010172392945194927773871092122814779824437955653326069836204066260563960094826548689003956387050183570262892910430932 2 1636171999884473942314097490006096482068678687981526390304141634863702846567213443928767466645032731041622773205188714105031080974558881583433289765541446427204634357481850076945248756503973728595472084455535448565106135621292859626562283794064866 191982087359392 389 1650363495261091708029592458245879515247537317783237703273851911096376644361487900475506704200254451937842470768954894466731891018703771965295296466207318689837098824620899051645245182142675668771761146579253535859740707372685032927953453277270247,
  .ecpp 62364665459859588105903142676565665082697880160528248487958407607710632369242628818448842142144705396842223444404691540750519343252897459941898696977823000653193756910852946348743629059621265444024377426434196327235726317705581100479514390720349936934289 6940671756300408202898922701926974213902948002937798732608449297846053992271279441099192251754450108665121504481857745760654038139315167155086111202794817965830720349426924983115977157549934562275754522780106999354171678919245874116818485204889918401025 13881343512600816405797845403853948427805896005875597465216898595692107984542558882198384503508900217330243008963715491521308076278630334310172222405589635931661440698853849966231954315099869124551509045560213998708343357838491748233636970409779836802050 2 8051458236018063577431081804907802106041746345482600346621111324804197079290571783683024691992571575787934365453246632749117674996073360273219196925349110713985967627715302043605827930516503224773213905371280020825582934204558614115499346583992340788090 24545644 390 12210464986358135505052031875654885031509592481949457613172626906539568892592173615836943145733144289409765980481425745850740575369149678256767403267862450136904173922200914500744242039867705727362600633851281980116615813603754016739782992283957792862920,
  .ecpp 6663565142194576395126299005338487589223203812168366990109093655590752121727105755279106933362663010311441583146349610576419148765381715525302832068861522708028034685465732627387019049980154755550043002124521598396457084663807289668793075670773378509337035040711007 2734718775590521277291222978822701916572301957250371780649918004141131489459966013341073698352396053841790178791275412701118076982281419131100673312983071138968635277176537489720213965074731284729625281104727989972062767458184617668041795082726191746789884288494193 5469437551181042554582445957645403833144603914500743561299836008282262978919932026682147396704792107683580357582550825402236153964562838262201346625966142277937270554353074979440427930149462569459250562209455979944125534916369235336083590165452383493579768576988386 1 3705715761191390299716237766804961253975373391029336030586814228279518702410442392201543269653923013107829336989169320989950252643130755724943915588174136095442904046217596141312984045383520266083065883191760444456434591042157187217938578832070312673020734149535190 106848406755 391 1515560043192696013840179891323182187948036913194432955411999104342704396872763987601972882622468184303997692335886999653587890890451738295716093927855568030386229166563499157055186239732880337843106858844901152348896930840137746440667126998869687807951549981243830,
  .ecpp 1423450794980178825797694614623391703347093128743970051326134259426329695986979150125456985784131984273699216666973764762502929301814544264651722354919778210946262562453385556990361483028937858050306017629510899754746179582232397759588531541710503359031167114694699578183 511190162299805024389009260844499191007898045652100226589007556625264947299794928609552943168842418269910458682018177709931573481737024817586759646057717702903199564464616506032854835359024953026916405329939795061129443394739318189189231031954226997834249540251942006234 1229483609339290472697465997940533402243962442592344071521313768942106592336990045323357481968097399475135123384402670778937601838518567970405291368552466272695244360730926501112728956853770557406286011889962350285516084788386928044101259592610588873103776095941573494719 1 410582249246117496734942376508720109181521455987013795208356763586276187248301874448486222635720840627321812759341476342730495264032198369390984595029812008668038040599314342612860051770027760350297520892579946670466458506117222538008616396175888343307818342476642057330 213617 392 100822932009235335901710825656530622192505872412329652054341020078085620456277737673515435921122383901650836684140687370485784183535776552425095944494924130380924475040609982579844294825504787903049070978796966415709943045955655781752724016508646879245012697184139817655,
  .ecpp 355923907129228854138932954524276731680017207190528503543740588629737756173672227634819641096421713743748573233060121062510519951413614092638086418063331216829851318763542641737216524973015494194407274880045405485225034849717418886702304729212856046892455595081162028514238563 346441240046722010500631585013454925118176376743763289568933407375195113279374971983399794923340860880252464730324157838210467276868880793423396825034583018651977406495143065209044117780583728506805581097754239626737374175068166461933150183050445025312749507954764461357882463 230960826697814673667087723342303283412117584495842193045955604916796742186249981322266529948893907253501643153549438558806978184579253862282264550023055345767984937663428710139362745187055819004537054065169493084491582783378777641288766788700296683541833005303176307571921642 2 213967449430605147894171115511541984331602028987427285949149123950119787556369433021145074041371882513255530376502272784199892833813989924490865442337730443290142490025421359914547872568944007920067612906575610496469194142953666972186679905532870423883435652616683668895205014 250043 393 266513643797304042136392773922156423052823306982995887542946775983260637422464399847211431951900516304883697864057321581670242113399946038213639513475703288940717726016646782979483205198957876840184991902293930465667598814508962986093427768060254741677285043460210901758183545,
  .ecpp 2170797034148110489981211276124804813042816267322922901011164850043711317475889700236653185124468104261035901123537640581856341752318054714214591978962170631765410070685566502081093144108514785002446598811940856675638264091483950778548721305660979038269091286017039522674690012101118833 2168556928517053975968596584935409958220039450560066838456768825904025471666704335420062279520792616657678111228881552893673730730335312202876600029736995186659798705623104952888138514900439283873508748667632130857252309062993189815583901277651009666800728222258738305027357988378699289 2169303630394072813972801481998541576494298389481018859308234167283920753603099457025592581388684445858797374527100248789734601070996226373322597346145387001695002493977258802619123391303131117583154698715735039463380960739156776803238841286987666123956849243511505377576468662952839137 2 193370690020635296451442978592992164999846598630536544457633500167449637072803908593264083124853800518639238575646601228874293910295141606767440084453542317089972625056872667958624850333384138723683223274391801019747843185705165935550428594194811058398976274141830201275976042313984391 6099048113 394 1088670982527680115974975913005383631334568879676055553916483317307078700576070929386171186959085434390618038929068582797448163937125532443909616125021338852711285679122792989885419468818663065712176740744607115059637216654528994116738993068312170461251406748988051665172508644973369415,
  .pock 119827 378 317 52233 [(0, 1, 2), (2, 3, 2), (5, 1, 2)],
  .pock 264031 264030 1 108570 [(0, 1, 3), (2, 1, 2), (21, 1, 2), (18, 1, 2), (170, 1, 2)],
  .pock 14557515206913542074973 126552170548 115031730739 8523206315599723440224 [(0, 2, 2), (396, 1, 2), (397, 1, 2)],
  .ecpp 4089536787922508757863363938367617469 2232260576660017240083621869713632882 2976347435546689653444829159618177176 9 1169045071565019411450903992673753363 280922721343292 398 60235727106906915823351905159378115
]

private def certC8 : List Cert := [
  .ecpp 1923220002316565372890051634740315355431707093019 1455973292418171038611979963399779285703266924770 18077720907662678592588316459390358839315473341 2 1520317851854668617240464285509702569505179357691 470278200699 399 6535210252671585390634849325326939747832657320,
  .ecpp 778754088281540028598828906350648910288884437286733850264913103 740950157913132693924142837494942518775073624287201351527473821 703146227544725359249456768639236127261262811287668852790034539 1 29169539258679330080011362175169926667545320215018254953666556 404921999221884 400 166719469328351736275786538140722062165291128163735955717070800,
  .ecpp 843404135325833990014746539359916468705760910569242797536843848990701943066033 140828148755705118926395526052676219264412767998574864152719752150581029454414 281656297511410237852791052105352438528825535997149728305439504301162058908828 1 238618059250180715419197587767055670450130040031609809161866527712939319027145 1083017281086711 401 643091655970491251493684073345509073972182270301684764942730129558750056897872,
  .ecpp 2662710205480735617346452022100755074809023407208374441801919604845563638678145849451351 124339355154203637986156170942131443839302974744569645959444897316104099166338289686404 248678710308407275972312341884262887678605949489139291918889794632208198332676579372808 2 1097913449769756818208296308909115493771745267577628572093929933686899387018193150709076 3157098826 402 243329809311244796178439654081237447888315447511905185819997057236766002743204578470026,
  .small 929,
  .small 6983,
  .pock 720961 960 751 710170 [(0, 6, 7), (2, 1, 3), (21, 1, 3)],
  .pock 7209611 7209610 1 439444 [(0, 1, 2), (21, 1, 2), (406, 1, 2)],
  .small 431,
  .pock 11929219 18102 659 11423271 [(0, 1, 2), (2, 1, 2), (5, 1, 2), (408, 1, 2)],
  .pock 801999664627550535833927329491746051 195276348076198694012050 4106998479481 218909979821397495739142444736841313 [(0, 1, 2), (21, 2, 2), (5, 1, 3), (404, 1, 2), (405, 1, 2), (407, 1, 2), (409, 1, 2)],
  .ecpp 3480782541926232682540548185596682398459178114279 2721047587783029714330420109370455010276646365900 3416135297850851513433832015470970318733208069456 1 66778422976104220740668604581441972385110703972 4340129672676 410 2335493175593421796200309628262696933113052394701,
  .ecpp 16651740703657012072091652734074098008367101654589150862082089 8617640026619055632432011217984282626434236930283938732652983 194513116527033064257456567298155748167124068659575534407959 5 8534562141729951733532244447965720872412557606239367970048179 4783907211406 411 5004528578710676297885988180924570676809531266352637981958184,
  .ecpp 486327375305564870491942855719097676734811831879361084188649046856858618509 0 3 1 486327375305564870491942855719097676734811831879361084188649046856858618507 29205797997969 412 144463640475103201283701006803373435395678318269185353446912434883786134725,
  .ecpp 628580612875886694881648328579603114508131388106874704297602636435532791990880832689119 275055655386697410897365586544033119455099464430139679643442785141370202482200272827767 602424178841722737186009276749090822642153901691342922627363614384601996315387403677924 1 227038387502022947945264832639170217963687932464731808742505212345552022642298130330063 1292505100049 413 418234671333565879135624821225612411519672742088906781048285711415311581633813876470500,
  .pock 34961 1520 23 10234 [(0, 4, 3), (21, 1, 2), (6, 1, 2)],
  .small 181,
  .pock 2992333 4116 727 385526 [(0, 2, 2), (2, 1, 3), (5, 3, 3)],
  .pock 243725522851 243725522850 1 104321592362 [(0, 1, 2), (2, 2, 2), (21, 2, 2), (416, 1, 2), (417, 1, 2)],
  .pock 17041776008787623 17041776008787622 1 13030710079858092 [(0, 1, 5), (415, 1, 2), (418, 1, 2)],
  .pock 340835520175752461 340835520175752460 1 267511372045571148 [(0, 2, 2), (21, 1, 2), (419, 1, 2)],
  .ecpp 6258125589046521820855032103 1347843002895996974774097904 2984603864946171923467742637 1 1980255594548736464442863972 18361130864 420 657564824993657231759315819,
  .pock 100130009424744349133680513649 100130009424744349133680513648 1 9418653286012612195537858036 [(0, 4, 3), (421, 1, 2)],
  .pock 200260018849488698267361027299 200260018849488698267361027298 1 166883349041240581889467522749 [(0, 1, 2), (422, 1, 2)],
  .pock 24431722299637621188618045330479 24431722299637621188618045330478 1 4274256943485649650857897986462 [(0, 1, 11), (98, 1, 2), (423, 1, 2)],
  .ecpp 6135206385108796816762448625266158637930351 3050373417725214861259489396974085681265881 6008854703028117471203059243766871961468858 4 4254693936535629658649308496041692967814104 251116409636 424 4660585082043665783912435015893673682135589,
  .ecpp 1746255077987648374924205258753431698859990199155088964101303867 861485486697319537693099728578462774033648942228146604494428030 1148647315596426050257466304771283698711531922970862139325904040 7 1192283699427635330130028231947908185456162932775233923736805705 284628579443734832324 425 316224543025361138724415538225506273114881013487652372016042139,
  .ecpp 35445074097670495250661989826919420785970891816014720936836112256350735781 28038191372369395766521578179921777021655000563084899437239614325705371448 13754205764712197521587444355282755504892739540103385291762077596706671410 3 3848004001824841843000298853527127788369278039034953809450710175289541392 20297764367 426 31111639386504711036488494609037973593085596427441154767463603627111353161,
  .ecpp 592330474419783342736230743524307395758701243869935611946688054514275452746060294355941 176215143792658699686589957032493739717737334393038999549595665676685684552213883058684 37510033583617152003376361535222521037416031234073462083898202730822428487598412626265 1 254607174383675289836961646715590711610623815394396449556895479448735869062513827103681 16711221220404 427 446532007344734385185562084700348745238575883894072067352982822886710183620815985567736,
  .ecpp 323272495632384405336568733566927374691430783321889436379292261175073997481427769197341398062880377 66461696518679320291485459561645246766197991480787284070561223767300820421963965752241203173171206 132923393037358640582970919123290493532395982961574568141122447534601640843927931504482406346342412 2 145631516926825380456650157973820720997392291149211476389240316849532011948055926970369712737244865 545763741008 428 319484974086016337482053879981950626627221292357886175232425186013279984291957785159134238088953700,
  .ecpp 5521577958796399352092495436683350598124375604156506038828319671569975838863744971896017996030461213447243423 51817184773150950525252945442675724057255785370914706652632981397837951711648184566321056819847422265694029 34544789848767300350168630295117149371503856913943137768421987598558634474432123044214037879898281510462686 1 3983774177874370608367571269853495092860567532623582856009868325024929683898117212440052554344311611542032529 17080259018 429 1418790047458782903137806423578645285593152746945146031062594519401335155527926980644062125901118708525226451,
  .small 3889,
  .pock 38891 38890 1 25217 [(0, 1, 2), (21, 1, 2), (431, 1, 2)],
  .pock 233347 233346 1 87855 [(0, 1, 2), (2, 1, 2), (432, 1, 2)],
  .small 8353,
  .pock 607681 2880 211 29471 [(0, 6, 11), (2, 2, 2), (21, 1, 2)],
  .small 263,
  .pock 10583647 29982 353 2260524 [(0, 1, 3), (2, 1, 2), (6, 1, 2), (436, 1, 2)],
  .small 317,
  .pock 10174986751 237750 42797 9955559051 [(0, 1, 3), (2, 1, 2), (21, 3, 2), (438, 1, 2)],
  .pock 5189243243011 5189243243010 1 1584870589538 [(0, 1, 2), (2, 1, 3), (21, 1, 2), (25, 1, 2), (439, 1, 2)],
  .pock 16805862316436074181803 16805862316436074181802 1 9595358455139345770696 [(0, 1, 2), (2, 2, 2), (25, 1, 2), (437, 1, 2), (440, 1, 2)],
  .pock 504175869493082225454091 504175869493082225454090 1 318600002902660639540411 [(0, 1, 2), (2, 1, 2), (21, 1, 2), (441, 1, 2)],
  .pock 10236704961909411483260147606907053 10236704961909411483260147606907052 1 2357971212493059464024730590555244 [(0, 2, 2), (434, 1, 2), (435, 1, 2), (442, 1, 2)],
  .pock 162431898706773930014132785126767926554589 162431898706773930014132785126767926554588 1 35202628482141128003749605733908789659222 [(0, 2, 2), (25, 1, 2), (433, 1, 2), (443, 1, 2)],
  .ecpp 34036179770397121931031876173795753246901650720028971 10362244342507942902683373650523344643167126919132459 13816325790010590536911164867364459524222835892176612 3 6020689691532359141226079224382292547224799817878440 209541229533 444 33317440637440296876510567325420221383522995257937028,
  .ecpp 3643058429300005157422279841271205853666421879912435099430293062863 2306017268038978867782298705061132850426920928269581687144604217431 968976106777952578142317568851059847187419976626728274858915371999 5 845599871794101798340973045830981814029203880801469896119175256464 107034880350131 445 2467745560802175602419917788781243241001240184146741847903359973517,
  .ecpp 206366888253379916078132931730876443204670865120972674701793204933437709841237106949 113578716907976199505798419672222703130647357001547696016925945753324422287748316939 6930181854190827644487969204522987685541282960707572444019562191070378244753175643 3 179718818913461618329548880045112401683821029260156962976303836136488123546554112131 56646604016458843 446 35415373858216969983267820355157367195694851441620261251313043543103691195391943067,
  .ecpp 4673703181861504798095823009224020406041284426676591149733089569627815548201678393137488863 443977723855959219240370752838883052428230977370710691768377621837313313074813884599338474 1853886209857807745525521504967262170299248793806004177756614937767480724783768720778721937 2 4177792879322942326335880831454793014981929097333427378219827525308831825888959591823637768 22647544 447 787427440417303663898227161042172981144046892142908526207964060440344922551049196612818682,
  .ecpp 962082003516616926392836113925665006271239041517232002375182315783836681059182567747025192726309484247 183715476823114767619295756830128351309850795226374252536993208421108965239018104315626893663643966322 443170985720948820543809209195307236296980210656660169149722910875351537179072925459426326684532472297 3 342268071050670134988975286975451013026285140538509987191654455388385007905649962903025331625361509457 205850043548 448 890687448806622264365769376964283448968690692600706440215826526365345495866708503188974345066992282426
]

private def certC9 : List Cert := [
  .ecpp 7766630682951767090942454264250754007610434886931656412940851548291261491533631901307236060240794106570278601331359 6084856662195479847194506686564012978025789432494195947653113940467672928338706520029401373976215608651005451616435 4403082641439192603446559108877271948441143978056735482365376332644084365143781138751566687711637110731732301901511 1 3977885790585054118863143903820490593583945369926530114485372924343778188509689504502939080829957776128792807519340 8072732526503 449 300761156700096317193566099336279505596556575835340421259971496899436720932235770754376860957704066480864561436204,
  .ecpp 3921014566810931422930661805124050163758158494406994466698838295517221830295892182155170861146211858460261186467218740013 837238839850699225794906313625977592550140619466590678324987749323304411280948514004215799015808190524710238769084698267 1116318453134265634393208418167970123400187492622120904433316999097739215041264685338954398687744254032946985025446264356 1 3004934826257982468474247477258206885426130334791800644753408462898850802449152042170181632120196830798675968755635259959 504854 450 507179580779675585641597229704166553567199314552684699237117804978989948484129631636550196683256815117555161375849659365,
  .ecpp 90239076488249662859174127312351972042383712190119924607198962997404679190315613511621025550552235224480217852515520383212417464578266243 61355570968330945606707213246988829870753262489142054181672008384734469796469809102092995720711994275791825718632518351584292631219291686 10824021816137409451413433060541895899707604262721394585381684590688086800874668230854988630290584442367811194916505439985389265953439043 1 2441912898132750799502816026086560233679951012262736151419590892059753771915021503440921007013214623689688459504259464370277824275010513 23014216078682813 451 32269717465481498074664623270497823104528426738096369678743283673078563470874243329495815176339976696824090649093890575776841458514814642,
  .small 373,
  .pock 2152211 3730 577 1256404 [(0, 1, 2), (21, 1, 2), (453, 1, 2)],
  .pock 115085161342280847590880697 2424113882481096 47475146351 32228034176818559183148777 [(0, 3, 5), (2, 3, 2), (18, 1, 2), (46, 2, 2), (22, 1, 2), (454, 1, 2)],
  .ecpp 98034300301088689431386255588091678192169 66502800204247298093805880983734705672636 72044700221267906268289704399045931122785 1 66380185013420214404735186314006168010083 851841359543475 455 63442616992036734831572835064248194145844,
  .ecpp 1729428571633210924022961590847734737979979736050098599 579662918937216687624458615761996576489493459992776191 1159325837874433375248917231523993152978986919985552382 2 482422775505361512474064291762624253049027553572699899 17641055899024 456 670725383440036327615423972481048826847603168175449410,
  .ecpp 111140964953601066985451136616082050915678388125921226794348381307 756272821903856300347888736011822645408507038571251509166435465 1008363762538475067130518314682430193878009384761668678888580620 1 42113946373261259503917934734659518842032203013436080122146054977 64264559275 457 108319449676709682068584807587524113949583438762918343909791676908,
  .ecpp 232863635267803370586806377586051844481948664290403731532155747715077385526166463 139823004522640972849446040259307947945724911971575209592487671342298610121977228 155591834718398748715744964082957367176484820851379056598751240854225519705035476 1 12975115330320632578740031758129021817829239582721477749441899152131234521108234 2095209766848964 458 71546447917140735635492714320359325474849027670438772967454380785879362747147936,
  .ecpp 10933402950546727102797660073653500548627122340272799315506394167390200192685406718502161934506693 9094408578175885513913828876895686784686158072790041640483409321224337841136520248740716448041534 1192475153687786915754111762207415164287755090113922871804818260908916928829953613152126662882019 2 1598711847930307316564263390845284754151431232181433813104364947329505688134137283423446350148969 46951955113012108 459 7964599850644270255035289040783705212235017739872752922991633676817528871642740615639080426502266,
  .pock 51349 51348 1 3755 [(0, 2, 2), (2, 1, 5), (23, 1, 5), (321, 1, 2)],
  .pock 1437773 1437772 1 440883 [(0, 2, 2), (5, 1, 2), (461, 1, 2)],
  .small 541,
  .pock 161761 480 337 6019 [(0, 5, 7), (2, 1, 2), (21, 1, 2)],
  .pock 2588177 2588176 1 1248632 [(0, 4, 3), (464, 1, 2)],
  .pock 117617115589 117617115588 1 34978903846 [(0, 2, 2), (2, 1, 2), (5, 1, 2), (463, 1, 2), (465, 1, 2)],
  .pock 11312562681661099596113 11312562681661099596112 1 9132928889268299560914 [(0, 4, 3), (46, 1, 2), (322, 1, 2), (462, 1, 2), (466, 1, 2)],
  .ecpp 27502705554025944543094610498710351 10889024271778696960618484158555357 16426918032527779488110526271940355 2 2198156188213293185786101437688899 2431164920625 467 24229653023220398626832876711437931,
  .ecpp 24158599671246263383596774681389627988325655707541 19696582314595671521066186209156016341182752499945 13131054876397114347377457472770677560788501666630 2 19859939477064634282687562115804502109382510720559 878408112386959 468 15940376652752760563983961896168724731069805010459,
  .ecpp 987609347437993750169948549220372851752737019864510752021753691181 868219480803463423956311363606104602504124548192265314574252508773 249609871389644365914224725997278784418504025506673292375583775455 1 712522353203774026768090029786549142537143435610359295795223258209 40880239785315595 469 501595537041630218335375306102007175763638472377829725418684898444,
  .ecpp 23285237199976284572785859491402750297400218360711422976827216190069449169522650193 2 0 1 15320622898959025730482938211860028330940635995231532879752267892248674215740596611 23577376277757668 470 14412360935681729322916003135937631453092712596948730579253752889604235009445999835,
  .ecpp 3061719992484545030554313848083717208111285432353738497131674799321571238149015933442805619581 1169544035868805105403606547240818376944693640939786332957611925792727432314062544500334414284 1800269354740718413787175647521784654000224238077770387682299550302342034259047007481158149383 1 1335046179277378024817344934918757588481813532123412528195371230249970273503514593224994560168 131487601616 471 2285077307898984136041024253035735868110101836743853978151101829372057179512204641321513781542,
  .small 173,
  .small 5003,
  .pock 10007 10006 1 8339 [(0, 1, 5), (474, 1, 2)],
  .small 397,
  .pock 34457 472 73 24897 [(0, 3, 3), (334, 1, 2)],
  .pock 32623366610161 570607920 57173 27782190664733 [(0, 4, 7), (2, 2, 5), (21, 1, 3), (75, 1, 2), (477, 1, 2)],
  .pock 32378691360584792501 32378691360584792500 1 31941223437426164133 [(0, 2, 2), (21, 4, 2), (476, 1, 2), (478, 1, 2)],
  .pock 3363260798942961552626922661 3363260798942961552626922660 1 1988025173772623370140962557 [(0, 2, 2), (2, 1, 2), (21, 1, 2), (473, 1, 2), (475, 1, 2), (479, 1, 2)],
  .pock 103157935225178516742172971858193 103157935225178516742172971858192 1 12584373939975507845860756220869 [(0, 4, 5), (2, 3, 7), (229, 1, 2), (480, 1, 2)],
  .ecpp 3345260743116056766809877642380683250420787233 723828347925696493403306858292896375822041679 1597639146322483251205497119655492000688290197 4 1002036022923889730547387593630907198237343096 32428535292160 481 1750172057813640560213828322793685591312638341,
  .ecpp 2223668068521425026796354414632889457111824557107503829810199 1500827905589736921646483437107464738069031549323838397817384 1741774626566966290029773762949272977749962551918393541814989 2 63016347000457071899831734143880495281938855621702555763336 664721897417812 482 1743039238010102310263436748114611624932723862951071250087287,
  .ecpp 153673044535022628705446000228819200767938517055449862952215043687845183 37964521800539528029238172069597025495568230755424672296818520204656656 75929043601079056058476344139194050991136461510849344593637040409313312 1 80146225415954579033202426796307684202908704800324490093005948803009197 69107906306 483 78953084014375296436573659784157570414815118885548870441755570068419894,
  .ecpp 90290765131390045808966984070109621379536203034193759979786979115127143786061961039909 17943204401871488995010934345859525431634917113649306593547535544873427950906516808323 54021194246292000596336907151182574368691957162930328784659040431540285196562676091067 1 70460240394300676587350625696171230899168020569317767528496934662094016046467326029677 587551092025202 484 89684601059555831743420672695266944383101830268962080070764901940178601751863021728430,
  .ecpp 13685768651095861246097976353043578017072709712743194323912261603136816583409373311983029122700567 5627126253027958964469673363279269825180038268028512920314840937177209440722755453643465615428185 3751417502018639309646448908852846550120025512019008613543227291451472960481836969095643743618790 2 890894796743482768606364556610241843952505588003733780313281890288430343523010948535251178477994 151574401116 485 5088565516973525524019394890953995997815282791064631204452763082596684203040646734840247007238039,
  .ecpp 707793302268453368927512216903287948703461318242085323589533947782255772516327848704207959102374710722319 350072881150147043123683948574102330307192562600621837202563510016214720491945327861028042905654529888332 438722861650278687671049425663497717416310708984409735927259278272256411703657396213480521806965319717041 4 484011610772921841635901880328171340449354291873779296350718279742895745435342820272387603329093261609919 51717468 486 560129828552541014314830798426368345568077557649258382911223174658374637335113524151622795747975792313196,
  .ecpp 592410549169873837040834554894934894736692448607237825511098742933283701590764051996852891338499188591907579760371091 321284558580402741989557080752151720496923119217098880094588618513203450934004787971454556269971813152114952409973848 214189705720268494659704720501434480331282079478065920063059079008802300622669858647636370846647875434743301606649232 1 330677547756541733070369956711158279025204504852003407286644272177569101688849430280100251752993022238728484006056508 836982417425 487 374940253500443296250555322816248996754899656793338673562337582823592467636764376313445884874788942341705841798491551,
  .ecpp 332442083566252894269656048603015447982636854069531262697354582877665624295015454568572629770759845695051913378138197294113544746141 8968430867442270304269901696333585542778255288926318361613414449494862258506890731147161878396341817006108600275819772767581336794 122771935678673991828911885129449930051249958408412178714602746891881691109681005831053759094781737654358782593080492128394623364439 3 112676763522272034377009095346802305263976137083061247949990800479652800465357690489052420660552925334892236068534123282566389721658 561168405984825 488 222079836554368819228452265923203980957182407314040648007330197817173442265644288078379980520541903127051067440114982700593370358153,
  .small 1013,
  .pock 51318887 10982 4673 13878287 [(0, 1, 5), (25, 2, 2), (6, 1, 2)],
  .pock 311916195187 311916195186 1 122489218697 [(0, 1, 2), (2, 1, 2), (490, 1, 2), (491, 1, 2)],
  .pock 963197210737457 963197210737456 1 209154149537051 [(0, 4, 3), (352, 1, 2), (492, 1, 2)],
  .pock 279327191113862531 279327191113862530 1 104339236063014270 [(0, 1, 2), (21, 1, 2), (228, 1, 2), (493, 1, 2)],
  .pock 456630031260796176066714523 456630031260796176066714522 1 228409806807654520906078571 [(0, 1, 2), (2, 1, 5), (5, 5, 3), (18, 1, 2), (228, 1, 2), (3, 1, 2), (494, 1, 2)],
  .ecpp 3571209706248897396628247370876264307007275600003 0 1 3 2681285912245183059033547717274658557902886958167 7820794651609902673452 495 80759640858794730088363287567365695711338429161,
  .ecpp 9582337650441305851195578458027431903736019253793171645858542787 5525230568737154599073494092798448416046849267337860168041307138 489374495677667782317136575856488309452559760294182896741357163 1 8892666465739720448291840169668892425337255222822287465937419212 2683218975820475 496 6440860144922166771968608189499659529568886302069916768049610482,
  .ecpp 1533618531851588822291486690163274654285013868351275680753453807845299528242259 1115964529163275880224597737018952898716863625852162704223018426079931203883178 232770175491654312719236261291543714382904461117683242564194348104854293174699 2 249836777545614777569720475335769385841744487120854572245823338696105833256603 160046388240239 497 1371059891824792630063713516563562892546410982629414457740743201603942874271773,
  .ecpp 15032105571614956565905225692930671605223933042191216725918705981119143686302985023351828855117 11015597751078477603634497043611716938656853108366253665123920220695791569197699911109163069476 7343731834052318402422998029074477959104568738910835776749280147130527712798466607406108712984 2 10062910770502714057045422150108858256600615061191873952033784026717474232784981256603901937740 9801724000730608 498 4693313674281056060856054081664467250563025188657742701005882021885188340851190770211736131621
]

private def certC10 : List Cert := [
  .ecpp 31903676490304597847185685736169548906931858202641803975680844768196795244879691985828019781091514964287160927271 17890690309186334252348528211716039909281058643265746777863471766420510792475100689651500642543537456432243360770 3877704128068070657511370687262530911630259083889689580046098764644226340070509393474981503995559948577325794269 1 20753434950776884241998424775130932600634363317424433661906457293919459138110867501179201989329842267403427218815 2122369107794728182 499 2221449965266509822939359004962807756641898020956449325850293545215173739367927890722621148462134547810729457888,
  .pock 110477 110476 1 1030 [(0, 2, 2), (229, 1, 2), (321, 1, 2)],
  .small 3541,
  .pock 11743 114 103 2263 [(0, 1, 3), (2, 1, 2), (6, 1, 2)],
  .small 227,
  .pock 14983 14982 1 6270 [(0, 1, 3), (2, 1, 2), (23, 1, 2), (504, 1, 2)],
  .pock 89899 89898 1 48162 [(0, 1, 2), (2, 1, 2), (505, 1, 2)],
  .pock 53759603 53759602 1 16835980 [(0, 1, 2), (18, 1, 2), (75, 1, 2), (506, 1, 2)],
  .small 1259,
  .small 7433,
  .small 1549,
  .small 6491,
  .pock 20109119 20109118 1 6503220 [(0, 1, 7), (510, 1, 2), (511, 1, 2)],
  .pock 4484132445811 4484132445810 1 1610523856177 [(0, 1, 2), (2, 1, 2), (21, 1, 5), (509, 1, 2), (512, 1, 2)],
  .pock 553261229429052803 553261229429052802 1 380888754015929775 [(0, 1, 2), (5, 2, 2), (508, 1, 2), (513, 1, 2)],
  .pock 118972416197591181421268837 118972416197591181421268836 1 101453601793198724467969014 [(0, 2, 2), (507, 1, 2), (514, 1, 2)],
  .pock 29682639650093023169912929159122187 29682639650093023169912929159122186 1 3615676981478719563590012356185288 [(0, 1, 2), (2, 1, 2), (502, 1, 2), (503, 1, 2), (515, 1, 2)],
  .ecpp 851492902955596564236740981543384123573766461729 46260335572180118145340805704649042324572868568 30840223714786745430227203803099361549715245712 4 209412426243605988016440390377101408037597224759 28686562684223 516 57030595811840381790922062906874085750698585485,
  .pock 12793571875816260061296810944843708903528023645371123689 12793571875816260061296810944843708903528023645371123688 1 8021271863691774735712990870760531908906237534941740182 [(0, 3, 3), (25, 1, 2), (501, 1, 2), (517, 1, 2)],
  .ecpp 12554855586900867232463625329774493468462888559180611569010662222481764593 2 0 1 5096127613567457290133125629969115160845024983648977195989064536115801004 981340919390413620 518 9565136188689856938252183563320918199371121964076620127278666402268791559,
  .ecpp 446698926797525733283994464723773897373051547730509482206718754667074636645528022516256487801 2 0 4 293910962767450344692775701911374138789706852172787548958098829725108710473950063474358382285 35579774192193012500 519 298267602489132147546362883797914492409424653475625232728647154367947133220258871543516235877,
  .small 5147,
  .small 7573,
  .pock 7000731808706173033185691 289117520401710 24214138939 1634451098567268145988542 [(0, 1, 2), (2, 1, 5), (21, 1, 2), (5, 1, 2), (23, 1, 2), (18, 2, 2), (6, 1, 2), (521, 1, 2), (522, 1, 2)],
  .ecpp 1153909025692824551799387655322399434409910629 739513823198307805120319925266597998477462084 216745747135860705627501463473864375030009026 1 603122794333367138747063816227612183867600085 164826914845932665300 523 1080826312795703104247350561815657369828861613,
  .ecpp 931032758848603194349142675901777043122768552124499183891 375942662539579823723538190313274026169126139387594029780 501256883386106431631384253751032034892168185850125373040 2 528145416797580631168548817123637667235235954398830311348 806851093213 524 25883313663317179069456802306083391016146703860469402926,
  .ecpp 268410485007431134736182554865455795881864125963017918519109882970280327247 130072953167961253432166300984146680009711919211145445713265541100504706692 260145906335922506864332601968293360019423838422290891426531082201009413384 1 225351290393882731705795868767385842338624383847750198386764329373679860247 288293276961995508 525 224049069051676767152301972779002457463554549019351448008272905385164506311,
  .ecpp 61347979070729518831881248967918896798761468261481958962857384544307399660753918445171 0 1 3 51326932913214640399384955720372106294666035872305874122514142477600120308810889133707 228560292900 526 21112230830959501876136510226897149646288443318539960301720217390644101347689060233719,
  .ecpp 28624020537229717283244863695841661789309459371299941322398704536965075971940465647510004529654547 26712212115448140618686765192965409795960404570990483274891555439876499469176352914095607195577423 26074942641520948397167399025339992464844052970887330592389172407513640634921648669624141417551715 1 26192592939554473309303815581092497637385260432847201637310547596412070353747638933641594439712687 466584571665 527 12085892630052804028259363662072434038240789657992706103231805253949763067683492460267580924989777,
  .small 223,
  .small 503,
  .small 2161,
  .pock 2173967 2173966 1 2048573 [(0, 1, 5), (530, 1, 2), (531, 1, 2)],
  .small 2939,
  .pock 288023 288022 1 3972 [(0, 1, 5), (5, 2, 2), (533, 1, 2)],
  .pock 808651 1350 599 410204 [(0, 1, 2), (2, 3, 2), (21, 2, 2)],
  .pock 14555719 14555718 1 5378521 [(0, 1, 3), (2, 2, 5), (535, 1, 2)],
  .pock 705289958318867300063 8384763707074 84115663 339581622899147858554 [(0, 1, 5), (534, 1, 2), (536, 1, 2)],
  .pock 4103049505729202835128176348597 4103049505729202835128176348596 1 2652141338850221657609425452931 [(0, 2, 2), (2, 1, 2), (529, 1, 2), (532, 1, 2), (537, 1, 2)],
  .ecpp 1736193287345252934018601912491400719985853503717 5 0 3 1070960587460742754316938392676151947614777160255 423147048291997858 538 1615881294448080443296577732407072729228846762443,
  .ecpp 617259446970266735553233057523927352836134213663123429459622516229 1 0 4 607128591469558362779756902329421237652730099688263824069981300190 355524613226730452 539 193268145441909508594373362999199303866776399850412974687398126129,
  .ecpp 702192186736287939651730586831387735093040790763717645746160499950247645145517 679359905428807254898326475130813672424163539084363464534693332791885572736288 452906603619204836598884316753875781616109026056242309689795555194590381824192 1 653837620356742331206574871227410335104885901163980592497103173293855304555366 1137596500439 540 132388989328827127897510187296613578542366520713833464614757679313861804227868,
  .ecpp 476023855830960945582261780379810529554919243594589769111339438953056450427551578613406163 112350820598457549852096949075812954899150171448659841687172909049829434765876769103457609 308475712741597048330216525561020783050506643129743045286677025050791396497019551675745533 4 175396171714095660972095293842470346535977370437108579878501420710090969220879946474310783 677911068825 541 430425660023443932749668969979083552725172838315575510287462853605867330354776317180731929,
  .ecpp 14429357932102892570413479310412154762985337281007115347341599291313677017641125384415639414018427 4417150387378436501146983462371067784587348147247076126737224272851125617645242464617032473679095 5889533849837915334862644616494757046116464196329434835649632363801500823526989952822709964905460 1 5934932001065233037570857059996151604299463873519729880128548985853364302494684945617053291514434 30312258 542 6360046765783945071175342501032239311521362685626199096006181026756969969881521749143219247421670,
  .ecpp 1343521018915027374399532871726440688113153920376945661152470614106027049461236225453089557532411182599822417461435123 1067826175972009645450177045210880721370543445036946393495151215324505715703735364206313803508403028678821071433710849 975927894991003735800391769705694065789673286590279970942711415730665271117901743790721885500400310705153956091136091 2 470452030712545246614018398803937726096463868993528140536454453252859033064055424106198238164131021446551193016620467 93110242689726287552 543 1168246970031708065242625514024630223552745954726149337763049381693488319717715092437732664166109345316613379504511441,
  .ecpp 1408247264568312971318467467151214076527715766585958760548629951589334595777425132764414045600310629600043931884667349772832713172757 488056854566301900538536965439783335616047813140667778750020762007033577424190039394158168349390974161802542166595461033416140983212 794786991233638924131847132676926915919937130955764772682890491867800583541935070517576794099697525974549672072619423946554998379727 2 1197578652276919201268280107297511672281130760858518527820365005158463017684312570479819404093682366455610031908533047901707860933930 1048176578365373 544 338331716755794864408160306133290291167802963717803201950197427088935546821449893566955491755895904669184804483264220778547370950064,
  .small 137,
  .pock 272351 650 419 192940 [(0, 1, 7), (21, 2, 2), (18, 1, 2)],
  .small 6869,
  .pock 33529 264 127 6830 [(0, 3, 7), (2, 1, 2), (23, 1, 2)]
]

private def certC11 : List Cert := [
  .pock 5766989 5766988 1 3225108 [(0, 2, 2), (3, 1, 2), (549, 1, 2)],
  .small 563,
  .small 1423,
  .pock 26339 26338 1 3339 [(0, 1, 2), (18, 1, 2), (490, 1, 2)],
  .pock 696746304493 2212476 314917 242964831101 [(0, 2, 2), (2, 1, 2), (5, 1, 2), (553, 1, 2)],
  .pock 13396742522358298969 13396742522358298968 1 13268480322968404395 [(0, 3, 7), (2, 1, 2), (551, 1, 2), (552, 1, 2), (554, 1, 2)],
  .pock 970103432784211845261764866665413 970103432784211845261764866665412 1 101772301173472361002395480729281 [(0, 2, 2), (77, 1, 2), (548, 1, 2), (550, 1, 2), (555, 1, 2)],
  .pock 10568345600888515210755476928047675838521 10568345600888515210755476928047675838520 1 9147481657347564249368112142494770621138 [(0, 3, 3), (21, 1, 2), (547, 1, 2), (556, 1, 2)],
  .ecpp 49860685521854890833266313716328767318177027107872257 8777100740130924467708848644665501775488297202554064 17554201480261848935417697289331003550976594405108128 2 46679598122735189105408566840245926461689723918260684 4717927233347 557 5699269846249443307468671223875820551043102672081236,
  .pock 4180519316894401467024380807231869167025234660832441515909 4180519316894401467024380807231869167025234660832441515908 1 2219147011796974590603234670993106562443329540393196775438 [(0, 2, 2), (2, 2, 2), (25, 1, 2), (546, 1, 2), (558, 1, 2)],
  .ecpp 4385223828784621309450839989130357012889655993458941649726085394095126903 30049723893692194342758497159982786402822596016059511122725189779329156 3023648298835388187443088316620180629935845982359492803559807561994515122 2 3598604026652863098481487580239158950359927177736131294662558091453334908 1048966287767877 559 3361600483448594768992296060151350854751160182963343413514705829909129631,
  .ecpp 268502676930372640386941310993521650359032689062795623788988181460707575787948162874939 183071198728686617236071703821543327222573355345657610164139178613058178776351857517819 32546573509000198028400698883188334695371340542839865513096725255136260588251850720233 3 108206057421593694555888705883352074382552032245468765813922121360480049383294820330560 61228956015408 560 131591864720266807545668379342417235763972127193454195926072234927435327906585930140307,
  .ecpp 103903996324076927796881494696565616207551765871452234138900990405279264692873992921562597144763027 12404513373442552673309103568905732149203785293211156592679000571553136536400780890929583754137198 77539006465012986980127065510314232237837034109775593821053327317888267486183182541661453932600150 2 11699963918680892273130997534883895891918343617166042232222116017182931343548771029842661693581462 386975644012 561 9695108763526038068917937057813684189892016176306594909391451596314000471708726106451674724004989,
  .ecpp 2409274991402365881919352104248724810410430002596978977657840227856505939421774091290350085324369505123317036401 2051345543531087047448066217372933394412818979408219050447047362289753122620819986384722084807171185552336893426 1367563695687391364965377478248622262941879319605479366964698241526502081747213324256481389871447457034891262284 5 1214707804121131488023062612399994542993652809889109681884511303367872214881877763677635486466773112774272257634 23187510361852 562 730207729933281309026239279705394321077088595841228548304227332738101531076457882066479051763311195094772336962,
  .ecpp 910934478975010016541473470447855772214896378271711024269192278480305078036040886787151072711035293270413281478324994609554524817 1 0 4 102306221829289435398036343289068327597840886156314148678325779517111427120144797591892589226060948359549797035054714326452416796 378094855184954496 563 660777112278285203255325362425148716111001731174665507059155243022534386311689170951338087340617357110090233654630312266622043485,
  .ecpp 466937159244295655819290069449936176929303037003674002688607436955512420202686676031927878382423914429060787555264916721081716946055901421253 48172746382026427054821708522307777004079023137757303584571076937539800294753455376347667607746868223958213101927764295736429204340300824934 64230328509368569406428944696410369338772030850343071446094769250053067059671273835130223476995824298610950802570352394315238939120401099912 1 194031083467149938136957457540930440589570147959090470521883036678095335501790445207609933801941996850753416900970116797149884015379991234482 512591377340 564 185572375024009225490200880314959456846545594466411891770673208841753802024749638449717838924461406603596848285447801420752382794499497048776,
  .ecpp 770528026755955583841596990354548430764312639087537747386672777278062708044700233638947339218210050697173341123684832988086685654646286577249033851 207276545209204426062651821966720630498002230397817171811619577513396985789802402031529693590863522409765928021576036944163669825226486447681026638 19526051360287373469670099170778030409232094167910313286601844258508411704836458162390478381748012980630123654206438262855997882086553071158357567 1 372830031726668569050259295151281569364566012487723916308181096618089508124008341966049851016310106760205468189761941526373266706565861412250200440 1650175 565 431758159260874396965913079327610514590681592080346448934867849715176488562255005638857567109775206979903832046801191387325363758515624526962418844,
  .ecpp 294151587441498273898077689285544317923120231776380883691295295099564722766808841957498972298772858648196312604117003135748769440706881348262435674311617508173 4603262133240822093116077364909875155536000731472411028824014695334499112456276941121898203664805190781474222782730768499540784486985202678795177359266755198 101119370569326639361436614671788022744730744413108568582981108163411240330573798613247589568700823009919753683227488224249283669893617251206675343010050339523 1 129273123182034146129689568865779629071784023024318197178993742117651570451954523461385281789236874822747313121012048784963953609536976266985632374634312928873 381753261695 566 5433627335187643749316165292406970025146735920746591822186992308074907555983366609575383397630476571661281433973196444054979430634033867033913531570714808818,
  .ecpp 3186187635029771705229911137870887516347838649112621139396768081915923969288846812512717856186790173236643525035516676039214148496162907228579693334241476697033723039 1474831430650172873037409725258036062379170834466605470081574758805644588708986856708734992453115846709786350267329334427988888303197561500212053852411393466731060994 2949662861300345746074819450516072124758341668933210940163149517611289177417973713417469984906231693419572700534658668855977776606395123000424107704822786933462121988 5 405641078061275877945547495109193158020696864767650250082800604892968581791787493568144781828281345182014396768032462027630127260457227097940577930299833970030342522 10831788 567 1019729812322600304866126562761133274991699648759356068524128298094813498853307711835480883981077993802506345196453141056699357582175344101974967560204092120763918237,
  .ecpp 28491497361949715524915531813377600840530440340847316426634275806642979534099636317643538793190793117673735566082090246309770768169472313335718908450439769229252199396548256593 11498150295614514411109847389103100141380220022582394526704565199507141711181171793176232750428284013705833192435863157388143030646903213780293173171767265568169804879347465987 17162599317726248115711742197194600374430293462004035160014468735219087652153993301332001431349120381695133983651272187028685609821092913632101751597991433455197269718414396189 2 4603339202621695696919786586788252766527038506570857270763106731486286817527130991934603500800137911698820373032374740581981426018491331844040798328419489414693903618601967314 8942190676 568 14431881117079727816577617809351755378689055609696252886778019585945987960318766116679386663649211720682320311151802466247470562256056341527160103304585282215240967677949504160,
  .ecpp 2667338455749574250052823533205833806876143660673840660890765803485768616481687893383432908254209040225623974894355818418034753386599544169380688485477547982536397006814020460241482790592813 1291728092154792058215356247686054805046510413990719407557085597171934797422038119934062266705896016193813826926849750827825667862363067368572129237571889404683954661912486902472356214332061 2611416941456247494304749507983351009020728438878906097039702730724502602056613457706560658359264368333626427533918273909779141612017271214556401811921701867090738551487989356710302549307019 2 766721904305728528738174905473528536842673242048375429767181525460470878297782073659140234449111775356205161325810534607472361557994027387103645892965440231204974420138979793235363603437539 93618753056896 569 2666794866674560043060561076854143477965723692877072356284265996148468576680953212466031605632413122320500040315669407502629287228078592809060359913267635556663509252349461475410660859909553,
  .ecpp 53346769114991485001056470664116676137522873213476813217815316069715372329633757867668658165084474724653127542695770482335815099733586072290954696179634539061878486582663563026776227444712699 30839201475393012918291396315311649399911695891081596796150584049799310246807491833649697374445795609202663921377685546952724748679403015461177661299633200300229139104557376290431847887758121 41118935300524017224388528420415532533215594521442129061534112066399080329076655778199596499261060812270218561836914062603632998239204020614903548399510933733638852139409835053909130517010828 8 27500629260668298858160934714706039098264888707797747405860564785031946042591052794724086516645177533067593146492077426607537301327900019776362394420073380386461777090458315837987464192826429 20 570 3560926027839595143845469726925622421367259670646088784447401590512854215656147861212859031707323435236338881622501779427467261101908194858585792579325066667263515518362036464028653709148782,
  .ecpp 10372212265681025313763924590167734677301896101373423580463018685619443772335319212577059339368716260140765221117144835807516950143983994303321843365712949017470884722395568679202297188410761888758043 7194660710251162450160433364327699361627083017956711930576465599147256595137623492315816267100675631039183310038205741988323417762777471581322819962022377244109412612728720865246376344016822896510614 8253844562061116738028263772941044466852020712428949147205316627971318987536855399069563957856689174073043947064518773261387928556512979155322494429919234501896569982617670136565016625481469227259757 1 7190893903071873367956353186559439200137870539092498923016049976826077164186849367179528896197045727899479708950215423237960949824554662507405055669213536283247967311862206639684299166709130330339553 194429999 571 7701122003459132324154879179460061092171733315486035646122929151079107355487879829429826018443818322901530215039871196149119603157327486936031582898011163038957227352853751826549235750170334220726887,
  .ecpp 243445248802517700237181296021501820817278265510792584500256976387446728054411852382387817742289141591057380501987110684573142019862644883394532383897454168220666743085989948449886341579724294591317207447751352374592504077 179554728696071460847589349386174678537911096510605114169634617843532640658537415697304391069661577540835747334711596010396944359330003122719281702851453294583704933007439715503382182364336411637078527874955601328245816811 158257888660589381051058700507732297778122040177209290726093831662227944859912603468943248845452389524095202945619757785671545139152455869160864809169453003371384329647922971187880795959207117318998968017357017646130254389 2 113970062455185391573765717215206623354500878231710950849415194079823008788180421792039756854084720539802774331948075431641051047308110142772312223471017955372287256623123154798606511528542210509861376156578254478391763000 23470908863677542291791 572 100292811989078214208245398793508720583944533235788192183694891183771881549451970290009639201575772037294232846834308970793735578902253176944623289226228835476839292220489420877291784903242634107911039885799287965744054616,
  .small 1511,
  .small 1783,
  .small 1109,
  .pock 55537959227 2752538 20177 22032886355 [(0, 1, 2), (25, 1, 2), (277, 1, 2), (576, 1, 2)],
  .pock 897753227681583907 897753227681583906 1 379325790691713354 [(0, 1, 2), (2, 1, 2), (574, 1, 2), (575, 1, 2), (577, 1, 2)],
  .pock 8977532276815839071 8977532276815839070 1 7596349503211712042 [(0, 1, 11), (21, 1, 2), (578, 1, 2)],
  .pock 105755330220890584256381 105755330220890584256380 1 83166112698204700122836 [(0, 2, 2), (21, 1, 5), (6, 1, 3), (61, 1, 2), (579, 1, 2)],
  .ecpp 743150335126561701649185125693192699 351586952807765440388753151086337909 234391301871843626925835434057558606 1 259785610596584841419580656919842217 7027072144490 580 447700452588272183556760775405917629,
  .ecpp 20483968490488538908952312540052903344712538101689204826289 1437847325451476962030282405221793596653151327144710335256 5633353990416620701278343331904576722756465468024421296789 3 9366735996888916147893544224188847389323616598348096987857 27563694076784653380876 581 16566515523689679825006075856877247134100056482880103087275,
  .ecpp 5216093514264201148067065942346114175090208019255153746019998067237 1604149625978062500544288153004795603349836369162797549712131336168 3877564006058817050081406184788432196163184498635447981622841137303 1 3946184263675924380802083253909030667706234337160378495737626077711 254642723 582 2514296544703663753497464797649064055616395601363414718602964297641,
  .ecpp 35433653328573722930525871597442971892172405982132205686383487388739413144097 7216895780199477874709483916747536818413540189383134980335618800431320497517 16622481629657559559981613143646015176333162120299491882351574996534018046377 1 3295609851307076185242787201767079124265148161251919583465430037478744289866 6793139968 583 29734183683908210779942154995860815933855550875630363603352953731101797586102,
  .ecpp 123493748252340554824909968276122412240043113927488970804499907281376779001905637407837 10110599272121448933033564654185460651231599970671611644812857906077631029395783179586 89069565016308002505295688620205248594183142598773721632875176791636273354200947058282 1 116502246907935567543826349685424929168128823903974940931072341830470031043350045512021 3485210715 584 37858314969630849869655848255781094215060076038486604441343597133364423228191156716012,
  .ecpp 7724762468485542800307577625574954388048753996739062338720467639146938312795898749284698011733493 1 0 2 5664777181658233103441825027845673416161938817331273147616347565427028828954174439302593322969953 62551850420 585 7058290007443134118110692629818207344759621825525543084366458469894592975810371115194872125082573,
  .ecpp 209330399606483688040585832059623004020046339780454568031047347525990624362666863932492698730976309910114648274801 171907982215990111063127140460163892716466184466263073333734885985815741516914431238675922270262317206360432278335 184382121346154636722280037659983596484326236237660238232839039832540702465498575469948181090500314774278504277157 1 82201320798114500003419118869577533525165669520803355728070057752877106802115975069275479753356406081451541931015 27098619596457752 586 105114731655528849971798246258119897341750706483740073107827778130393232429770483633486663160689639615599216149910,
  .ecpp 559390843408254689639255208401310289508131303889655727727063640436661813714018562329708073548227378133667630158442807040272601981 218725815985936495620552809486775601427737942141505146155348011760716092047982195599094081663962739598373062316961669133448037782 145817210657290997080368539657850400951825294761003430770232007840477394698654797066062721109308493065582041544641112755632025188 1 43950759608102384483822253472154946743275231381420768808199874879677689506081743859712921725204208477948562930255171175572684236 2672286703029484 587 88727619848781937022445601800749854044569128066512399099236890616032264543458207969329908523638085746195880736023834190697659117,
  .ecpp 6859356963880484413875401302176431788073214234535725264860437720157972142108894511264898366138661362501454854673088469744657493409758112067 4620610044472162031192126637110182087434424021240267520900872712518668641473789777017785861776854412098427367062782004232281204841739559801 793954375021279882836283990681310795598544602648269925647102568293121713612895014256891119138349153898466626484158512906634972091240335845 3 827258176040717683711306162335890525787992375311045087991208241249203390540723914679634312223016927536170850544829798834736108365753167752 12262190282 588 2047475497457003691478461211031733229949356663567241022762068899701158952640192571439272222143341954384262437559297638956621189021049963623,
  .pock 160081 5520 29 36110 [(0, 4, 7), (2, 1, 2), (21, 1, 3), (75, 1, 2)],
  .small 359,
  .small 797,
  .pock 1648842728839 49785402 33119 1338070202810 [(0, 1, 3), (2, 1, 2), (228, 1, 3), (591, 1, 2), (592, 1, 2)],
  .pock 123527847865629148813 123527847865629148812 1 101110653613743685957 [(0, 2, 2), (2, 2, 3), (18, 1, 2), (590, 1, 2), (593, 1, 2)],
  .ecpp 4634765098974194005154164229 7 0 2 1366208319612064385045182684 37520002 594 4326869279210580185446220430,
  .pock 9269530197948388010308328459 9269530197948388010308328458 1 7724608498290323341923607049 [(0, 1, 2), (595, 1, 2)],
  .ecpp 16720598071458608196406593976410322557948601 4036546966561585522099457296501852729057403 13838096692013462479004034181941450191337336 2 12384023869084026866880244509166749574116000 1803823679776064 596 986644551901076225145619579193547582651208,
  .ecpp 26855149196802990977481020001156218716559726218257593 21631596845727794815333049913647641983003557884059154 5469348164884199551061693275379688416482463183286905 4 19569501057737467049799357212293869499265685954536598 1606111760 597 26066563174864316989009618026663375947289940978713837,
  .ecpp 3161206432289780202710457854455329794889489468997825015653899717 1016629607384443687667938026324243654783280555804543119738146423 1731488549019555859348777969034605701485350193535637085043397521 1 2525195352456212027136622169701113797968925182008667398617858896 117713232912 598 1239705470217476475592507054069628029987146937325654575230356573
]

private def certC12 : List Cert := [
  .ecpp 20682700052253846152863839594321029884775791479144392738259706844424866809 14146230522311943548040313934520074121479042108669791615206628999854718182 13723986197920515718933259749352699793861534876662218553206312576094162500 2 18905306291136389623911220634866968827577855198733685502163169558047669675 6542660372 599 13547363569979825340003842861733778287361477821554494784622648623543776766,
  .ecpp 6458340023580751407562941369579674343551466037723704045051314868055531062138566662867 6326537165956654440061656851833150377356538159402812125764553340136030428217371424834 1977042864361454512519267766197859492923918174813378789301422918792509508817928570245 1 1352461433769597668970228750873044573566703813124831106872554654629159644808943327878 312258071106 600 1783264936283000623883848135614340465441398073734009291089165466406643194654581849435,
  .ecpp 57756675496239012952762613978240332182557495466718229830431313373424883637070555457050410318773 27751521349794793694533832314116170073769217607330077523036965621453833683519342237089674317856 17749803300980053941790905092741449370839791654200693420572183037463483699002271163769428984217 1 35134483406561694828346070727721875634497070633774590082829027250145833684425221042572931267506 8942959845 601 424781502126562603649010660485280216803453964442296039442249518722743557837235585252009688543,
  .ecpp 23389779576526080530029005130016352147448857309113056992134835347034019051103908490247469955405361974352496943 6426241299785401004136946098578036575405900659896605928433671797408732507073996680582754757020297578202006220 21420804332618003347123153661926788584686335532988686428112239324695775023579988935275849190067658594006687400 1 7596495772681055221864867500503422008099508409389961808668645275421664937718852393081781032269008980509479491 404971016346832 602 20818892069015280657954122458522846649026715816063836698984794952847389212954212333376062527808510954283124024,
  .small 127,
  .pock 34763 34762 1 3728 [(0, 1, 2), (5, 1, 2), (18, 1, 2), (353, 1, 2)],
  .pock 60622324935865831 21059077770 2878679 9322207692250687 [(0, 1, 3), (2, 2, 2), (21, 1, 2), (309, 1, 2), (604, 1, 2), (605, 1, 2)],
  .ecpp 10997753472064865361981780751 0 1 1 10515220812951286993545312751 181414247700 606 9945788629047251563182298254,
  .ecpp 24824404707853563621704668649384636213 5300371040183649067695319283632574969 11808382262740287252365102405549928717 2 13446220587186429644358207950635113332 2257225057 607 19537095332944032582192482786389950641,
  .ecpp 12717803729210176632955587915423501334841037427547411 7232020248457002694002059739239951673880103518905792 4821346832304668462668039826159967782586735679270528 1 12197096107450475213500568606722181708091358695592645 512310521798201 608 1392845038816062614664699148925505891962986524022286,
  .ecpp 1929800383744196035782738944795557793438255824407973493745040019 635214886468827013492492144690626640406601264184558313824326652 1490219976539834696584235841186021451688220293715402249680782209 1 336903146834232918262271571278866237083016431861203481766791068 151740066511 609 1335704936976348706620021988979649775006349978688555914745587400,
  .ecpp 63857034934842616596250338217275849548718924939941727235941800641064597916043 56945522168365132291927087398139639895628778740087018443367272809429042989155 33356006267925098658402557719335620161692421693488206433861829985195658708178 2 30499638796807956209279199800329004213843892666494401647604439205254825521108 33089969031381 610 57246146430866815070093833367319418099819268070686116211070806323254713342938,
  .ecpp 141665103825152371243710554130175844384356507832111233098491271938380953364892892121157064551 125798344407605473597116703854373269152478677628145337913708916051660772314753626001235838488 67620226543266848892939252843097159968926633546937055569506944467020108464242983561524676257 1 92139258968112220231019796676326855720270769279568780734582114772192540821663527143486898201 2218472936767300 611 35465662660176814050262494090338101502082259674090451162675045665291531150944675758672588882,
  .ecpp 7584540561105412031488307351351718568792136119125748775049000739816277832597111740079941224363046423 5165178376311194030257420694476364285913088601943095548293551813459724798088699030090999917341465590 915272063838992009675511345867003334344680361586814107179367629034390587860095440034019536773294919 5 6433928411745800338756343965658671009851363370357690559101768603975939092056904639591765456548133111 53538524 612 6483080355641762825690764578164664528225795662991459417992669056070272308945481462407759305928000916,
  .ecpp 276591267829175076718137072585304549870815793716754732679316681368605786228380964665843567221627990071311547709 27481795060353907353183204235180396536780114214299842984230777884598592294607383258911789034070573112373791345 128839482690196902043623296508675378672645416857984701538746597635666718468936832567163574452636760840268904363 1 256395015863816692591956626200391055552122423731481653807872115973427170204043846690961895973274679962804434831 36467768298 613 11852800296344031491551001440510643198325668629424974748317599045683495551516922691999000499814607837830774419,
  .ecpp 178684461669052552311410692812805706249615844217278044703496837914086683543763273909969771627096035070927655367010963585619401 128258739514499015351986370752884069397569869349685690337649465487318617391323644652802567772474087593305935448134937121819398 77833017359945478392562048692962432545523894482093335971802093060550551238884015395635363917852140115684215529258910658019395 2 176886663297268121206144019530186939584790078322064359404169454822762360288499083958442798869081686678599612106659981718057534 646023509966372 614 125283910599136346973036609556704638495249007411872216730179025439337101438069693449531316170176912499151070390854201305453135,
  .small 7481,
  .pock 108529 336 323 93665 [(0, 4, 13), (2, 1, 2), (5, 1, 2)],
  .pock 14977003 14977002 1 9951687 [(0, 1, 2), (2, 1, 3), (75, 1, 2), (617, 1, 2)],
  .pock 3585374702177 3585374702176 1 3137347900019 [(0, 5, 3), (616, 1, 2), (618, 1, 2)],
  .pock 1462832878488217 1462832878488216 1 6675447421817 [(0, 3, 5), (2, 1, 2), (25, 1, 2), (619, 1, 2)],
  .ecpp 61497096314665007270818076921 16201461366757757017543908922 32402922733515514035087817844 3 5389716850234206894060094779 42039727995600 620 31313880728082400469379253851,
  .ecpp 24962280610505770442561623868532116324825333 8447974314964529058383790981034986893425063 22273503283646866333963609899711402145500264 2 14643897616412647947666005852053708397939399 405909906425177 621 6700562185144110458619421926371723069712995,
  .ecpp 31774073515859211677282952416159766576787712916764268078284692128221 29607500648493032299052611263699723605495281331348853172722259180146 19738333765662021532701740842466482403663520887565902115148172786764 2 26970334125853970873810980973103467676596243503742957753910987670820 1272883436078616570703157 622 3758033317220553201885241654605841902898173642722178008110759045794,
  .ecpp 9707446260302043842727947174761605072960315798692357743640895784620523064818451 3587378526114164914532316330741201089950219174160369241055547272929270270609003 4783171368152219886043088440988268119933625565547158988074063030572360360812004 3 8891181285071769848019336258408183522250165795595197735059929739994416664286577 305514691261 623 1599907130618568198371429421652116365541531872848488769048422827282251503043073,
  .ecpp 26011165770300207632862397423732085258179158787813944635884422808840878410995465402693147 20188346649159767577882366035772976792991087013257210855970369132486905470958738705064921 13458897766106511718588244023848651195327391342171473903980246088324603647305825803376614 3 18522981847694355423712606918353355489097058095011910699566715068610930566431920754544592 2679506543 624 5379739189070547576789661976365927548028124554260295655050324437794197379240544383788879,
  .ecpp 121253296785055132210628998331901307849293052175954107980980734350044979474331514800545696516183367 101504827511032150052140936936073583311263370859361820071834375976932924259365605223931067694148850 81756358237009167893652875540245858773233689542769532162688017603820869044399695647316438872114333 1 27313174131821561006895198497669434445024902877153456688996754959976138072456665709368514860522098 4661586407 625 4102194257595240132904106086831930474403714761167262138522253971982140872381314369964337167421509,
  .small 1867,
  .pock 43597 252 173 1479 [(0, 2, 2), (2, 2, 2), (5, 1, 2)],
  .small 5791,
  .pock 752831 752830 1 493557 [(0, 1, 7), (21, 1, 2), (18, 1, 2), (629, 1, 2)],
  .small 661,
  .pock 23883253 7932 3011 17583573 [(0, 2, 2), (2, 1, 5), (631, 1, 2)],
  .pock 75757678517 75757678516 1 49046833966 [(0, 2, 2), (18, 1, 2), (98, 1, 2), (632, 1, 2)],
  .pock 53333405675969 53333405675968 1 6737177824828 [(0, 6, 3), (23, 1, 2), (633, 1, 2)],
  .pock 332267117361286871 332267117361286870 1 158131246900448562 [(0, 1, 7), (21, 1, 3), (5, 1, 2), (223, 1, 2), (634, 1, 2)],
  .pock 1832433786779318844611000858441911 1832433786779318844611000858441910 1 179098421583078605502015946785968 [(0, 1, 3), (2, 2, 2), (21, 1, 2), (627, 1, 2), (628, 1, 2), (630, 1, 2), (635, 1, 2)],
  .ecpp 3323268967425643116617124946750804848124489192597 473336591951132268949734927156533691973690671520 2846628100885271769677729867375914821381247023758 1 1422745592127103240407626092966788761223016519466 1813582019389968 636 1565906696667370343083810544829151261320303060308,
  .ecpp 119668901126186535580788460396599976842342818060988813383070037 7 0 2 90017410682570897225563401542068102882506201789665345649767015 36009393852610 637 117580431146036652134458529213588425959946495470450561457437910,
  .ecpp 923222211622340279132172246244414799135632585190229860074791960672668753 689693627580740235373816660851421772032372163497612552776697396543476418 456165043539140191615461075458428744929111741804995245478602832414284083 1 883870152272255837268677716544041977710990334716610167175581193663267261 7714804790 638 364839412099139012724566309848012649561654268793495673962874630441538326,
  .ecpp 1178304055735268782222359798731544271177114953657424014004934813772908645005193312473177 2 0 1 566049233888080253209843631137728049817116249873350831408943260017801026012420834374420 1276295176720980 639 58898260852561862502733086905358787636113993687992832266245956961489631771981329487162,
  .ecpp 29237572298476401703595818984782453431252459471987515095543161787962242694719956965887759598590091 16075407663263513639048613425919049979462420462302945864416770996638939653646129453481154433681816 1942162018700417049667605244703764351781587635078917755526920136877091075048201294049699512515694 2 4216846364068777707859462583315752802952621002096468250282328794866572996903549824546416282640599 24813266284 640 4741248066978071943303925221167983363702041211509496386704687945949943755805497750917503082420502,
  .ecpp 1177498007266758096000132858224451404810669662788443796400725394858069648956337360579260850239842287135065692290684716209 564718432056506433795982085066828734960219123990376106437082587329890545928039346400257754706863137707633546302675323076 768978290459923654530699009452702958243702636923065336424963523172616913604138684459925453217856187516777594965345120787 1 268774003127232055598622861549003699703211173877692474468193272541494068178837471467673943283754834219043978394945461141 40273453460707428881952 641 719336112342797321782918756760922514514226773770425655417414829007853209933087123732740530770957499552726667367431956766,
  .ecpp 3686839203203908875430996692179542915310607843499662532720252170412169301591070559195321429910924465190488978980572992466525928195431 3165741858392395668401613332938876149765254292408789800622027269996049270821904147956405770257938578831534214440237495067804860854250 3339440973329566737411407786019098404947038809439080711321435570134755947744959618369377656808933874284519135953682660867378549967977 1 1649814963645174507024695313745412549746895549480552101393343349120751132201039709345032333621203673907660289294136761405774476288647 3131078932152 642 3649978063142866125847760857558667028622246939868984718128989458723604407539209306227577719487115942553178498212933281210430674371206,
  .small 4817,
  .small 7901,
  .pock 11447 118 97 2916 [(0, 1, 5), (334, 1, 3)],
  .pock 639143 994 643 486247 [(0, 1, 5), (5, 1, 2), (229, 1, 2)],
  .pock 1089361595621787666173503447 1670704637561518542 652037213 36774815841689536490821043 [(0, 1, 3), (2, 1, 2), (644, 1, 2), (645, 1, 2), (646, 1, 2), (647, 1, 2)],
  .ecpp 572237640057214608252054006815921342251 535905091482153363283669625430783479243 333048361938061412210190162697097077490 1 16492330803319980788107769136063054058 525296322504 648 191260207990820245873221257365758930766
]

private def certC13 : List Cert := [
  .ecpp 12710238494611066526724083660342474037414632408491 0 9 2 9743061359908104375458811790362482040461260180769 22211468811 649 2270062020885369436112436629603889874175068947099,
  .ecpp 339807431170702716773155702531054391836776282493140472137641621 228152803558923496843463593135912288382789510315572676018411712 304203738078564662457951457514549717843719347087430234691215616 2 252680435237259318245601777575653300237340965127589017637026650 26734937453359 650 129504597458676266265846109706417094483765459875349556956117284,
  .ecpp 13060945803625379563951512899685606412048433276103072827564043617637227 2551777183199414687165120444129814510890669936946349219659795416980823 6054833390008069646093917929315078477943257716665257088961211483866291 2 627079125427623859446520205318771912615077274303525912568348829595884 38436316 651 10932238528926767286567082883711580013146819002294458638368427660293570,
  .ecpp 190946263809648380335409629044139344810125081033423271758160662478781777626600054037 53484679318132830278999261699278425761240105978662962412994207774117941053272458165 7664151154294313593529139250991452744945114293742859297938722872563328862163259541 1 6960332375957624936313558403776437849539694251092482403609941213923877263312381507 14619635260767 652 117077635867965496689055121271270979956601808884121561950103310689957762635966665771,
  .ecpp 1993941396771887727004157559584333956371641696971216131167972829110513819348266041215468119006577797 781838196856304553217530707536239737621609112570217590021845367740625861787520332034764864597530928 377803796884443495288655090186874998038264917769884742973136213950663209267271762307863779794515305 1 712199824846924706967247125998971064858704004044211050056464590058157076482661238616049432702078797 10442421637323156 653 857030031060316997298016665855728943570912355319323084373385403222185630680705029837393364754263991,
  .ecpp 11461907213367636665182394779947106742380411262083260980476742717558682390533502997801829249527881206596482810359 5751842164865422787528844932815653036169136442400729047843380782132005392841013076531807128640018102802076064123 7738751413759245233163951719894536264821951294397967255807872454018221182368889360812051184440282468748883615309 3 10338933466120891088181930086781235566635176198337215040003791472621650328415466961768461567099658330459698357239 5748367144553 654 11244430994727172168513550529797512159203872419367741899593670789769398201137124699221507885798653430051372774909,
  .ecpp 3531772285399647627847407359948542808611046893745317458186971477405789534090386367544033447983659560352534277865871904832509445907 183019441998218882996190005061120814207081206576774856173366583724788681996071770920765703271988953371947178873923101510258136569 244025922664291843994920006748161085609441608769033141564488778299718242661429027894354271029318604495929571831897468680344182092 2 332381894643427728851197640768737301465129688661931166124696311338978191316563190434357731086875722262460820260093508439635529943 308131292607277475 655 1279499035529074517264715790934448111655118758560535615179591149609754298105293632891412634177069552236828826931645742741729403486,
  .ecpp 19974701022891353483178627364178732739346435693705691873347385576307670007788233551769259026640452213893522249723044465728324668595498317 9255675461043830800021300284084720200593571116186432330856942813953426588892220434876410554220032160555859420548039920320824535524618531 18999134289022225561087942833505871180573573386150473732258385610707125454452371763758300414506860285372319977305068049003874270231324147 1 5768800397665447535906703898113470416398180875309706545695770661416233190855502800526253669635726853464472759035254828952375676632290515 5655716 656 1086281910308380345268130593178542104684357010151148635747849362741462725736134050456906516753233136648131948835631835030974355426456404,
  .ecpp 35247321124442541399553943351647400750170666309051253113169737476908588997825791283269893451984397015220703745106449523016301835100749604341678203760927 7921622769634379734277650133653963224153675866794967485165503007729870678144123858840393138903625850677558728205109852921627334946287056140193385816764 15843245539268759468555300267307926448307351733589934970331006015459741356288247717680786277807251701355117456410219705843254669892574112280386771633528 2 18667810928909692009856636940253432645494199321797755846750536223937706609879859303196562098392138241815828689022346737255207962008068121319528777572701 1764598182673598 657 17433833712628958129230930564480438735469863189059486548370662081940044489120688268707884782246133966879353497493997759474494610322509808645275485998691,
  .ecpp 2753767457489322431922950932234156478408583646727247251972612079858437332633134864528515571462526748071902572873557319670540056107354381760261776205322812827 218304412838718845911761166743550890632636655515377834224613284113595519803584846033311225389914633663361920223744978374942594557387265054515300837289070784 291072550451625127882348222324734520843515540687170445632817712151460693071446461377748300519886178217815893631659971166590126076516353406020401116385427712 1 742758610129129734040641678583543302687260766642382656666563394304643462038739736270169457487670731848573707989868299419143221568043443746674106840011207726 78127 658 2589632182095166916102236876657683142889793186935388530391256708765212215273121610349049843715704101902245521572719726923566255307890539700703125277719295207,
  .ecpp 474873307633420493534346548974681357645627998177729316651905410024310124235629580626280239662067848721215358104037089394442333642106989818934768161944700345311297889091 299499328439507568146480018776452694498558849933719025409570885571991619520692718443636097812683415817654092870690784690873358414007454890451598456742485431727056648070 82750232830396428505742325718816020900993134459805822778157574079782076537170570840661303975532655276061885091562986658202922123938613307978952501026847012095210271366 1 16841906157715519454086616261908294533566729862418527860288886955463995907771493795866848067983802089434488471573015401128241422684959035335369934523732884652995074107 172444955852 659 86878542850533328586050018994142076849529403825011803908393242336690067535340538114488883428499109736176273501329960125263763360389773011546152630620551043274513930032,
  .small 937,
  .pock 21577 696 31 17856 [(0, 3, 5), (2, 1, 5), (228, 1, 2)],
  .pock 733619 733618 1 517632 [(0, 1, 2), (25, 1, 2), (662, 1, 2)],
  .pock 116756931089 116756931088 1 46980322634 [(0, 4, 3), (5, 3, 2), (228, 1, 2), (663, 1, 2)],
  .pock 2802166346137 2802166346136 1 1971368913969 [(0, 3, 5), (2, 1, 2), (664, 1, 2)],
  .pock 319446963459619 319446963459618 1 28135243828209 [(0, 1, 2), (2, 1, 3), (6, 1, 2), (665, 1, 2)],
  .ecpp 11227099277864197557889613 5072263480152263466010122 3381508986768175644006748 1 8654984386233618507595813 35145424944 666 907748698322316460785303,
  .pock 1178212309343114584556366838278834743 1178212309343114584556366838278834742 1 320775724490913160434838544716737071 [(0, 1, 3), (2, 2, 2), (334, 1, 2), (243, 1, 2), (224, 1, 2), (661, 1, 2), (667, 1, 2)],
  .ecpp 1510920466955368914921463466299085387611949566597 1365797202867181233010611593194958267694560857659 910531468578120822007074395463305511796373905106 3 1081408335381121507839024904129141141271458617259 1282383875108 668 352859339409938176328718695606932345326192992122,
  .ecpp 1176096613020766512290631004517539642872314065474814668750319 203690454800872629455565736937358658083083920518146746487929 709665593192554941147061401195603730694406040149866361744600 1 226043969787364889135240701153728722563448264367243403580444 778397433050 669 663407761277908808709438408400891119013535260447384108009076,
  .ecpp 120180873383601636016065722119580933878628771717925207344413104896566098580876214941 88117993465971691790858128035494619117358431031907579210058967938920815072146022105 77430366826761710382455596674132514196934984136568369831940922286372387235902624493 2 38781392758396908248671914205113799872939869962311653794621414309447067164856497460 102186225224236390615312 670 84293069099190288342305736886917886388116798325427480733712559855716787803809228125,
  .ecpp 6249035152793797030819769031263566378774349214945811225596591080546583963156275388718507403139631 0 12 2 1238266494208041052025078610438601157259878539429050250159385640519463357211434454701095489889159 51996919117468 671 4961975423008964217466438848619461318720071090492654482624738535101200034272907394135207223087774,
  .ecpp 2876752714532189363930922722155697166626212205625975055651487108897637555022358325840971027525780706268650722701 705599187035250820045343123700740395033472793393327790413519352067968787261127911144723831624376299520673392827 2388234601044960122650843897237625041106456666012868564043337640643737561522324157990463239433438003859549410352 1 966852243955883638127307482986543482352087428423998694124889870468838055468197297380166538229666168554125619269 460351501342741 672 1854974604571722866058997103151165726738187220904908554359192463562769046780358439619059993788908162758980963135,
  .small 79,
  .pock 15959 158 101 13183 [(0, 1, 11), (674, 1, 2)],
  .small 5743,
  .pock 68917 68916 1 32440 [(0, 2, 2), (2, 1, 3), (676, 1, 2)],
  .small 7243,
  .pock 50506482643871 6371449810 7927 42461330927573 [(0, 1, 7), (21, 1, 3), (23, 2, 2), (145, 1, 2), (678, 1, 2)],
  .pock 101012965287743 101012965287742 1 84177471073119 [(0, 1, 5), (679, 1, 2)],
  .pock 444394986112351994153717 444394986112351994153716 1 126356440216670069721236 [(0, 2, 2), (675, 1, 2), (677, 1, 2), (680, 1, 2)],
  .ecpp 1320095157233008791519490890151444189 6 0 1 26283544384969658275112514286470543 2970544669690 681 269928989901863359078715128532609886,
  .ecpp 42118129454524903539225171160017841756122119682269 15137617179542203797111219135343443198041739260609 24131121271203103711149203143568242717401866067829 2 19820208626859679240118346707802378736013376036075 31905373808663 682 18827764117683682953413658242713374357083192748858,
  .pock 1347780142544796913255205477120570936195907829832609 1347780142544796913255205477120570936195907829832608 1 678313149721597828943171227717425877194487572039853 [(0, 5, 3), (683, 1, 2)],
  .pock 26955602850895938265104109542411418723918156596652181 26955602850895938265104109542411418723918156596652180 1 19717784526875578339797651885100970360953642423037946 [(0, 2, 2), (21, 1, 2), (684, 1, 2)],
  .ecpp 75714221465186260731052440258790071811856031601916532419918420738549 29362747720500683251961978278385477768841334195428380795159960699863 70051312790457962655342945691450366387131577198229942143385587625608 2 47706467506198215233129953086737835754229739231337700338933919195804 2808849124391581 685 38557169789911724249751804416353582067206253315046204882841773868908,
  .ecpp 85081856652788564801342231983591762007546994143235599604784885232537367460193230201247 60378810727063224838514568827284385711287826442260823440607423985835082689578730967259 11891921600445961625228968556992336471676219580428682425476654246377599306321410577757 3 17187314595647474357692806211466895802745809982039966654598696470169987597018282227827 1123723588598339941 686 4610418138497996725800636769316152355818640823638194213213415685640637217508929080419,
  .ecpp 5964389289782958161028460547681549084594366005697117062345332673771601820447199044049061790480763443153619 4288244859150282479944473061795642529349815689216227777281374342153137017775912098827461287524676054770164 2858829906100188319962982041197095019566543792810818518187582894768758011850608065884974191683117369846776 1 10872910653512557420150800963232690828883719377983415453935369322101191651094481470124919664312081371151 70101776388391435213 687 2720293699842750648004385587518548915880356831118353401390542251189373297333583319991873382417580226154404,
  .ecpp 1730855560046593388157180911906413502077689124486810508565826403493401094093157322360184831424890421085639749575311022599737 1466426846462629248024114157501313129073774358784049466089047813800586080930646548043253244785069436692862709807113104277361 400666044292888369297015801032070918689953197693762807870756408035923689256045257908773886048416150766695223346305061984995 1 1122169599008447520129422429347382827227883934878482012905477702116816364445436033819288856039698699111157632478130420295942 290198287863530544 688 27478622358185091228608797526021568868074327072122933006660659079368864025170972381745036543140244635869520994051764986285,
  .ecpp 48503415306720989731924464705165682529228787785145181839959091447338726319554179112055505866139779348113836515123834397365820225251646159104509232053 27982556101620722659810853732182603237350476269087835017280110074155889102987945546148847935254708955494196289701397368866154698731768465444134485159 18655037401080481773207235821455068824900317512725223344853406716103926068658630364099231956836472636996130859800931579244103132487845643629422990106 1 11657256771962270313364281450996261539834412988562301215774027137395502888249640495308481125917698283902822489164631918739899884604241490189181924231 28022797757552520811590218 689 31425026656648833446761172623655073746536288480816948998790664268688870310360159123540802547269834639959446878934173619455114787184803755252181103412,
  .ecpp 4580094015138547972704707116942765730606946099982292423873099498285629985071093874932219309491795136203403766166603623922184799886218929275777984912883181403380927 2692096930629633447095200116925187768340133896586834836791557080838033460123397011327710278986998853826286535570164895427201457868766056710321288759865788970712555 4393562420293563517612626606141193497193500221973823698765424104507814882006896162826814953798201043217551352400612694168486726343001259758626310953336115165660923 4 2333436999820917222162360182086353669142819409684103071032375458116308417375971854826696573420135871768812148055321960129271974517086096865957347508616843070865890 94428278631008 690 1634566871321287862952054766184993656533175152343880272392644652894768103619530667843372937507914071328044766582018890446004475727076499450100973276387071252960941,
  .small 157,
  .pock 28751 1250 23 2198 [(0, 1, 7), (21, 4, 2)],
  .small 8093,
  .pock 291349 291348 1 25726 [(0, 2, 2), (2, 2, 3), (694, 1, 2)],
  .pock 1165397 1165396 1 893471 [(0, 2, 2), (695, 1, 2)],
  .small 337,
  .pock 12391 210 59 11316 [(0, 1, 3), (2, 1, 5), (21, 1, 2), (5, 1, 2)],
  .pock 1709959 1709958 1 450705 [(0, 1, 3), (2, 1, 2), (75, 1, 2), (698, 1, 2)]
]

private def certC14 : List Cert := [
  .pock 58138607 58138606 1 40151059 [(0, 1, 5), (25, 1, 2), (699, 1, 2)],
  .pock 25901563358999 25901563358998 1 15800831986071 [(0, 1, 11), (697, 1, 2), (631, 1, 2), (700, 1, 2)],
  .pock 62992602089085569 62992602089085568 1 19149174193234130 [(0, 7, 3), (6, 1, 2), (701, 1, 2)],
  .pock 880936673961768658270717 880936673961768658270716 1 635531707630883639774699 [(0, 2, 2), (2, 1, 3), (696, 1, 2), (702, 1, 2)],
  .ecpp 11303859539721966678455092864281967178369 2049237694335561210714081162530649020637 1366158462890374140476054108353766013758 1 2803315059178615172705390869852922245343 12831636908571407 703 8488056283948934381296515279577230936585,
  .pock 19835291615227184361082632274624821580640465598489421 19835291615227184361082632274624821580640465598489420 1 3995178477586723692055244999160110458136806335806844 [(0, 2, 2), (2, 1, 2), (21, 1, 3), (23, 1, 2), (6, 1, 2), (61, 1, 2), (692, 1, 2), (693, 1, 2), (704, 1, 2)],
  .ecpp 123579414634424262767329040799910124665733225237707829522179147 82280937182130905243734201290720414345940288114470938647976966 13660819909945849240046453927176901342049116997078015924591595 1 114400144183155976008445913423830984596455352967363087456627080 6230279697 705 63771820839984752712597480679550112483673150993004157521751404,
  .ecpp 38276877015182270946472786307771538255111234030422741969496229046609991529 4512859073381015659087211416764094352488189777732247076605711534732801084 28526490725708857737039998483023755071732949205436659364067960387561861742 1 28387330150770054685271690457012072986756572710083911254242622318686899524 309735056833 706 2751847597574001332440852835909115382079223031824520730433415498423942102,
  .ecpp 31855037246022990025002983479306237292114095253814789344459923304283014415182810710161533 7774426134869996446348912830648500109754568510452480522281237893441334451528008086699361 10365901513159995261798550440864666813006091347269974029708317191255112602037344115599148 5 22584650477084559386319863496249832157860215785975313912271800255818007611317893830261551 832226653010064 707 21356039369481134538426566683770839814370164416148139963152261050550319397784565502809160,
  .ecpp 1874320779750469575020108105648996308775931361313774377748506046244797430713050457948371092255192841 1712840631675087537477098350142174206957259819471932538741504490610867561770264894567322605857098968 1141893754450058358318065566761449471304839879647955025827669660407245041180176596378215070571399312 1 525897416887985905314864152013170528820973435937635685261760857963290384869245651079332293304337174 58839070420 708 1813112636100870967053286788704457332076537141912808092109566036082000107070127714505952549977885666,
  .ecpp 497880373953008128101310739865699088316199429139329072639731816100301319690449020710377940634148382402080121 474515709058838731888072733982004932396686350146564060475509940553779027659680849683033336741397544232300782 451151044164669335674834728098310776477173271153799048311288065007256735628912678655688732848646706062521443 1 100838110528396483487321755434908095431931423091087580837030464298780167034856717854061643934766419110089574 265632425 709 29142980212151344250363568593328014488788442490266123267237182638872017023616777426882321324380477522063167,
  .pock 13267 198 67 11845 [(0, 1, 2), (2, 2, 3), (23, 1, 2)],
  .pock 20921 20920 1 5639 [(0, 3, 3), (21, 1, 2), (44, 1, 2)],
  .small 3203,
  .pock 941683 941682 1 393786 [(0, 1, 2), (2, 1, 2), (5, 2, 3), (713, 1, 2)],
  .pock 15066929 15066928 1 12487262 [(0, 4, 3), (714, 1, 2)],
  .pock 131561 440 299 112735 [(0, 3, 3), (21, 1, 2), (23, 1, 2)],
  .pock 868500179 311402 2789 328625936 [(0, 1, 2), (5, 1, 2), (18, 1, 7), (228, 1, 2), (334, 1, 2)],
  .pock 38848655696802461 38848655696802460 1 25260583002907323 [(0, 2, 2), (21, 1, 5), (25, 1, 2), (716, 1, 2), (717, 1, 2)],
  .pock 78459966092542223127348185837 78459966092542223127348185836 1 27018976202852008520099498030 [(0, 2, 2), (75, 1, 2), (61, 1, 2), (146, 1, 2), (715, 1, 2), (718, 1, 2)],
  .pock 3745689138287329812043224094328303227349 3745689138287329812043224094328303227348 1 2088826495264332235991202283290077502304 [(0, 2, 2), (3, 1, 2), (711, 1, 2), (712, 1, 2), (719, 1, 2)],
  .pock 167971683717357018091266341286058429927238557 167971683717357018091266341286058429927238556 1 51961009844478851168645717282776078903615097 [(0, 2, 2), (2, 1, 2), (46, 1, 2), (295, 1, 2), (720, 1, 2)],
  .ecpp 29733716513461264986947301794595875989977198481212235898429 5879175497158951614602204130902229993358988453970970072327 23741928007080144401033003950332070655557457956788803980504 2 23773503021227006287334614075239280559824353398927214807409 177016243782456 721 9136757629789582023556045428806858494783105606068567787891,
  .ecpp 6817240612135396279827534568549420472263012328241484782872994214548233 3934163643950095815993617393067192858275565500548349583677176119348605 4895189300011862637271589784894602062938047776446061316742448817748481 1 6425708935154395410046802826153828496614224103907558251296368920303807 229276438048 722 4548389873278694868441506260575523085056879724925858096250198935737358,
  .ecpp 31319838997541546188418491533938718202486435475829048580994809873354387046599238519 23490946138413231492657804517408674730647687563077664075816359399389009042698206781 26100577091456003057911366856252022554593936867328125577542509557377468377331884027 5 21726411723742557079887369434514237989667623682504281336480475648486623241294322526 4594210587461 723 19667276126215926506506387291808863339137796491251306465635316823031036667186415942,
  .ecpp 1825870037902494562745228546809418326033690389859401470074181138712547323474543268612826634096799 35674426779880663413066889672363637301260690077066989226343456805492326055619832606235551244070 71348853559761326826133779344727274602521380154133978452686913610984652111239665212471102488140 3 810883570706569593351984986446727116240514216204409156571794108152302233085253029819914587189841 58297555043173 724 731915764481127097030249134391270356306099840125015058960141764542559554212553196409016145996299,
  .ecpp 101697246548382748044653319225112371851768143493203699770391787145116789112143137801484214453564653334405737 90912956643164056034129662351618427962526383134082057463555559446319752168132249246691490604350979878831007 80128666737945364023606005478124484073284622774960415156719331747522715224121360691898766755137306423256277 1 3598208533038696562727757796273873303360988046120025789033996878718946047245136044118958561748385449300831 55697965593 725 36332992887348337346073447962602846469816906251850019102220979739539582897735360240414361985985524494184612,
  .ecpp 3803519665686090773261824444390176450610990315946847165272163502295150248561608391620538293153837325425809468774471305919773 705812801043573812083209693319627331248975388028380318309103099898371522629888472307696053202872042736219776347525901820169 3006221644486443056896689425139869187906643802650151655720844401462347847460997909285489564237806245441352830081331471826628 1 371939229446753173276344265115328031695416710805030620849965556724923823441355232886950570974523535379837515291027713696114 37400419330690096 726 1502412528197722328825046346794944203334522126640138960118590071751021779897052576179069107459899472129813530382146925007248,
  .small 9931,
  .small 2791,
  .pock 117223 117222 1 21838 [(0, 1, 3), (2, 1, 2), (5, 1, 2), (729, 1, 2)],
  .pock 1875569 1875568 1 1211872 [(0, 4, 3), (730, 1, 2)],
  .pock 1868617 8856 211 1028526 [(0, 3, 5), (2, 3, 2), (97, 1, 2)],
  .pock 7474469 7474468 1 7225320 [(0, 2, 2), (732, 1, 2)],
  .pock 3082471015601 3082471015600 1 357648342075 [(0, 4, 3), (21, 2, 2), (74, 1, 2), (733, 1, 2)],
  .pock 523932422761459762438657 523932422761459762438656 1 270082695111908145847904 [(0, 9, 5), (2, 1, 2), (334, 1, 2), (731, 1, 2), (734, 1, 2)],
  .ecpp 15488216813050483297849577532286151 7242993458250262459763323794170081 9991401243183669405792075040208771 1 6423680007857110052407218440477188 29561478046 735 9741248981478758341719286642479107,
  .pock 307626962340808699261888308946267531163 307626962340808699261888308946267531162 1 211172390260755840016887007784565926433 [(0, 1, 2), (728, 1, 2), (736, 1, 2)],
  .ecpp 12627179511276610412061136875679027293224050083049 7602077460870612390934766078214924594900193417342 9277111477672611731310223010702958827674812305911 1 4760568799978941157754227478036871670320018983296 41047050672 737 4173846725458020284133830185732652765532715688030,
  .ecpp 2210412863654659559256190775473604257000461348969548744057 1697484731058889040625972827340619767672378728133831038532 1131656487372592693750648551560413178448252485422554025688 1 346082130543665211362575789305918872431100494444173368367 175051987 738 663789343662087501924045244619236458586422348546718970158,
  .ecpp 2963057664253253308905045856090097944791821967773528396177874341573339195237 4 0 3 2425615615442520237011787956641782441957842516466547226996957864086600293011 1340499647361888520 739 567764087021935659620149908415661881180307696103667399136308722474384817164,
  .ecpp 47477143612588162617365255225417142036310994299922987953237513879750365391758006594083153 10746099337686828761116484570662530633185442519393336817495666896694356069193898081430840 7164066225124552507410989713775020422123628346262224544997111264462904046129265387620560 1 27055890706744539158065593294706543629945790571549948218630698261696262725409232602148610 16023023846400 740 37153303745787570578286975394380037700115218248627598117316051569325677785590559015085868,
  .ecpp 2813408220014870967074011689953860294947584746298169049455255487185720253975253560966837405863383 981132522154501927138370473150478142115226066023317622387477817232634692422385293335379676920146 1394836260505092445745227117199020277085697055878946041654755732651635472091115270473373985824898 7 1764686825658609599435288848645278360180889621869861219840075574706395583498589751646722119540473 59258161 741 2381127422198807484487060408738934768744840764115021832558421610734760276168729780482863024241089,
  .ecpp 553832171554249024594845693450099813665417597348077457074417163045759152619029739464288062397821623285680898870351 192844683980109838517850328605208104690117830490926916163310322808482562012768779129850961882509486605340062187832 121919282227557758409595791721293202508223029787949985357302320155434098649234988202234908210152447439238358679949 1 503381119638888814290538740359047712492460645737282997476160362811614932052803725352729540285322375191692321520435 196854536648549924 742 97569656370405325182719896365338069969822227376698449783851598583570346673128518641150108867249981802793297715795,
  .ecpp 69870991575280863397222630308059612306388959153134927334050309699395228802317001517929292477272151732673573771186871705883 9672672484693687277263347428088535206211810405493982008690547997816881624328107112362607628260432020298770462504140481256 53029109373316367116323985157432098341733846372419272895160571798141406951096739086861266737021722501981562822460674791426 7 37057363631333983455586974277916870100217801365655542402408920626122751671085109503742708621546352313120815871292609812360 126159142 743 49755819353092304331337205436522677574806768959114850033615244485580536304315168813666914200232961282181206026974636766555,
  .ecpp 572687380102219667802188600640134058963254414327041253463120648429197523671810881831749956088760754452124200323974266766081273469462551998967 218860269423406014664499926659010863668080851642638711336541139243184150275764631457801092257496080482246358185879580896282994518258300992265 538638438043946826280936888649991525905851367366448619967430248000881326361945144248753655495400016790113127178273847398916223904373485974561 1 420925272170124960682057058032655315339113054455421580097541066560839078735640156021010858138607306827259980507684857805944812769654213732454 8196353983114595751 744 504375560823652193559377157101858423168703331421883006293350178785345560627211568697287957478705183074490779572872768367023829768489408908742,
  .ecpp 11366803631292859985097770750488695064024679072120515641917036049045370010567554948612341270525030485170808394173221876293065854623583880886190733642300177 1618083837297240248412384552136092253181382041937388973683543554264280331545660647718428773698190885390311897204767102273495452574715223354846308560801561 3236167674594480496824769104272184506362764083874777947367087108528560663091321295436857547396381770780623794409534204546990905149430446709692617121603122 1 6556916253888748962458838322939113247908008275321561950777175892076059491826490042694894893189595562021856673297956995955681923072931998317814713811837202 19848182492277 745 9950207041249789812682865246778831233062187131472828322827014413766690589682619679840495614496378581246787555299306948699515346074986132437526582903486529,
  .ecpp 1109997632975630797992256155149088245912878612196993572082871177478411345295236341848326696386017406726652999790772710118555966013481444548938704607902360413297616933 1 0 2 449352962694512599038313906676102202556595001725904532657424634797238452912062548670770517787164388062240494622994957310135044420721359846306937616516577077116845507 97652574020 746 88296517885305101910637957315270054798533541276489668772485578534831192091829218468069302690584963084102519547839857190716311080320424257069035019666884635092260046,
  .ecpp 473478709189116511996502073700028340224063563836933672843117036325914989590817737926479413378577859843042068359632312833773843919771441476317683080128569974638233551557461425817 5 0 2 138655718983081713566045650876670013776730494128271986678141014514318178821084025753801392071855240499683961309691293074666328032918970065578834310541342759727131009064785912846 426558305282 747 201200795320619529488348932756601002070752738356348913285669629425181016524898100614220307167354580971414853795085676022048357498533226906899292500479722061568443574355858917741,
  .ecpp 17691735844995685630806433581622477575075208822745106358727124925768719234448102667014312519512085221867834381542486975262306895155911730218207048407066639239161139013126959958915438606049 450463912371693714879264926591907218667654951799556296739160401558541946650342282657198313782390689177330434339171089563371176357731507133182185098425645200459107899487249117334637421643 900927824743387429758529853183814437335309903599112593478320803117083893300684565314396627564781378354660868678342179126742352715463014266364370196851290400918215798974498234669274843286 1 2972540460071635529289336258394102212784531973599421717373800225640133635462402034388121216655179641099470621924811351883318294602770737297899881054543786893205593500137627343134267324076 37365430592 748 1301443740620367835586715266122239284861198084383229563150150277100777157080264163534401357836600134705141184288518193525222397550246069746542439774768124160335867043480232691849330160848
]

private def certC15 : List Cert := [
  .ecpp 5689768398165682472981133878451278523009637608647762675604795738876774718113916506327804992150205608519595364347924385918278167446395931555634462694522919412538919502042528999579587539045911219 2380413309436663075430882540984718565748930019944472139793843115244364933088475273055510251817943162747993978961886732884177600666349318303887887453831017305245874485548404989620031521437575098 3483531672346336207947632986806905218169165882845568985064160656455168194763622350812941831928697311338527774090565950562211122926364856054470079200728318007676889491046446326273216860640353805 4 3253991612411579154179624376392081315385104066559517674253082438252523281734762700662386205258291509592626192905418574488624916846673679522362610906085671833606514966057278446491537084591367491 321606 749 1541706314141838078370704998103583362184045481089107001860429634703088429876250499581909684324405993952950960237188665318015727046800393494039739007499297201941400417831813402007162492495131573,
  .small 229,
  .pock 45469783 12366 3677 2243273 [(0, 1, 3), (2, 3, 2), (751, 1, 2)],
  .pock 187894156658935590893 24189924556 7767455257 120725512128910591583 [(0, 2, 2), (5, 1, 2), (6, 1, 2), (752, 1, 2)],
  .ecpp 185208981054952312783374979879582707889 1 0 2 120415220549050984657628537881373774733 985709105319026000 753 149391189392696142088374227504015989024,
  .ecpp 5738777938891588468921906140627698051131139527589 152920229451344748226843570907126811161469336639 203893639268459664302458094542835748215292448852 1 5194337364525978146121002090135376465495346953042 30985419315 754 2037214242112570359574220156535044485103576876152,
  .ecpp 44322581085894913522508467757777944732869786909305567552301863 14970968922557631513108749897188434599817617412367573970727861 5580648655963858187854031899516837266522271131919679016791007 5 5251535382883749295183919632994834708321688609099700533373235 7723348343124 755 40499590759966542987319250434114708131290695328653488475275565,
  .ecpp 16448746561623740264516170986645850303128240893492564150482716868193483741 6156951961405902648039372421148695124856972403158974486211598450720142304 8209269281874536864052496561531593499809296537545299314948797934293523072 2 2838562143385288818564615225588601127693089563940069979782915511058510202 371114365604 756 8110623489907444227455376732850104323808125122209372243790319485019682661,
  .ecpp 2184723216041300415906478227369584693225326638632903754943941657410469324337421730641021 1977162753773544986368463109109794549201073785476897463114708146538218353384005864831738 451493788990092899251472584776808039042771742002959529209002537973821813507919422467963 2 1893435442556529059463337943863415636030853766094793758092129006140351679424904959247893 132820042418213 757 1280388225301885356831707819292380122721562184553905476831038761478633088068082507750241,
  .ecpp 2999856779127373885096323115331320151473494068446693387073045527551722725577614672966155848862583 359178456414004446622850682707902398190420426873456128473773581313279161583418696746685339811868 1239404563985127592780674826915708315951444974064535214673530896726093682914817355486508842828773 1 548843337307947461508571087290769671937545163119326529984640824166476897811669298279260801194303 1373106102 758 349391297796615347264539594410336831170007428137894807485982764745422292814295863037324160870324,
  .ecpp 9185397160727072014598569755601008153580159077979993057300721565887820353681722294251000651985476155902381803641 2990530940896979736236413228560472183485710313799461239966066955944146551838781195685911787836171064921176108969 5981061881793959472472826457120944366971420627598922479932133911888293103677562391371823575672342129842352217938 1 6102048337780965540983096925764220979458402863331457421200102331009358350187447507049990191859164760166519003761 3061945231731698 759 6110646753210653415787810075712255282135732544403087187184313718367185152219967139498263517087838018165891759638,
  .ecpp 14012222329320380360477957577902026327196843291708621628988463816224289805272203709520415969453367212946697371969021047 8130951880262022686200173574190036952911333636161788817189212392982911349413283461013246699566438791140088029946548940 10091375363281475244292768242094033411006503521344066421122296200730037501366256877182303122862081598408957810620706309 1 8600521440737130290536738566230789494783343270534549713620744548082291780787545598666166838337646577142456443749693741 1525489 760 9136178953260156349215725887706628890653395914029165391641291615622878334316218770141931544857457546696226963885857860,
  .pock 64667 434 149 27775 [(0, 1, 2), (5, 1, 2), (61, 1, 2)],
  .small 433,
  .small 383,
  .pock 97283 97282 1 37956 [(0, 1, 2), (604, 1, 2), (764, 1, 2)],
  .pock 74797 276 271 58199 [(0, 2, 2), (2, 1, 5), (75, 1, 2)],
  .pock 15258589 15258588 1 8771260 [(0, 2, 2), (2, 1, 2), (25, 1, 2), (766, 1, 2)],
  .pock 6378090203 6378090202 1 670281691 [(0, 1, 2), (23, 1, 2), (6, 1, 2), (767, 1, 2)],
  .pock 5893355347573 5893355347572 1 2456619412960 [(0, 2, 2), (2, 1, 2), (5, 1, 2), (23, 1, 2), (768, 1, 2)],
  .pock 23573421390293 23573421390292 1 13358272121166 [(0, 2, 2), (769, 1, 2)],
  .pock 18387268684428541 18387268684428540 1 18071546485710512 [(0, 2, 2), (2, 1, 2), (21, 1, 2), (18, 1, 2), (770, 1, 2)],
  .pock 110323612106571247 110323612106571246 1 61168287186968809 [(0, 1, 3), (2, 1, 3), (771, 1, 2)],
  .pock 474016539673586660086879567 474016539673586660086879566 1 169004427589710225034533809 [(0, 1, 3), (2, 1, 3), (25, 1, 3), (763, 1, 2), (765, 1, 2), (772, 1, 2)],
  .ecpp 1146908392523195067828460029266872838070373 205525809189578589794094424002902178758080 519320003634117415805549625757559065195511 3 918353297193384650018879309930218208644562 2419553531429451 773 828558678123163096258389240998426916192985,
  .pock 7268378251891150634223776421834884850310687457519 7268378251891150634223776421834884850310687457518 1 7234488312344148763851143084102154155240334826112 [(0, 1, 7), (5, 2, 2), (762, 1, 2), (774, 1, 2)],
  .ecpp 3366437379862970680971336879811842879333353789524413794012317774592851 2876408195989068570298812110738588079717940982419428556024818379339082 795459670705055486542095780555111093367509391771481106012439661361771 1 418281878513024981350410568072242579228144562077437039556389928194255 463162106208088629684 775 1824686144013688270686841916135422572771631133503062852884428804914165,
  .ecpp 155404768833470699033022474357400098107494471608639201315793468086375453137950088003 31926913659675020879146762239788942486901941154929779838564337407301828873937707985 124887788328763813274779491064792693729597608509045987436238536995784854674591863992 2 71480350595815762157642991925035067344599298743703818689604048317676625750741337222 46162976255865 776 128589409824186073384190469256698965461486372391094216956524914852369230650838630594,
  .ecpp 84163935248619085522854678046277525401909193891470269714168263995374067668985691325150366188392583 57441684048718089543293090608714527635680364798616441238024128625020447958117303278665285118539750 79253699830901517780504064634011724916388957473427777841189410089569402968410089162017128810609056 3 77897997231918673984025979754700793372885732004592726993966559812900822838052463940207569405343995 541578845233558 777 49152539756028596558005583616402533977757310719270840307807029887893661285483912696001810008827151,
  .ecpp 218671051762790578979221216639246350867112363101339852068020636689076790198195320499135117311032860329421932863641 209470474678936133707922652090837885685016187021596222295947267547860593462257353039207238662962108439160885479222 212537333706887615465022173606974040745714912381510765553305057261599325707570008859183198212319025735914567940695 1 113821224072028193975863703603679411283351333422027805522699008263397186804260655409164073501724363798564869777677 2598156218775172 778 104370231654626700815938195552584845782386023478592778426084362634386893814652659398493051330847096531774652254633,
  .pock 20011 690 29 1160 [(0, 1, 2), (2, 1, 3), (21, 1, 2), (75, 1, 2)],
  .pock 120067 120066 1 88318 [(0, 1, 2), (2, 1, 3), (780, 1, 2)],
  .pock 129347120109061 151284420 854993 113762529361440 [(0, 2, 2), (2, 2, 2), (21, 1, 2), (5, 1, 3), (781, 1, 2)],
  .ecpp 35989800673169708066761937 1197429441390240129444566 2394858882780480258889132 3 25632087770432111062167003 278241994432 782 16685210528602809902880180,
  .pock 47986136972354674177823426412463 47986136972354674177823426412462 1 23490211821130452011418331340619 [(0, 1, 3), (2, 1, 2), (591, 1, 2), (308, 1, 2), (783, 1, 2)],
  .ecpp 6124600804171256503348487040341624778648513727 0 11 2 424060888945281074262244556797990366168447655 127632712083069 784 5460052831310748665537791266892642252863740211,
  .ecpp 3008390169713291754658011582934302402144366699590659058869967 1137867579359462955707563171028501226867020224748848844580868 2764171832715169806910383169308535752674257949559671935633890 1 2588008404124058956101584157449871490494379172113152768742826 491197755723831 785 2364409443264592198713571755898382571765539058196738971965515,
  .ecpp 518578692067333177453308047688110706827023444347766148734411588985143427 132565009363003614741491199701578844456658825107097788506046176170293217 88376672908669076494327466467719229637772550071398525670697450780195478 1 429748084466360804774486919893770834016680459206520647331251046364677711 172377471941 786 485887922624666641754035459127622401493548024718285967185239062978562896,
  .ecpp 4164731117908460320212642930314669620723047676058718590238971218184866933113546752488433 4008196858869971972325528178634595763993223922702321559225518364897695835556035724822802 2672131239246647981550352119089730509328815948468214372817012243265130557037357149881868 1 2834243631916103320668144419724838802392107061512720328350513852676024322132742287801366 8031049446527788 787 1132321398607808572033183948253448906691731802046817234558817157318298434542398082646368,
  .ecpp 46769799197059241930689010999148337947797273710868306900658513047430414661858228257728865589324582171 29812531829705897437808324607267024252376302007019802615590990817152410136459059237823197268302844246 8570176308235035296618425476923807037970220202114198887015645724582937074039926811945019298187404214 2 7091180305746872567067403347081027810214061615992994880771994483804474690482380568892094699884719421 11229968483667 788 37532547578510047173131817700899542165454836083386811308119826963056979973393890883107754093218874380,
  .ecpp 780874387080163078248199965737509262329013916319215686595797193367941421167791036694055215484387373153921480166148879 702128913706226253535814562870624252896822939024501711021445644009813847175590810806939244182000532315915153928898241 468085942470817502357209708580416168597881959349667807347630429339875898117060540537959496121333688210610102619265494 2 742952577927848056862006244601826237110675179570554610844889410734896489802810384648388650357874779977261295122513945 16696124432564644 789 216749731451817531730422220810739552041127894805974215666288998468113551281092755527364062080731739101445319347435732,
  .small 3499,
  .pock 42901 300 143 6558 [(0, 2, 2), (2, 1, 3), (21, 2, 2)],
  .pock 257407 257406 1 254008 [(0, 1, 3), (2, 1, 3), (792, 1, 2)],
  .small 5189,
  .pock 41513 41512 1 33129 [(0, 3, 3), (794, 1, 2)],
  .pock 249079 249078 1 203122 [(0, 1, 3), (2, 1, 2), (795, 1, 2)],
  .small 3137,
  .small 2659,
  .pock 47464665631 15395610 3083 2258294707 [(0, 1, 3), (2, 1, 7), (21, 1, 2), (352, 1, 2), (798, 1, 2)]
]

private def certC16 : List Cert := [
  .pock 35735197460267281 35735197460267280 1 16825153893942277 [(0, 4, 13), (2, 1, 5), (21, 1, 3), (797, 1, 2), (799, 1, 2)],
  .pock 10005855288874838681 10005855288874838680 1 7847288657000234498 [(0, 3, 3), (21, 1, 2), (5, 1, 2), (800, 1, 2)],
  .pock 46016875002244719346781088737 46016875002244719346781088736 1 36593794713943240717953341008 [(0, 5, 3), (101, 1, 2), (796, 1, 2), (801, 1, 2)],
  .pock 379042103798489807132700150672798689 379042103798489807132700150672798688 1 283132121099232294044884052661452296 [(0, 5, 3), (793, 1, 2), (802, 1, 2)],
  .pock 75265727227584473645177786693833958277024251 75265727227584473645177786693833958277024250 1 74615196320064423381991469747884973744708765 [(0, 1, 2), (21, 3, 3), (504, 1, 2), (791, 1, 2), (803, 1, 2)],
  .ecpp 4599048463172599072881918846318277841640769912350366139 184187108909846764693976561549767409684937802654908061 1655807560330764200756623989805937553670215172553394087 1 3625139070286326657997480395942435064020652894347739578 61104152349 804 1888897325891063872433325499086295518358139151236339295,
  .ecpp 1270850479874684266822938506786377718724819700124327664515174218807 137858735678839277229124375137743176329713696476833627895532112710 939139477035682362701375254616080596703022264400774194940470887678 1 293499030442053510658925368049147417966252839150768664456913491628 276329003717 805 507025337181720099408502167650452652097418607846653927456352170975,
  .ecpp 14848142752741946357674780010227402299983718063091528123625067342122718487833947743 0 12 3 4000031424844990742885704130737690772438464379673242476983526570284836165684553933 11683626821470051 806 5289746434155582272610945502175955699112475649047436603071972315352628621641744252,
  .ecpp 10373819169510148901458147294887067742180464741230963203122931168992141777069051458337158961 0 29 1 10372862601286445576017576373033921342841999097434366975138526610596776849461021093277503648 698661061 807 3144144527677465983029541670098236869105285301588947832913167745866009316316352952412009501,
  .ecpp 23890243324261368070192839737834200599385220466907871570098144082665944450444002941778526777631061809 748151602358670448859564380107309030933064867460647025753655340052725793809915790846089971211798041 498767734905780299239709586738206020622043244973764683835770226701817195873277193897393314141198694 2 2917103038965504911903808610563418942814875954389630426326294297977067699578378917783581123697185783 2302936164 808 1062165750838852692739534607554308049859054747891530568170983790432871587939105751593994593071272453,
  .ecpp 229186315110438514783757121711989822828697330178240623093620012689086145489328413550297223165085484064284046301343221 3318398629828394520448618049666257186644648082362350285456215705887788497759868059557363541910042389622096529398481 4424531506437859360598157399555009582192864109816467047274954274517051330346490746076484722546723186162795372531308 2 164070182445721754851187138389027250778789571967388364340018730258367047614696799741938074680175495486715031554294486 9593301834548160 809 41183719837003202700192442657695387324342859701837341352526615566085109716421632598699888889789167790997468782189882,
  .ecpp 92572683182277354384278190975166106146060277326925129998172052344886835941832956910295441067887017979190994021293620218280407257797 40731891468858216187339970330310852069508487279158418570099563553161019007492438518873321388524125891123567880205772533917087752765 85166749685903406377879357432136504808031408814519601426190102185843637323934236995262908873994507181228421847372236784649586089619 1 43066352174323762703000954451194615691421575799696796577853578252177360503340713522398239971859880432272374731738011614145660658573 403918895147248 810 916646861142842127581082140879576120547405963539391320803970709551217742852282716169147689024094864388928646022396863555421859844,
  .ecpp 87470814955752846203978413017571327342367240967697381074230432592527501911290377655628227150878427331547015249457755459070391215736743925308351217 21672700306131165134050434582899318882515206817114052879356320493568533563908563741072566259453426508222898393344028624927387257601720670329865079 72762343507922674225352565066980430816588298523207622635724502057397356983465960931133862273554569226513275761867856055998518982225643063758810864 2 2125416510839599091232631773672609305602119355707831291605202948281899639540587798574524691068684764907393702372039885285067612349118192590027332 944887972875553 811 54347703336385638250911695415571488973865584897366202278272755100730100536321965110782030559541733023866724894660185286741615906173715612694695104,
  .pock 25121 160 157 3636 [(0, 5, 3), (21, 1, 2)],
  .small 547,
  .pock 85333 85332 1 47235 [(0, 2, 2), (2, 1, 3), (18, 1, 2), (814, 1, 2)],
  .pock 341333 341332 1 193422 [(0, 2, 2), (815, 1, 2)],
  .small 1327,
  .pock 531457 1024 519 265728 [(0, 10, 5)],
  .pock 144339554125022285069 1943650917884 74262077 75227348773555334242 [(0, 2, 2), (18, 1, 2), (309, 1, 2), (817, 1, 2), (818, 1, 2)],
  .ecpp 523627110587362466801507865529697 264240067146267880943904996488690 350702414959966076229772619502359 3 121149415683758690433153670044336 3627745102592 819 413251153295046310227072665444800,
  .ecpp 942733604986564345000159283905294644961635281 3 0 1 942733604986564345000159283905294644961635279 1800391129346 820 550973909549921351883718369913475416426020265,
  .pock 48501530139674823266248133309774347107600827140434259999 48501530139674823266248133309774347107600827140434259998 1 16985894377488308015638312499793360731623781667426570225 [(0, 1, 3), (2, 1, 2), (813, 1, 2), (816, 1, 2), (821, 1, 2)],
  .ecpp 1899432897356421154963212511077521788427029763943658266495187392011378821 454277037916015782972574026588494374979121731880747180531434381390132066 1569139956848291291957191025110677442270767663882936964684414515601007258 1 982607538545369239945843412782684296361581750449458208837464899880316969 39162329350979850 822 934428497274952577016481864707778340225370928196118386320453010009482349,
  .ecpp 31139554329054207314181366357146304050241527260494581281325053405528039314193996931621 8 0 1 31139554329054207314181366357146304050241527260494581281325053405528039314193996931618 16394132360450 823 26525133370369773763306468908698703329987033505792250003077731340797204472143082570697,
  .ecpp 1514074167870563072793113572373667096278822440889916213154510550645498333712601160443826143967 42262428199874951535856528581736301148615765518016564038505831649269313818743870644801502080 1037557730713625349552646733970268931618292137605288518128677588196511765020896687392418430698 8 928686063123201607334330474120307100522464223425940046950545141323749516196658894785220435259 48622217 824 1465284082253358847826264523549655322123779739775913294336447266075524947447533386716839478418,
  .ecpp 4708753999185649552482125088910945833793011204935964205111256371818882087650302718658139104028959855099387463 1374884385833011858746782119105116981865165166498610508003591297730685092112148067449242239616547992507799586 2749768771666023717493564238210233963730330332997221016007182595461370184224296134898484479233095985015599172 1 3730208134256512526198701092524305102639239575273103478873177466110664604813819068459751816666001978156289815 3109988994666077 825 664508178936217711684549367711650108287370507616039550323576901692303407096995522940588908689913311184915456,
  .ecpp 147371313368892305290578021755029329330105649413449146207465828396590752179234373587611921863775265849580427386595305021477597 109385734232387936727864069204716405269253297732887299519658039998808877285673494328278559443090702964394328967073608091225545 145847645643183915637152092272955207025671063643849732692877386665078503047564659104371412590787603952525771956098144121634060 2 98511964811589644053698834584893163464214251841768597150534936732531688489784906800530957388212872440240324785709070245036885 31297305697936074 826 14533076102294739753406367016986166348980372577975150562407019104963565824292361825083796544095001728225605094400457751972079,
  .ecpp 511928084128961689228023872844958183181262290795319967666587073139486848923866145078306528149388072056184693848574698473614243339621285116659 23159672606844312528161114100866719628791428686962056927535218164620068964402190364000180337050262917086392870228367810115930186918919135420 372164952895100209522897400697794414959230098779496054347771672979151324568447017204204592548992398593571653059354289395897402475639415591666 1 361922789472584485766423226123204678021832868362693373159403605792008875850374773548076589236156744815590049518185976000885650079951565998368 3473729536816501 827 316153119308740477971786560606363346908370414640101646001935054626191858825854341843432742721567889935563006598807907754585614452483745019780,
  .ecpp 1014656231650237125716087378217989903653866425664467751662098690821949241041370620130735296830628809710105418536698261470323151612090714475053231187645578107758809068593 618644968966757657043992577560926911916653417777202348168912478800940988455296474373426235112865644904745669788926707666827967333831555579867133495694155576690938601247 371056177138796980619829628173106533632400683149894907792877111299887893115370547693528622325170800165643201735258589772221305092620661141135059672904555076038446889835 1 510628788812466809556007303926619990086873733863328376681434267679866662810780407703702727331478205657997617999215858301359917653595230990927635305499872214618698062819 1982028849573002400814713196 828 755257041562481447349598171032575351396568163973419800465745397505879518489838725954730974960180363495267212318266602376807211549179384480354732591704275915420592215953,
  .ecpp 91896715802418369462726415460999753378887064658463561449755383241745966438089859560883433066211513576865369697024663684572714332671333754578996801841889944372435523386208504091 0 3 1 91896715802418369462726415460999753378887064658463561449755383241745966438089859560883433066211513576865369697024663684572714332671333754578996801841889944372435523386208504089 90569311 829 9728700808084962353260726501726891992788995525773376313800656995352986407172981913491547834008163805713162491497315691920481705082336821657385502392147470880708089212551116141,
  .ecpp 24451050809250280913981765956186125736072572660662097412546543280282777971552004581385683089706332120141365935076066766400510965052151264117826914611271970746975523931972353608003471485521443 20855869736563979527962682149378914648068315997915865201321016493540155444563652261915996540646782551966696056234896995977231437859284568917028423941904363513855772551489044483153770135812690 19657476045668545732622987547109844285400230443667121130912507564625947935567534822092767690960266029241806096621173739169471595461662337183428927052115161102815855424661274774870536352576439 3 7240353285573167213778941260807169885261975072560395025285793212887545783013979563727895289164222828327477209252663143026095095071283570181994289807224554835826103121105475857565810472741298 266070997159692 830 21112382833414910636645221350342309955807524321783035543561517588903639878839193854657332254750567084719936242601280420854278336639222898696990775340831413410583753937193298411637501593786638,
  .ecpp 33965953602359326328588530900804521287959232191809198205096095447119979552894139349598020310608012822087964025679783580003614648791861646105136514510665793475395380580476853764255798661190988614807711 18987415507792392000958200927364405167445221701897055432875023505995533821535417510181593980882316341110789010860372650600768866477978756958898323658091338364132476919835048784582683888455141671298728 1336292471075152557775956984641429682310403737328304220217983854957029363392231890255055883718873286711204665346987240399307694721365289270886710935172294417623191086397747934969856371906431575929915 1 5553393020713102852116277613332156133924563291940242379760598793772086661545962772762874708657543651556622541760307282033655880741744219296960181337174711552856059232757942339476493285221013338105301 1389140854 831 8374904242582622630689842274967513126800713891971357564145917431590727037992349666853383020582845410701273385372936541070378819017478638889683599491460506458324658353080509359910098990816033689329919,
  .ecpp 8057294822500151841823519816989965965461567590997964208778639454460370765602978475265723664417438856014785584126074132635268829437941773863260622641220201803687228030312402946274442350551055474798616062420017 4540702778603509776820724252243747078166643766094117486543221388270655912982201314114077504204380005231139671660748846061919115814989843634314885693232540048807803646708131920483877936399785309798325827082312 1024110734706867711817928687497528190871719941190270764307803322080941060361424152962431343991321154447493759195423559488569402192037913405369148745244878293928379263103860894693313522248515144798035591744607 1 527526530827341135939594886614288221280608122680347726679061223525348399296361336443438366681604738860510034234854992186665094392239482088141538384009238655217610544944976125935976179837545706644733132631326 237216800 832 4626066139044284347271990448871475080917470286039657315313162350732337484687477002484541782815289957368360445405826072515400199628485437928828920943803274057373236052715232833945088224597130409086645567877784,
  .ecpp 13566738735543888265381776989827615622056022783124579470810906072577050109531345065235786628973259479089699750171441351244600289389846120371733706841145161941962768260862139652091572083945693621222831598757855671231782097 6450931682934119932675654296406058306051483233675148016512963716658181593482090742395435568852880090564935470521987150767235589395598082349789528661050955382232733035300855733503959058003365688786533956446290043178370328 4300621121956079955117102864270705537367655489116765344341975811105454395654727161596957045901920060376623647014658100511490392930398721566526352440700636921488488690200570489002639372002243792524355970964193362118913552 1 1059778341753480100954911190534973038667905138707558539133119003699798009014565190815332625765048416195219518145797697471912230489338733998888324206276039416726394688974651162112371961353189485641795527764165012241960334 1683783333540 833 5695967073102382601669102025322666423382058919995874864642750141061919499888464917401267975122522747749476409437091758935842582736857978880046284182952662693344175454981911018934604762234692441057110207219874349984167722,
  .small 6991,
  .pock 41947 41946 1 33590 [(0, 1, 2), (2, 1, 5), (835, 1, 2)],
  .small 6173,
  .pock 12347 12346 1 10289 [(0, 1, 2), (837, 1, 2)],
  .pock 3876959 3876958 1 3040887 [(0, 1, 7), (692, 1, 2), (838, 1, 2)],
  .pock 1213315928915516048821965749617 1272392076729552 953570798738483 729594913060017045909959275580 [(0, 4, 5), (2, 1, 2), (243, 1, 2), (836, 1, 2), (839, 1, 2)],
  .ecpp 1838805697719740606999388658857439722822377 1348940890327896817601302902170987529144687 899293926885264545067535268113991686096458 1 447544023899801918623670833605293909942233 1515520940505 840 1511143896512919458275966292850082615106926,
  .ecpp 35086254846428683394885833767959622468026090804805017 6 0 1 30218427318072144613983199298227052330640925481336271 19081001810 841 10001113482167783615397629419789005936496299525523736,
  .ecpp 74056533114628128985759354210730862693715736296166813403531571067 53701813486630923942889824106027058327606732752775934865718800060 22231395905755812600013529334215502640998486139590037551937352702 2 32888952065345334080296766076220366001656594639742975215670981180 2110699287763 842 29197472633009643106261578570048841875927959010277043521511400165,
  .ecpp 8236717237639236146214314794619524488595241277995977352690838682263193449100912847 579052660244866229986456568858127090433705147074290540400493803839806724566116807 1930175534149554099954855229527090301445683823580968468001646012799355748553722690 4 280320297987551507179566082998603645506756091178761073938089361873582660256706846 111222020410948269 843 2595772970491615712602182928415544993196836020111187484537902558785978654560588551,
  .ecpp 60378421196561089623005039402003692168029576984739476613988717532775825301507163248133706023888841 11286142408143251574792503890882774002435711738185864351711946805331909188709965367996759966199003 22386623129822755258806655797803317183165642428623528631898892372991508749032582783842533728237181 2 21345093542225817634167315330512277557312660121396127419026657950671640656216157920427104367109874 7330398683671024 844 54855630909137232335178211576029281767203066450160925878580657467310117526116728456478254062776131,
  .ecpp 63425999243792719518195430892919973974818922535893678767595469828396659688976594635788217043076389510753579 3678476694764243950710580989583044170755945243974815536986424402727240071377090097375160447387049711611511 2452317796509495967140387326388696113837296829316543691324282935151493380918060064916773631591366474407674 2 11638455709965053833364801731993556488132676672572543910018135013283863513654051869417430400815502245146388 1050474623 845 49636539220738553471397336946774302771710321198453255757271423964518352845489792809187275843438497892246399,
  .ecpp 600351329079785010345366291078027575547632299680665000827209539044225966266663878833630841289249112848056996876119279 424280939722198324789739069551370948744130204914851181777038548582875855196268113616961465740003602316578968552937898 248210550364611639234111848024714321940628110149037362726867558121525744125872348400292090190758091785100940229756517 1 18496085504395384255781068537515453602864151009412290389295821154675613056010451024451524263643668455609222106890026 9465382276 846 160910323078452274158036058125663810418702798108427832848326167138120444696111940297805206515931504936263809021722170,
  .ecpp 4047396885732228915342159476863393504780110973702929604984350030372479279870735931949061618179707161473225073850955471797502043 3752438143225808175590727433863890771836360349190415120141085138571312917879922947164049909371219288053955819649431362140214445 1152493133573129145279765130288129346297536574892633545099273415590048851963036654126346066854243804878228855149302417494308949 2 1584665570344875496913008312408748073001638322592871712225847449245705692693892074248826371151516163903923724128345318249632929 6741713876 847 1081147792264939370401706325137044774781837366000573126474497652445831368949807550317987447392088028842635219765797492138283444,
  .ecpp 2417415499329496825763999833104660059357870487357306888939550899162874950146410879807036684073675351428222720506446649197410293443791193 1948732902520716828932203947094572904992569066339053512512495112590480827158841423517917326957350538396220356326625360067300134510811264 493350101903978944033469353694828583542422548440266712028479775339362234723757322409599323280341908454739330715601356979063325192610445 3 2152944740551463893261136389802414879871979639420185379483367897690362361497874145045684561518086983395308116696761557786274095270567949 597276612 848 932550185406494959677385881259638979457744969481288914998487728402069731894306317006027689633837524220494317451685223432220530023043946
]

private def certC17 : List Cert := [
  .ecpp 2342519898445228549765464976321147789712119053335335668893545633549465831915592061430366703704131648393837166656860176902108783676169728468940598689831 142891488425624188955123458733771451850866354660689672571832768443771466224298543654100513810990391595340097531003957496522949368406956487605373246809 1656940924580568492480392290036612827708656938664016894310252267995491532093260403389644811676748026659451509458576089599087822029717789971030647957760 1 1699357539329244466701163515112627842313498179841735026831217215730271236709013735886946622289623161327208736299807877255796746467231102635145294010016 969018316915300 849 2035851644424704039225775805497246718204620461913975468732880474428986477961272713129542006878675558675928785593528243369922007584157024867572708406313,
  .ecpp 184737530460496292396203256432536667399270064939137801822119765723847809236734340732543136637966939416023298223806142952440168822779080583392629774177669805055222877 178872846953813870415371407021979947799293237480752474780147709669122481959377694995002084681206084196467003042098011430140480923643236755348419305156156477910612619 176917952451586396421760790551794374599300961661290699099490357650880706200258813082488400695619132456614904648195300922707251623931288812667015815482318702195742533 1 36587102891996998015890107981186608676348627533478446572015552570019470481779649657551896815451289948419402743822722982607972609407845027621731828625175652766873977 78862736911268 850 139099137520771176597194905232552941807567097069174388047188047684887710501660562325218449385777688988967916797189373253862711903123880429556104306143785852461938310,
  .ecpp 1877302784539563323330217491867437614111382399911518342116381059285741437463694370525585748335519183581076555181886146659898873412176415577964665405381119624518533139137 894295332306527111747538334813661963215829496140669080919406249564096491423471282962017584703433980094725740230027116022011207132642055676822753787274562046924076550592 1788590664613054223495076669627323926431658992281338161838812499128192982846942565924035169406867960189451480460054232044022414265284111353645507574549124093848153101184 1 1317086063798371855630013916191829322683156800745895936364948795362982751920664473241939913997106616433616474090422686499319114021240967184610186855472349589342820065561 10162 851 1703186987117543150475081507373333813528586050025686238255764840611556263672770349554664682601779851992616959651440181203831241870949076343582162228362557190549330760322,
  .ecpp 79665220964720909188841109484886582592430623522645192366050746631849723640209334307624289094857156812891183969286151574966479336310490210820414597927389705963772556657525577 60698702473175001488437008024291430359184426874973763643700728669008110208155655424815909911639569232838588674900452030518044634938715060350930248361618640541968025339408989 41732183981629093788032906563696278125938230227302334921350710706166496776101976542007530728421981652785993380514752486069609933566939909881445898795847575120163494021292401 1 18734134244575553552335425249538874840548241542558751744587419530711446361901964664074389041170712824840229963446894265958215149026645137405065682290084355036202721724806133 42436 852 20318693757082968256135139402765783733139014229994896499618580670767795827626906873257955904723228578797185758073818102729517033424554307258390230721222727878528914978849227,
  .small 821,
  .small 409,
  .small 631,
  .small 4759,
  .pock 151651 450 337 17363 [(0, 1, 2), (2, 2, 5), (21, 2, 3)],
  .pock 377610991 377610990 1 275688001 [(0, 1, 3), (2, 1, 2), (21, 1, 2), (42, 1, 2), (858, 1, 2)],
  .pock 295596904642729 295596904642728 1 90665578809318 [(0, 3, 11), (2, 1, 2), (18, 2, 2), (352, 1, 2), (859, 1, 2)],
  .pock 17764384310591269043309 17764384310591269043308 1 16951165679823029853262 [(0, 2, 2), (5, 1, 2), (23, 1, 2), (97, 1, 2), (857, 1, 2), (860, 1, 2)],
  .pock 248701380348277766606326001 248701380348277766606326000 1 126620699636498830295247389 [(0, 4, 3), (21, 3, 2), (5, 1, 2), (861, 1, 2)],
  .pock 770728719295149358157752048209044633 770728719295149358157752048209044632 1 342321484361431001040933644320362508 [(0, 3, 3), (6, 1, 2), (674, 1, 2), (855, 1, 2), (856, 1, 2), (862, 1, 2)],
  .ecpp 7941657308131598299248043485160702906721278762481 98880078502632633023706054238921794071752185524 2713139155045621188431818531212848831621594377843 1 3144274763959703591923587788027078953846444380825 10304088986582 863 544661044860985821844103614146187813193072046489,
  .pock 11018970098459511324223667855225623676046707070154762691 11018970098459511324223667855225623676046707070154762690 1 6789947642906340688507407209301153839387427174381460614 [(0, 1, 2), (21, 1, 3), (18, 2, 2), (854, 1, 2), (864, 1, 2)],
  .ecpp 39912057700570326202576210955341517151412182471320548941437659794919919 4824734308021854116925930477009954836932554005191878217647847549402884 22515426770768652545654342226046455905685252024228765015689955230546792 2 32278341054391651307730552890090417801574084168163491073598584716034783 3622122334840546 865 38614459543720258295175022379478442804252973371666222275789279196042784,
  .ecpp 185456790401910053188643227363971195840428998346618175111799732643004061785974081351 88917018101953470414676349054942485596655889743910276384507894196559226450219316068 105851433805932773287417583316446273050345821560550997941370618512269620457733339399 2 95375311704810882172667704357406347895438624962232412629275285389709654693061401631 4646635655652 866 149972293645565576883422008108174768734538265110590153233018847502568423219520133359,
  .ecpp 419333217333176440559124349236990074076049279468190013142255432158375372363465813935443208412653 106681594922917949925718977899188561578951951075156469290880674217414550661665785603239626146662 142242126563890599900958637198918082105269268100208625721174232289886067548887714137652834862216 3 333426451852268180965466754994417291780375430147887789710141014575236226911375323866840870285056 2261083114964 867 298132571673539487583880924809385178110134063056941700425165286080605122979195599422268586168284,
  .ecpp 353817194107882765682973465820020735142876652434685818788140779559062385248698970169949188915715679402453717111069 101652429508299786388053662378429758788061577427363532199061406390747095241652083894186722260935593165353124438789 67768286338866524258702441585619839192041051618242354799374270927164730161101389262791148173957062110235416292526 4 251094155255182941698420307741837004095872125407898375670509430907539660193905754603959941235278783942322636006641 843761427625613872 868 346241027211094097785986032289615911513506928096672010809191251996241052244716597824893904615274862080910378430565,
  .small 3701,
  .small 1721,
  .small 8293,
  .pock 530753 530752 1 317378 [(0, 6, 3), (872, 1, 2)],
  .small 1117,
  .pock 13841 13840 1 8517 [(0, 4, 3), (21, 1, 2), (473, 1, 2)],
  .small 613,
  .small 5387,
  .pock 73750045815401 660446200 111667 34205478970712 [(0, 3, 3), (21, 2, 2), (876, 1, 2), (877, 1, 2)],
  .pock 449240764907269540633619 449240764907269540633618 1 233912565436365500681549 [(0, 1, 2), (43, 1, 2), (874, 1, 2), (875, 1, 2), (878, 1, 2)],
  .pock 102486419017640198693717544184171597 102486419017640198693717544184171596 1 10155853575778538341836950978645005 [(0, 2, 2), (2, 1, 5), (5, 2, 2), (25, 1, 2), (3, 1, 2), (873, 1, 2), (879, 1, 2)],
  .ecpp 269825890449417479298660302428998819032339472731 18891223778793392630864178367173286333911051936 12594149185862261753909452244782190889274034624 1 19215832257463121567565210524911942622460267820 2632796550370 880 249879634853553785240809023236640865700723495320,
  .pock 54795702180686802861013336896676222171449435443266019 54795702180686802861013336896676222171449435443266018 1 24645687836662883185810890450564603534338006963186207 [(0, 1, 2), (334, 1, 2), (871, 1, 2), (881, 1, 2)],
  .pock 2433586725248662288663324318255184379078412326906330435829 2433586725248662288663324318255184379078412326906330435828 1 1892996504848326766902332950985796059783122988498286969671 [(0, 2, 2), (2, 1, 2), (870, 1, 2), (882, 1, 2)],
  .ecpp 19871294446147859139465470891312508868113465118544853516952666224136148977 1 0 4 14845030902611994267734811439277926304196815461000231722503156615167870128 8165435092154944 883 11968254710753796802184875034870175230648167003618048108190196037299631613,
  .ecpp 1767091325442087317989661888036246102701728550322782056542892779912040952747585427860512913 662109517843180557686023314140050181762300796677891595000992202223874441929189777238252030 1619467228856845250450456801450864189642686231333782434362589988090610263117850136732509962 2 25587393343568372159809770490514555701421257022242434097045269812037714222202440824260696 88926835150623316 884 988991749640309143189403849629123776590737479261665037454600096783039220408969107336685400,
  .ecpp 497880373953008128101310739865699088316199429139329072639731816100301319690449020710377940634148387209604513 143543378275087412669906539882067807384687604353871316998101385312433556358387577201587383169071286142272443 146557678281619290165481306363093299071492395086685008233850073641244308067659243531705983474138695667838468 1 490186652817861615511304236880856834011558360607194358120313424584081999652587441527702647226672344243946343 281751354208277508 885 145528422844765393227051464018163491278359650966352402381663499170840093135871231876288844135205138969216534,
  .small 1399,
  .pock 12301 300 41 723 [(0, 2, 2), (2, 1, 2), (21, 2, 2)],
  .small 641,
  .pock 32051 32050 1 6950 [(0, 1, 2), (21, 2, 5), (889, 1, 2)],
  .pock 108721628750057878581116016240187 617791289162467038 175984399031347 103794926843822697847398039554709 [(0, 1, 2), (2, 1, 2), (25, 1, 2), (674, 1, 2), (7, 1, 2), (887, 1, 2), (888, 1, 2), (890, 1, 2)],
  .ecpp 83254014366110491930871698680877325765833507 78843514258302009771335085858489708341447974 77373347555699182384822881584360502533319463 1 25362689675819113866852347661604274052233975 765753928848 891 35299722565635223566247194526496109587062754,
  .ecpp 1159352396911848501186673856022902307108029119749114935101 0 1 3 647562857573513417803510885990337060047364236769769255453 13925483422500 892 720681667740973525317709847487606860691751936683978066868,
  .ecpp 74951095141517240162844640059447604161480865435994165782688323211790553 19290837241840419540465755540021778406851866476672004777720451908487227 14335394045123238359656091760440858581852311298243905403942624220430388 2 58834283301065352570325223268413492384489055031228400213369943902674757 64649105260112 893 50573500376630148892856979486618020143278599765392217433828639703883103,
  .ecpp 25705008247228598414583792194020132351294098484793557875852673317008192167992568741 5211062343987477356574062487001041351442691455379191912488903650609455573223636893 24084755290135702085154611445348143369452987597034627800553653745484735542959895018 1 22468747040389848282846417507524583330864911311823736816969242701530083299073316549 342957073525 894 25336908557126547970624141070395992064701458070495222522401279165827047865214135897,
  .ecpp 53012373219474432483920304152163270102146509398309403203862559285082947836125138058909579067 15982113867306068619592278432130024370231135967464389549224635465445802786512973090748106564 21309485156408091492789704576173365826974847956619186065632847287261070382017297454330808752 2 45596412022523019900464991590910629609567906050927906700222532473051844618625209447785328860 2062336363 895 45790833840578201626431389786742618307930636403194281405611409432363526963614295571042474088,
  .ecpp 1204875240820997976572471250302984328415825479019709982446322433367005818270809095216649569747671889220699 1172700463915570409013895169271349901852930260960371782642214588374030168466597930872391083080228885338930 781800309277046939342596779514233267901953507306914521761476392249353445644398620581594055386819256892620 1 371455510884660207105978931048422209553000182618805753843353243430877093651295116630820372658295186262217 22728189055652 896 7596980789915669426390423507399150803680835873986140434887732666275887745462469892730061347270214703059,
  .ecpp 4654683669341605951078583513940491481410644317152775761745276688300776515962523401661021345087983971670687314899 2636734969570978272003511448575299705862515367689943627090068163025317652362555534040990172020673646766082967594 412524179866900395285626255473405286876257612151407661623239758499905859175058444280639332635575547907652413526 1 1762292271589556837094857340554949976087844683901718191790953938071323556782791973690585521723819229071210328010 3863208 897 1372157125221300791528998542330989056605884253454952833773038746387054256339325031456786667620762747649751970836,
  .pock 22727479 35346 643 16909374 [(0, 1, 3), (2, 1, 3), (3, 1, 2), (546, 1, 2)]
]

private def certC18 : List Cert := [
  .small 2027,
  .pock 1707490613222501 2853002500 598489 785509937256279 [(0, 2, 2), (21, 4, 2), (551, 1, 2), (900, 1, 2)],
  .pock 1629892196297883579809119 1629892196297883579809118 1 1264068420215631075937652 [(0, 1, 3), (2, 1, 3), (5, 1, 3), (899, 1, 2), (901, 1, 2)],
  .ecpp 3967361189543118794002497214586157942703 0 13 1 3683427493588734073801551578530257293695 2434124906269588 902 3374270216601202016719562324002544422644,
  .ecpp 318162857140975200600051956070624938767923334327211 251045241047868902462051176318129745593083918238467 16564130922850002682682945686881388689521889990745 2 185783966989312276801700203599757368512452488367423 80195082308 903 161055538541845908595948693132575586333140713334813,
  .ecpp 457888066011677466730243775585161367279868354660367489294070909677 81528122294028369454230581597218850722613519513329056389533540305 108704163058704492605640775462958467630151359351105408519378053740 4 175413022548787936121336301944807630124404637233410131601276355799 1439162541241548 904 232865275470283183695147299700271014543257368896576323841670293997,
  .ecpp 19328578007890766503832012325187396119924640031642108804325382433600860277 14314693279552740137257779868938684094146277828419485757730089740945132355 19086257706070320183010373158584912125528370437892647676973452987926843140 2 15207025135717138816333929236248386692155175554154976395165159706589293313 42212452 905 18863329854594771426892401493143995336078759779382794789763102340219233250,
  .ecpp 148092941601316194436866303435284376770926003410747072228732252850887000774092537173476473173 4 0 8 116265987952981929551715556725324013864272731499803449218484898692041027121696669125860143477 7661864289284923720 906 54929954583253865460222805015590353904408062631542066129185963692112111722500323576748103409,
  .ecpp 6549923758702735390139183573072808204317151158828986996794832713116199613609647330495585293499629115294769 4811632782634837815975625835013068819290019539972348968824984347756603101607239132539784062495436157843987 5391063107990803674030145081032981947632396746257894978148267136209801938941375198525051139496833810327581 1 6465108551875477347456222504644839667549871508529011549585064527401065248372840291654093420034817774125233 44228466852498 907 1520500421884363290288045333727475355995049018115553175439216312300622348937956676216936644643926962241658,
  .pock 145009 2736 53 109603 [(0, 4, 11), (2, 2, 5), (6, 1, 2)],
  .pock 34123 726 47 7690 [(0, 1, 2), (2, 1, 2), (23, 2, 2)],
  .pock 17183 242 71 307 [(0, 1, 5), (23, 2, 2)],
  .pock 22759549856741 51892660 438589 16138344086259 [(0, 2, 2), (21, 1, 2), (245, 1, 2), (911, 1, 2)],
  .pock 80295691894582249 80295691894582248 1 39434349254217021 [(0, 3, 11), (2, 2, 2), (5, 2, 2), (912, 1, 2)],
  .ecpp 8345305963749381702697685135773 1 0 2 2644730701558296444023895633564 103932175772340 913 1039740896723891914585765757957,
  .pock 10010125204096660377520214118782346041009 10010125204096660377520214118782346041008 1 8257244851702710921020885634226488452854 [(0, 4, 3), (18, 3, 2), (910, 1, 2), (914, 1, 2)],
  .ecpp 120354264667270468454876423482554005701349410393283 80144482213052393942168211631767690199819808101542 53429654808701595961445474421178460133213205401028 4 23193973368928807281558803194012410696951923417290 12023252678 915 83301268518108215271155521993900975146726528097299,
  .pock 93719664904781519444129951322237588374451264619734115317391 93719664904781519444129951322237588374451264619734115317390 1 8157435950878112307556993136333128356425019018784118850160 [(0, 1, 3), (2, 1, 3), (21, 1, 2), (19, 1, 2), (909, 1, 2), (916, 1, 2)],
  .ecpp 1035514899018048500756459858168749690364573689073274736506130102613993 400177005140162566567290002447988954347359235448511886931919136323618 957127936105474044882499907077825763141288616347857748958699492625074 1 486550179380933420036699011221561161539174472866338438744101242956489 11049067451 917 426920278810657961486086042882305458701551415895918469352083894503196,
  .ecpp 53724684236454694886784742954492739427865401076992949443108062610513584586201553889 19070211267470071283242426919751779900475487067876742891270262400931565020685350252 38140422534940142566484853839503559800950974135753485782540524801863130041370700504 2 24514334864822482837303092794457540620376475165647443584659900868684157042377617495 51882096807492 918 17700179299606332260814433875957220159050116897913689613426036452114021931421087120,
  .ecpp 14955180554564986611193804218721228721328417989830703824690187486349960125674618339589480258059 3402295171460894085612085172527009973090484281243780170764818760821768860765546069010682995964 2268196780973929390408056781684673315393656187495853447176545840547845907177030712673788663976 3 10281078568026009655087832785558292011520427303560006093508544426825798634391142980069410402448 278367025644 919 964780692022774214881418702702814941889710296219828705455492338208667683332200412887400051526,
  .ecpp 113928037680978527777140672732116305813154440303874734475431773320488593551486986201473617910150485189153865491559061 11171901789172227343303730587841740102095176425590488502626935275587701238307526842891828721794416781909856122573 7447934526114818228869153725227826734730117617060325668417956850391800825538351228594552481196277854606570748382 2 91778011667310297519506547130040198777971285305080951638407756967961587510701368254124396149040536795591252081126100 7617964708971876697011 920 45638561475209460259908966144367564935612121100133663328537490583635024445757373111054744381852183610006078157121034,
  .small 307,
  .pock 78901 300 263 34836 [(0, 2, 2), (2, 1, 5), (21, 2, 2)],
  .pock 22153 312 71 1054 [(0, 3, 5), (2, 1, 2), (18, 1, 2)],
  .pock 34501 1500 23 15006 [(0, 2, 2), (2, 1, 7), (21, 3, 2)],
  .pock 262792550723603 1528601306 171917 37086046980369 [(0, 1, 2), (924, 1, 2), (925, 1, 2)],
  .pock 525585101447207 525585101447206 1 437987584539339 [(0, 1, 5), (926, 1, 2)],
  .pock 117940367135053895849724337 117940367135053895849724336 1 54240756366176739509361402 [(0, 4, 5), (2, 1, 2), (352, 1, 2), (922, 1, 2), (923, 1, 2), (927, 1, 2)],
  .ecpp 259438486662914385013557293087932985393191 210420932338082940204341424350467289082157 226760117113026755140746713929622521185835 4 43084005029886564099560668755575950701549 2199742912160266 928 194395278908218074355306577616369754387604,
  .pock 71828857543225559581871189690912393734462428612689 71828857543225559581871189690912393734462428612688 1 17110164684570710940919901146093460082472708039699 [(0, 4, 3), (5, 1, 2), (18, 1, 2), (228, 1, 2), (674, 1, 2), (42, 1, 2), (929, 1, 2)],
  .ecpp 10500109231058137125621202276150122977482980080874741428294489297 5039066532572137640190306673331370762343056277248873917439557104 10078133065144275280380613346662741524686112554497747834879114208 4 52027078987362951739032830010017608663593693340638220712338813 146182322679145 930 10383947873270445193443547573699218976846447329168408510647345866,
  .ecpp 925833751065109123209532492761900683806630358456725075840410217498643028166861 612465385217773787500848708645720234031176786559872728065577496117389004797796 816620513623698383334464944860960312041569048746496970754103328156518673063728 1 658407800032903244280386067065784260114961342583347568807575761612340343568047 88173725691024 931 184693551535924365405733084375467862352986583996731208677597087248717257112798,
  .ecpp 88819222212609748891254214687067541112355924682585821523130483463125405192034245597831981033 58048438083757352069970775841263496723890449661124613232765822443867045779041036388694637955 45462756591508258747812228325765753892374957732772341570668602374347810610079711965928824795 1 72465693004266343401027635194133017199071988084989979658813724843781352339289026338833935215 95934310139838 932 6053548550005398172134534518142918502522120197568063171526373020726168690998194034388891085,
  .ecpp 726249132949180692343134870494135104800832956682118086829851934608255104764443324431067580947037539703 56526626989287266665913305690858282834447234866514998444213068387952791842245133858717686587261885548 430505134280684453000755975800905977715101768449089357090660872829261007728964887672748148939885465061 1 34564626956733086974827489056005064996434021172751448763180733590718621001617135417347522981622160894 8176711244 933 331831921219207020076859247183065521112832856782353097872465045287695559864173359124771978298914081567,
  .ecpp 2573856838727999451242826997204162723186455470545925754037954780745077063549638821756481473773905618090032184297904684321219 2067243916188099222485547368519202793575095267313305408775199365278329596729423503886838958232733655205568634641382850197416 2236114890368065965404640578080856103445548668390845523862784503767245419002828609843386463413124309500389817860223461572017 4 1993714393083463468985030729513633335174118264319171435837719192082936586918206689206063197218833121261725380552259640058725 3544041186357058509068 934 15684341455719610131642584550843314880141157227985828782139402182882233636284832303433406772610764265093644670304390171014,
  .ecpp 479023012921407749334105968661048050698458704875732232479287547475868163056061739417708855745057528214142733874767420667988681555802673 92580893032148431596064721730671477317935599310806341184733692399974481746179930230405072526248601750245393415769852522542750961775682 308602976773828105320215739102238257726451997702687803949112307999914939153933100768016908420828672500817978052566175075142503205918940 1 143691024384241739640713199745574064200335660577422691380175318759450929303130847180916379547218400034803526046896838535809506489352644 186110977780 935 463339320135841373565766104464200672054428297182805933193453706130198652835541625358010020358400940465450617226859309184619103795909998,
  .ecpp 2920237824067623672781229606443862732526217328996139578136371314074447668225985916736318773377043640301034462264859785494420331562149356452209900495274777 2295196494659095880036549673978981806264001564205510148992696344850827149150656532667610138078076034338974968061451965278157565684636262622228651266508199 2503543604461938477618109651467275448351406819135719958707254667925367322175766327357179683177731902992994799462587905350245154310473960565555734342763725 1 2977401259618521273084262629416445650416146557727052122029034199120381389050750206545348001191295342767240560750492982192696055963390198236264767684487 6096237018463955636 936 259643376273833346527278485937120050911867998185923507821586056818020555750251327864120991337468622964467345138740657500538686119483559792730900030345868,
  .pock 966863 1066 907 56565 [(0, 1, 5), (18, 1, 2), (97, 1, 2)],
  .pock 1933727 1933726 1 1611439 [(0, 1, 5), (938, 1, 2)],
  .small 509,
  .pock 835663 10578 79 625068 [(0, 1, 3), (2, 1, 3), (97, 1, 2), (3, 1, 2)],
  .pock 304181333 304181332 1 133030832 [(0, 2, 2), (5, 1, 2), (18, 1, 2), (941, 1, 2)],
  .pock 16526780184557 16526780184556 1 13310138611673 [(0, 2, 2), (25, 2, 2), (146, 1, 2), (942, 1, 2)],
  .pock 48908130296444328583 48908130296444328582 1 42075452801569468133 [(0, 1, 3), (2, 2, 5), (25, 1, 2), (6, 1, 2), (940, 1, 2), (943, 1, 2)],
  .pock 756599776590019217422550729 756599776590019217422550728 1 527544751880703401978979820 [(0, 3, 3), (939, 1, 2), (944, 1, 2)],
  .ecpp 7034193632090507604035433208819570946908369349 309948698981829691492976665108710223989423611 2551363676684722329007128846345663798295738857 1 4748540985628239278066871685242907266320659961 9297113017655760259 945 2171135840825578709836598636818083451319474638,
  .ecpp 24707309621026189745713660082502622203462672168930807723285807996928027 11992913922630702687736190641192505499326947205602571386664835556161445 7754782023165540335077034160755799931281705551159825941124511409239251 2 8970070256254291681404477299059079824972540746423210760704531849606379 3512457989258303884693343 946 24431002405476542267455902708741618552072106458409447643035900154660336,
  .ecpp 3829220270431950441860750081500105405866533592071598704564005744344895666941115981573 3637972113882725980970484765656647162347496135686246717389608703937389564016908260272 1021409214745017532766562939375424143930127922176730251955472527571623751748095032123 1 213182616430685071557477427745756393676579995793482413207980867796659409775938870259 154983295598208 947 1752557876303168571103136665464978496452579185631675641358891430953773825629541437678,
  .ecpp 1254669604627655318136576835874804038436386325823985774021403544406644981745628769998138715353 1142840273071648443400472608247464297506873150243570123432147972517247010749311134328166886876 761893515381098962266981738831642865004582100162380082288098648344831340499540756218777924584 3 987147075702025995774075363999730361201946111651244645018435285450150170881404463983961505608 327656681 948 1087210092629061069309997463675466625984817828337102072079685213290770644044030907157705514651
]

private def certC19 : List Cert := [
  .ecpp 6094579090852648657024201983907247077208255305610388767846556875451157262426008455300570916600757515178101 5176138074301311080474769539570130634655522784330584198388661740585062174868748187078024623537794979736747 1419232352583324501308445698411004730700930087683593209643588868572989029103829306285159443491610814765131 1 4058791768852892518969522621105258986155818550814053609961655708170318969831928547123356813728441444146568 4857517125125 949 4752135951995789311595995012076551165314573657414881337603866127552554335733146545995451440328435544367369,
  .ecpp 21025369464987236896208404324262407527601588671092367743477134776061136524226683777276756371618027062557988517969386409091 3906988825474020384267212384921187538799576423317772458037393687779432628021791657923501348555391708835223912284816443579 19226231410623518443161886062736521736800494345151941773034614767746667853513511395415839379152540320152290895026012864166 2 10655549372147491022372219453749157149409554834348817081186734648834528894301069981043833807433608170249393229969124241535 3449847668158775 950 9137490963747221391151874745026926248746899229129172516094975259918829435632771445239310148873571014726401422626485612293,
  .ecpp 57457524900189830097076244798802324207539497588264687268508540540154160504182594784869346572928869985460980511875613215538640467437 2683027111691424825362798709512099362361082718456173734590930988618024918410831259086067254757123060555554789367422614657549144370 40093701341254169948292695672209615713267053537813907335399647685848123615062284029303609218457328697344356867495357220130793074538 1 25840155278079477092034601253612948553725970798873870963343860539179912789681436000610119068290019424955482928082635904806018649904 2732771236 951 25343612955118795441811496664964039585541208762818246404859499556381809400139123541080395813189755698339609651849197899385145455444,
  .ecpp 969555340567816273539311857253381866157532039403017525875314045527678631055689450571403123431577739337353065364807370174961703609559107110149 43832404020832423220125928803770769729839896327551538052681069113428352612303552742304298874429259005383810176303065634114789334641198877521 675591829725765797839625190704768423924914623820379375951996743094071322445328668875804948204004665561824583694073623872717661962800203991780 1 965978928230179008660783324993664236353176472808446831514945173251211122240835789867741698155369239266163188428227303751459664590560541595927 16874297009 952 470701189345168154454770197084679559543070963740185452912979221944674331806810095746253055807143421252897793951996250813702822011079999423924,
  .ecpp 411952015711750527632822366714352130315973068603099060301751934919371521794991820879462076890002111912945112445738040413307157261934839263284728014880229 277023606989955497473569399011436499761769442825131927518049416145045170143108557507410331984623646337951972744395210102989327523352796784766953618042020 369364809319940663298092532015248666349025923766842570024065888193393560190811410009880442646164861783935963659193613470652436697803729046355938157389360 1 85896040132794158373826894824828402916532191905914972097012412099325261915432667993081621237498763194291704613268381912570441080327856604339712047887652 424887573174 953 267218475001766736925639513681946059673088190599735315205441137404164154198948487737334219669318250139021015616138366533840624527748921824116979361402992,
  .ecpp 474873307633420493534346548974681357645627998177729316651905410024310124235629580626280239662068064136047862646129344684069188753798410824815446286854402436686023257839 80497014859874591885221836238262749591067846957096470218499599725820087177701047695678807628376511585663790690887821250073742015140266896920752350693543998801560549946 370246881662196723613045590141962738157797230089883857913603339833420140942220418881306031526963050481141102224678110622761953845959118481157465758365297623658389205190 2 386984109750472729014359926959332821933470885322364891845064391739727923709839826851156735936072105120079874750245879755853970183705512307717194592409845373025696992231 1152739371387606 954 458798308395408970244301562355214358507915615737849156264957663660883811956919613362709810447259252299539757934295170690995907705242007425102653513851953774054216413682,
  .pock 4488066599017 6078072 738403 1908467247585 [(0, 3, 5), (2, 1, 2), (5, 1, 2), (23, 2, 2), (18, 1, 2), (75, 1, 2)],
  .pock 2692839959410201 2692839959410200 1 1044170558100612 [(0, 3, 7), (2, 1, 2), (21, 2, 5), (956, 1, 2)],
  .ecpp 1670194911199419847535931241 426070130408015267228553425 340856104326412213782839715 2 575439634476546752517292792 620235489808 957 659384866185091129076753142,
  .pock 12302655715894926596949669521207 12302655715894926596949669521206 1 2485531162207367410177727615693 [(0, 1, 5), (228, 1, 2), (604, 1, 2), (958, 1, 2)],
  .ecpp 2357599135141043493995927766648486448293625307281 1500290358726118587088317669685400467095943377221 1500290358726118587088317669685400467095943376709 2 540454857545674745534009582358212626499549421755 191633350520818481 959 628211645078144090443542132184468690380607527077,
  .ecpp 116641298937821374546905611823408437634328695605656795805731774717 91490754390410434827657333272407224810776329786155518440867944483 60993836260273623218438222181604816540517553190770345627245296322 1 89886363580028464915986378828540993757208291546432967467923553835 49474610504912364 960 82177154972688678079238727714946093344541351968064371577234629604,
  .ecpp 9740666744131717079427022855522609486451855928178697513777814996125830766153 1123864086658784775634707188246293546198596955909955741636688114595514960548 7243020553860334570041153362512602021766968589392435503609668740480897151134 2 5596470228699696066781024883183062732222243831705868471649383461802801583024 83509587366 961 8825480020040993196852576839724405844912937394483864663750411123932570059734,
  .ecpp 41169517304981768792956339347530477327267712392103612984409790561488398918236748743802343223 20694599296753435046182302259574362532503663847515005879265324929954873225261315958464781348 366135480875168832347108619363746229566025504877331290201432164035579220476471955212032455 1 23928673558811375681367498025003011591092343855467265449514768023321187453360915781350923888 4226560500058625 962 9496485887924875560017857946659542566406182448165744919818638226683154365542198244366175666,
  .ecpp 69041446901377220961518873725426108692292865962854446103432375972115012430394368696849823356788634840417 49025639549956507559189762729455158861301003426870401802739767289738013949584896124252737623367884973656 29009832198535794156860651733484209030309140890886357502047158607361015468775423551655651889947135106895 1 18099956314403407432608108932793615518058893536264622627176095931236265596501565250571791375258092510637 1677004041362 963 54044305428781028670010805928097855333666025791397469264850533826217408844251997245043488859688335086174,
  .ecpp 2033044954651790978717445776396963816265990113938201806124855371001522581288423097474600617331608125530023504334074157 285938660447831104217817384525654205363610055069484807724378819169239409122848888523516976901751801983731130985194665 190625773631887402811878256350436136909073370046323205149585879446159606081899259015677984601167867989154087323463110 1 269022073380910344675084694487239620188077735630259627557964806847635939328817599106571519567679199440780057054198264 29446731577858 964 171351583849782550249500852157319148456584796589841533641973034224687957305459923486629785872490570996056924191921209,
  .ecpp 2383467537199289107551670899125533475932351821171447609852260249524543304333437536806457755463318471850542003998146345644936659692161168761 58608995591923659543305129487607203020090358006185916508957364475970471247263202585499101414441618731605038311830438536217663864612004645 117217991183847319086610258975214406040180716012371833017914728951940942494526405170998202828883237463210076623660877072435327729224009290 5 1824061521940818309148941103705783203407627735952697407594883085364193674900037218393137654757399625004217331088977800873269452661932174798 1172363420565639497536 965 539498578486221477629627538035012232499048969679036575258254781629972134739800052970531275041531930551784944479295206014109727087158995838,
  .ecpp 731185593774540401562519812414512107983788089435238413176894542925453302770811317722177110363227470241002202189486051747596923763209720387802414477 40147331266904418773091882843107486920523522846649843592589821713732141483224103506361074759016385483062757214106488841148791889668615457582764514 514221950027629880223741130171746396602874408187925504512989576426123629502690280819025456748162570482709972935728360392497143768585557230256785994 1 320231395835135195077165247096858003720257510847976279927261456347814594123376433577039957020695764506552881448595738884131623070988870636801867663 306773884 966 225465915819424720600764236645910986467373577221714502386327503192249798141121978889474466334457081306650737793592533446068924954542393831559262122,
  .ecpp 1251029949018931994709303007729349138831786460549756566902673879474755929122135374074712558973490084645171229684997220321863868289010212632559210937077942668112061 178231392571714869337764261588264969642227417068207631711886207541965697716970518910304232362716961946323659850164285596389453014198669565272507938425266296169059 237641856762286492450352348784353292856303222757610175615848276722620930289294025213738976483622615928431546466885714128519270685598226087030010584567021728225412 1 1145569515372112903300734541974005546782588169421225127147230875961848548016755386334620907580336303790180062174496132801483842286131189813278328219907047011368467 1710960882805200 967 1203986501704779196030288834787581350342970741242872542446750899936869708505608822150748842051226780125602167398335383977165273795430723822829322244578039148041295,
  .ecpp 359242231842849036891603825351563632575867496899582475878475774172223632810977963614677058946658693358945568196729832875164522825793747305561848523762785767475689726315496750781 126992743285571545716171530149707558121243417888576306959428118783864160025553519958752538335286943272377275217869383250085663901843134278092764523142146938099357379161350988527 289071068328378406585429981983464621686947056151295901238729416435893424304397347816562404095935488816151556356069121958502392811055428139310968872110457839957706414320300234963 1 10177916902290965921906073837157723105220107198077171325187485854932095263144206519841261081746349343200303449237462221169762617573173793858966706740988472953991979427758589258 287157179669895 968 48913511581742764968054334936386931760816656515092477502051597236628061531927917440547666509344580714257687542137539876433973570736145298053760214126617680257569450239736755229,
  .ecpp 49116564422045128675550213406373595179782296908915894631176147400137983577937811722502346708711808831737824423520277258583691223122202316355009063792207875226893190405235867604132389338447972880467 1569520733112256054344102745034641676425978005048756662661346806758140326878696441346715977133761115363737590303796261367493435485707270495115071479899780739711107366559215431383266542415938114394 17418535296089880261412806298814292844211417639671135985499613671218088077231734868398592887659777020821766534709289927106226031364538952448413068917335812235438468379451432822299640807759949703085 3 2639820069568514212539559336811502071165818010464254534307675601087876352385110328284470023420554546364304693012051068634575798576500335497589696332471119318695605911415081543486469635135062763394 136722690342073231361 969 36431982076710185392283430139433568724412385890061828949125539218977885753313298865212534060292240066304976482734790475555228413935185927514458337235354427863824608177028113317805170018712772786261,
  .ecpp 2042002971870066065922491212196382680607147253289366532826965484994220499915473279749837677306845163604089751309922667613087659003103218999949040833545065851955657836036977301380850409121915247416884462573672487 276560699344183344735328123358693758226942021317483779028512950657844334867958347721221058336548602862891561865722365001401482573704146543592356179682355857500487981504080413730616103647309486199318303836508493 553121398688366689470656246717387516453884042634967558057025901315688669735916695442442116673097205725783123731444730002802965147408293087184712359364711715000975963008160827461232207294618972398636607673016986 3 619951559405113878378741835845346199859502482379765073419784422238365518140985075885511679657932611046462635657333404893661144610388941150075624293218221230579315329365252089178442804951784848973336466278693617 41574629575548 970 1423527402534343802509614107694323678168118485185785095293587203598251765868983826087906737576044926249258064304646672352713268846371138596219040650722793192153406648380219521585808837515484380517696563380460702,
  .small 449,
  .small 251,
  .pock 18913 18912 1 8076 [(0, 5, 5), (2, 1, 2), (43, 1, 2)],
  .pock 9494327 9494326 1 7549099 [(0, 1, 5), (973, 1, 2), (974, 1, 2)],
  .small 1931,
  .pock 50207 50206 1 16950 [(0, 1, 5), (18, 1, 5), (976, 1, 2)],
  .pock 4016561 4016560 1 3903863 [(0, 4, 3), (21, 1, 2), (977, 1, 2)],
  .pock 53312467633864173362279 9526632009118 5596150621 47028287187916480200433 [(0, 1, 7), (5, 1, 2), (353, 1, 2), (225, 1, 2), (978, 1, 2)],
  .pock 639749611606370080347349 639749611606370080347348 1 462771983907694016064742 [(0, 2, 2), (2, 1, 5), (979, 1, 2)],
  .pock 2558998446425480321389397 2558998446425480321389396 1 1961898808926201579731871 [(0, 2, 2), (980, 1, 2)],
  .pock 21817779302484231190395754446835463 21817779302484231190395754446835462 1 14832011264338636570838916119667564 [(0, 1, 5), (972, 1, 2), (975, 1, 2), (981, 1, 2)],
  .ecpp 23366506620959421959548019368525497118438777 124720131780233740247829400970847170483552 15660817835159770466530565846330896192614886 2 15662879700855093993441797857761520195068403 1070984645 982 16636341923959597803552998174443832873226361,
  .ecpp 4385828668015481767710770237596539636436168564376438175999851112465343 3043751436754738097351733324781354558739753965539646853787087273160474 3491110513841652654138078962386416251305225498485243961191341886262097 1 2635105909383730426917862042233618763420737299915800838074822296172075 187697234300374889302839264 983 2173499641247761658319671994496777609858732954673438545279623753859162,
  .ecpp 19612826694706736135319762827054109206405858180191867975599947201109752615216513329967437 0 5 6 1801727607970413437815570651333726967587697603799922218680271049615212713042520297037399 4471863398982530383 984 10646612662675281285528816209221406335332740945148709676443960056733949476106645345434610,
  .ecpp 5108163849071033472222486403235526992778937022951540359569037608028889230156313803150424953634790320429 3968748410155382475105952125589210677894373859192056101543245826561891421286798379027870918837023904879 183500697802809827918783097550087244413561455971201109155290160720299331559417368886736271481241552743 1 4578931190974499541498902735663761663666569931398986424085331685140379318805784764353299161993923236781 260450159917523 985 1491229739376250392659833919137185544518051448203249624208974055386101216649947132225231468625248009003,
  .ecpp 482606912159782542906419752914300739614957797444852212905387537805131416261365029062212271019541420375173999696429059 333052659943184005829279485121815390474289355262312067883449573950687083465397136616710935453010046311210827803493026 444070213257578674439039313495753853965719140349749423844599431934249444620529515488947913937346728414947770404657368 2 199496039095351409525977215915494957002787788113006476125522662939626317532931386123368878671971708885066199944615356 94477570888324 986 303115941261937287056852754946313118602080594784474217507389223173922017386875671057119256646883299388543350809736363,
  .small 487,
  .pock 163633 163632 1 126469 [(0, 4, 5), (2, 1, 3), (5, 1, 2), (988, 1, 2)],
  .pock 101599 1722 59 18945 [(0, 1, 3), (2, 1, 2), (5, 1, 2), (97, 1, 2)],
  .small 3019,
  .pock 362281 362280 1 189062 [(0, 3, 7), (2, 1, 2), (21, 1, 2), (991, 1, 2)],
  .small 881,
  .pock 486313 486312 1 469650 [(0, 3, 5), (2, 1, 2), (75, 1, 2), (993, 1, 2)],
  .pock 514618754987415244943060437 260743136226852 1973661751693 435173547842191183285588565 [(0, 2, 2), (2, 1, 2), (25, 2, 2), (6, 1, 2), (674, 1, 2), (212, 1, 2), (994, 1, 2)],
  .pock 33716353868869173486521977258474229157341 33716353868869173486521977258474229157340 1 522126259950143981403364629667955290677 [(0, 2, 2), (21, 1, 3), (223, 1, 2), (990, 1, 2), (992, 1, 2), (995, 1, 2)],
  .pock 86375844924371825145919513833345462377592983778569 86375844924371825145919513833345462377592983778568 1 10440712803974068283104130731126556697562039574022 [(0, 3, 3), (6, 1, 2), (212, 1, 2), (989, 1, 2), (996, 1, 2)],
  .ecpp 354205428506172957454937666842730320605471098336598334206052799 142926213011064993665328316808961277843487993127885966676395936 176077560577377739401365745149473446160482645431883375243939715 1 8494365800171441291310492674771713646085363431108500813345259 4100746323423 997 201056174717935947481646697517061510431806240574734996740489873,
  .ecpp 16221200061459851524016482537691504870385981992644893919962728520800570603 15320612152975249786660706351006610743591274322587288666085608170864805318 4206282809173814858197792596983976121069050437471490968151415707019169821 5 1312177558279827947066507434288157591628222349590110859742280148102509079 45796023313 998 13498668228051668077810931593909531533635670061242587724174542120554505267
]

private def certC20 : List Cert := [
  .ecpp 8919421453172126270226934751676217483190590225908906514589530190036943920118189031153 7554203883809045718661587595807408684743050905616726946029908222174146381324588669238 8009276406930072569183369981097011617558897345714120135549782211461745560922455456543 2 4896346981373546827391400762131802502789653563320111166015916872156721531654503132101 549861996608 999 8312009097600239294903110793915820909754714656170496804373620157238781559476115256066,
  .ecpp 4934054015077294417339839941066394576405544765741307530048470886353086738258709650647948997279 3566255509133807713248989587618848943138479208002244317017304754809969048390438330303889824667 195678992366787937362484938666646479961087084872781712585852567936233098293013372591655857516 1 3886174863577870245050156559623877846977041573355704097153039018072637661915118541624525437626 553180948 1000 811985660868480370627534711410227235158844783878859615096994311886317941060872030960733046472,
  .ecpp 70411399558423479787498867358975911087747238266614004739546108921832817803452035228895708644544982403856194427683889 47243038367575061660912862462707114692588854090437752985376971272829958064859749363879648733023643204609002593140446 8024892392242214511442285855479439432476823304753833743735944541275699442089154499621196273834101335120603586199001 4 37739995206535576198656021285555396990202395053394406285540918329531037656484170799257556467329593449616566988254579 14270496298431878859551 1001 15809286866198311771131194218763512464503870245145701055683595154235987085520434394781359013631468764704754021050542,
  .small 521,
  .pock 3942573721 1187880 3319 3834042174 [(0, 3, 13), (2, 1, 2), (21, 1, 2), (6, 1, 2), (1003, 1, 2)],
  .pock 9880089744827 9880089744826 1 3656363910474 [(0, 1, 2), (5, 1, 2), (19, 1, 2), (1004, 1, 2)],
  .pock 11796827155323439 11796827155323438 1 2105676828112840 [(0, 1, 3), (2, 1, 2), (1, 1, 2), (1005, 1, 2)],
  .ecpp 17760798448650058852057397879 16438178438143537312203302550 10958785625429024874802201700 1 14745767082781668596245990230 1505557232873 1006 9425188032746145630331887235,
  .pock 10372306294011634369601520361337 10372306294011634369601520361336 1 3874222540926629841247685674796 [(0, 3, 3), (277, 1, 2), (1007, 1, 2)],
  .ecpp 102888746138732177478215231292550786771074581 80130341262962715721569983723728541136065902 19123978795731084654974912051635431833685741 1 22797247264028642839690146621654783327672583 9919563038563 1008 4203240761382844174019840544785702818191289,
  .ecpp 9811040575971567916203659159090282643648383869571118328603 1443610184544778717675154181688326666213500740173939838216 8465507296707416901035978348311290650716923566612665336690 2 8706853463980933429434708423661135504150940047806501560009 95355818242188 1009 3775671253710566468999112946228815175596734295449751673027,
  .ecpp 11227110328264345599063916290885438826073690125252980971985753741259 48655381058174353989707132735726567029650457893423720565229534730 64873841410899138652942843647635422706200610524564960753639379640 1 2412411218413501968687730648237377937987223739810781887967035373268 1144334308 1010 5106579335187904894416090899210749855837053123167313293985284919232,
  .ecpp 284414703348607600442973427096511666694751092851052306566832346756364078664931083747271 234001133071972138586088985785963703987129013609675307480809783077046906488602234310398 156000755381314759057392657190642469324752675739783538320539855384697937659068156206932 1 51543106630916049570041847589695501462075765432746109383230094604651663711949125324472 25332850130865033840 1011 45957140620784308905887030191154360466779455812183455441400805367446201299526449838410,
  .ecpp 1968771476242038561450900123127106222806624413272858297436948399255860444663211032831479783042606951 0 6 1 1785332012462578376255094796170982751165951049057727457866038154953104103401188254522026310350946031 6922185994825 1012 166645100341304431764077238544748796304840537604711478916501288464186360388844894393987511496992496,
  .ecpp 4654683669341605951078583513940491481410644317152775761745276688300776515962523401661021345087983971670690839443 4532845410904709123038624027209605031164110878225770841193886731574075008800152266773984891112776706786022257257 1389110211864672879639581855672315226808170187148252026513238953797990162437679620704291843062384970710672170233 1 1613139875891058729134703618639451023358784713780781306234980790167886444725778572726220622352259643016879696891 2364257977887 1013 4487502537312955658837857647420442517052886073373346259884824257882161023216609166436325473873033196047068541578,
  .small 9343,
  .pock 32841881 60040 547 2629395 [(0, 3, 3), (21, 1, 2), (6, 1, 2), (674, 1, 2)],
  .pock 127646144780129 127646144780128 1 74808356975784 [(0, 5, 3), (18, 1, 3), (1015, 1, 2), (1016, 1, 2)],
  .ecpp 8360979287711160789631133 5329513113219394889297035 766015646242542996320979 2 3110072850727652160786402 65501228432 1017 1611365067284706099499857,
  .pock 2926342750698906276370896551 2926342750698906276370896550 1 529846918800891596338437948 [(0, 1, 7), (21, 2, 2), (5, 1, 2), (1018, 1, 2)],
  .ecpp 1971254317059036636204566672273679699606199127 1720936308543603412559542332937339420291126220 1804375644715414487107883779382786180062817189 1 306701521775976488846379526038243973382439762 673623866031495008 1019 253360234449430595388173638470477663126133120,
  .ecpp 436407764761285015815902059500347289254095945443348484958893 250105034775473283917885390824760434777201185107883927052462 312205944770743861217224280383289386269499438553038779687939 5 167028089419092398520339725825387779270389041417515392264765 221385825758075 1020 233471982225361612851032930446964517940122528042393286961044,
  .ecpp 15667189763799749120961051665204410275590785529166735650759840449437167 11059614731954832218177690039038496888841889314419686511908178417904214 10753399500183192192323880688120972503488321832787728955094193977285435 2 5995592563528983777222005718214750805704103972780174139222912287905979 35900346027 1021 5670590742554389298970486395280258993194591110696100165091365324386527,
  .ecpp 22534979291328729877303014339488336343145238027249230096736035183143667318438669 5179532438175130602761140190550022986623275746840361298912791739164673711807527 21929362778452660721883529813725588210927859680619968463041079107648676494702482 4 14268382522865276120776017097382964932907477087567622165374162990383870154997357 1438354908 1022 16253894870485437915812983564811970701768433907814104503003322026493695958500671,
  .ecpp 3354768076114825814184802185344327972425261189986503913668844597068923831075243686216633581 836509511382501021382690835674083435920750052188801216157134564547720625093591178297517920 1675929032959942618983394618897498281422253764788035448661037908721455027087475347603889807 2 2964260243669855536273127672988015902072964459778437755083028692973515579767079077838252826 148869365831 1023 3157577939273283400187013113484968168953015150521602127898777138193484189179141628717361097,
  .ecpp 8770565911975621969420631151244378347782583508420400083862551583047136589933772538562880146939760781 4 0 1 3775018834044536156286074331417812791830507799634688338220289126723380717286878656349432337752356972 2614358344 1024 4176020177669440773364888600175784873041078601094856764855728173012197699456509621061521051394381179,
  .ecpp 24375145030004326530080379071892633636690370057940074635723116692760809853031190709550769206875906828526131687 18325186328481067665698884967647323851070721396532812550620492844704994210993261866715774738857854985736419175 20341839228988820620492716335729093779610604283668566578988034127390266091672571480994106228197205599999656679 3 2858453543302639681442718654613007083939315951428841506467553326803937692428441801374372899928986617837187872 2779198660 1025 10474229617941968957190715558718968055154350260327975282622266783888769716909088596234906156733154154935421686,
  .ecpp 921709780562553205388683616766509271527114360962146179229164545189362428304560640444168260590255059169742174856752898116273 280701767340934010166803186456575646709937944084255056796749541664023881217303244706614970188429785175013967290875724995565 494371105081473741907429996559886854982330083043552097607554542839136730246389043285799400322371543173256703146168116035801 1 849025295028945685083220967840718534439488874633463646039807826062797318090866768325445076108028831869204649000494129925638 37813509598732 1026 261932645321872612228704815301005645243169032900207168338215929779402847291807431718535080427298882212556700519011035976515,
  .ecpp 16600343105963919842442652260436385891796985876914807633384580662526280142902859824372601650851832851042098616159186443604336659283417019 15478435908498480804473123867222698735992729415689356960832700791974574558209377176972290193094904723688605701869438709934377272885150783 4037571438700721230188179562527212422859986677337668314392353726773152601376309744923785273274706780542708986333398502974833037896784025 1 11114184814717169097899040972392218824118980753218655397624553392233694446161292573541308083308714237053644370009317713989664169342384478 18010379683540 1027 12571346177346815336371196015603065662628909230744497937032685375145692834197916048806705976316540535455437424805222322202268559174465745,
  .ecpp 468600155997072904342596296193882112455724522388997498866728456864164509369864502953755873229470497316481042195154096770268053937950002342115829273103 327772817358921542508772658361742844943432358609987725040570464764000640792183921009278276068321872719401275910461494100316580340994128216776119739788 186945478720770180674949020529603577431140194830977951214412472663836772214503339064800678907173248122321509625768891430365106744038254091436410206473 1 413379009926084632266406750301719401750140848457054834014533459193506847960652285164956617907230999949685238809124983787722816175565423966400247306605 28228341607513 1028 118846589878500289232856485627573214880708828541150709242240457076724109178763730326451163771025450687588536530267176510421216072660898232309955236336,
  .ecpp 10125498690612631834667279976345291717546275831893771829440963954080327364120346082381361246355676743443519529222939794385884082272985828495753273958910544146975884155155373 1953110250440264553806979532349012726083893560797455702742742684967325189747396201636110593667485133483583913983992859798583791580802549277662804532267235348619598441195012 8052405960701930925649506339129536295753446261794151688122471092698435035911828189344981226682107917951402295471288436122978582569192251848944052327451852997063655064233590 2 3561373336321881188222684188109408168229384923865404726585310750295491673566240463717560134822844319177509902626257735628117687128604569366303148454135396584920431488435258 21607971233103645047504 1029 7182583911227861342921940066349212339106653270786045684020659806902174032264787330098187413767765192638185706692224575607877673858068484661517071752328199689613780166386055,
  .ecpp 202712483786064889330038945126432740185276442154513312025408098360688153829689328569274841797863901018681671484610031463790767449703742989091897667669150227030730270795302633137 169733966441673243094177717286688189909117279673314613981120980585199747975875730099828892553547410845602859471783477291635948280326494081279491473451709417018095301173107257179 180726805556470458506131459899936373334503667167047513329216686510362549927146929589644208968319574236629130142725662015687554670118910383883626871524189687022306957713839049165 1 79365677356819637058099027073898134158317625968165855013664955082717651929018517664536382055245949433271264511867555245285410734968278334085496559179440215258061422942943641405 20020 1030 101466324520684583457994499736405040142115925517937919158660855606367847607436524970516804742098708593318753669828259715781969291566538902779410985314412954940109342960239177307,
  .ecpp 278951019535059221817486157535443167502593302796783730700162023923848345273655002001356069966154359905490740248576700595734208624260118101551091219335907404711485312234904349023559527821 32000284219724924697033611931077932097275242996703130777915752181000063972103638146491038057395257970529241918888991528180160090455500454324155817448991543242499327942576611741782018340 228634391983006047474368920931732687798095859193459994837329018857232315478574852196225430720629917231032816057569789101396352536780746006799601902822593660797655978746705048338082376334 4 191915297577948288068984946610439779879859602789024501108312838520684998422178055705410428229746145581947003520502481006267636262910650736724301487231912195972315286466857761467797223548 1376091962 1031 239675399978205715100048126501492448603380171091355385142942155986207366546750409029178675971738022088567978076726451581698330743182496521832617371053245135913958794037218005457278126556,
  .ecpp 408785941395282733730442136821988122087244735102404829334990365332540582905040851852873327365480821107745781307876309900409876842507875393636556237187362816716930957932782109410935593428662354506491 307053694334609831679536776212399682123064749017223646612176418717275360267143869933311295093091982181499931856204750949039417935641626272144077140480271358879952578639302688175486261644900769824086 136880964849291286419087610401874161439256508621361642592908314734673425086164592009166175213802095503502721603022127998445972685850251433767732029182119934028649466230548844626691286574092790094454 3 194948179511073008409458563042190226054790418537883969950174792973937481113688319179310684301146987275054706624281734431362273139678272624388858513712246406610752981317946142965992055211605358388620 1465439854196 1032 214567595382854766194159494394463386488684868314621411830190404695750731882304987256409851628567285477360702960813023611017163719717653079786841817870755954204113116243256241116197250690169763294338,
  .ecpp 710928703275719529135604333579904170326308923126243101469264005125989518135853539933998026291935245469819830830602710004410791982313431378884667137222254842276327476176978439731260327714499132454537263108799 209909160165255299416785166223081358748892318814613543209417179264282043850179989930562845109198790375545190066464741977097183157752597781199150364426875113796201926859755512268605176762566344410458745822009 613891908960649885701592999868657019383467494627237763119120789593514374657355686576373914267422690563576680598044967987671983426710686106722545001099419970715019602024489301333243669651376984576664005953872 7 192481720404689322733086298601870798968062167339009633235055014221215792069618637142314173948358512396455835547739337982739737155113655707482368608573909457413579951442998864457207066163119044289284279029954 1739122194 1033 256156805968337326781179616666653210108839602537294561449901618546127447839426573295595753027736815633756596511989868727494649053053647688626703377904539003499190759288752952976443391056453512357972679117404,
  .ecpp 8117588681468708990894721334863416829186849261225304090589279558562024603056398844785890455632888710125098247676264933702733510594098846431159395387189814385937004797630544816782601432536463335157102015033209050173 370712145547599716621599785043654034140103409872457347615097798626294770078856053993513749479937055217680508372831567472224526783856222527221401892907233271805261055335532540156320614818479259309761505790453085839 247141430365066477747733190029102689426735606581638231743398532417529846719237369329009166319958036811787005581887711648149684522570815018147601261938155514536840703557021693437547076545652839539841003860302057226 1 4578341430546409116951333232082937084015380202403189396792847101117055007127045554223979612947387317972688746268557399511071808289038257114947850646302764582970755323488653899377352990802979373696263660205711562916 11418288 1034 957089712968713468014569788472588180563791777006786969912748036916057134003816341022714680323236860506444540076350144700781892707121001575393343027703694309742713064535395920363911274668583673885840832322095370854,
  .ecpp 465550927418568286310105173961683648731426952240264418890631716553059672625156590887043832287161225163737685717930869789025570752845787529565378275361980784911014684296739555087575135762649758441274851008426817929726491973 456883229320525238771554423737483315057501096928919295826517597467515093836080569793538329869471828476825188915757861800404912874869750148384550117953751260563854923787299585383976036370613375699125165801622022929859695526 453993996621177556258704173662749870499525811825137588138479557772333567573055229429036495730242029581187689981700192470864693582211071021324274065484341419114801670284152928816109669906601248118408604066020424596570763377 3 68791389523559159224593817683059025165170518979951366356724266677961547447547721123104857111885407688833557410149144135162574779905652434292047404886936987465075511242516056277064244772478449148008396025372590342658359740 57350889 1035 64960295280881763068090996022366929609334433551292574451681729419771037283612211310643520120004356614418816185106233759432212259112642489669778274006221880618290685234112210296460093066103380670327206739050172072064013181,
  .ecpp 5775775165718423686896083536919108472296943291638384169837856749189395473448719743146221686390579102522461728392245466502408377115299672339204314801723577781990092214866919419476153843702216652417804156109600854120489926770632257172053 2454797482770534369601619154147791180691012412502178422965539011488322867209483226749232527103468355092425064251927635750547199113285832651622498708607801619612467196581826369446281354638318068937211134438639219909575099000616294964936 3273063310360712492802158872197054907588016550002904563954052015317763822945977635665643369471291140123233419002570181000729598817714443535496664944810402159483289595442435159261708472851090758582948179251518959879433465334155059953248 1 2986685462133814598936268871110519492705527419540109379118249621055002103261360474772799535219722657202512143104028738487557456660840421535119760774279965612816588806235879247352058335700736893385230630035015347519681880356845990108649 12406322972536 1036 661506449439450546594435502222271928376482057822804774759175848100020940400630693560556016548515149911057833350783822589697911552802374583906309675098626796517817920956571763608094561125749034680350925720390843769750790407814298541486,
  .pock 63013574079163 42777882 1473041 9494395382053 [(0, 1, 2), (2, 4, 2), (5, 2, 2), (25, 1, 2), (438, 1, 2)],
  .ecpp 22110031144578725418146543 9050889942225209235498510 8059601996171972033515157 1 1766939938599381823555329 350877274741 1038 18824230331047530250806342,
  .pock 8490251959518230560568272513 8490251959518230560568272512 1 2437228573709434551554867645 [(0, 7, 5), (2, 1, 3), (1039, 1, 2)],
  .pock 5297917222739375869794602048113 5297917222739375869794602048112 1 2493129709297693338760469208150 [(0, 4, 5), (2, 1, 11), (18, 1, 2), (1040, 1, 2)],
  .pock 5527211080139536057439312424755330641 5527211080139536057439312424755330640 1 5501146482072401021325874563987841909 [(0, 4, 13), (2, 4, 2), (21, 1, 2), (5, 1, 2), (75, 1, 2), (1041, 1, 2)],
  .ecpp 22758559870807170905473845781112091750245993301853 12183743736844220570356681739735959298668258482420 8122495824562813713571121159823972865778838988280 1 1661192897500410503213124448892184439127050141340 4117548532312 1042 22306739233181172786889076391965569288695673199685,
  .ecpp 1675188524503654164232894539540738482018438540400098264650657 628681989555656025644224320267945840612570755320434280531846 1537210457017635364069782887712906641369089670934748180222601 3 1015830447134934818912711248177746173527258062800253453215549 73606965204 1043 866867484604232862048683278172744695808484006867796324432243,
  .ecpp 75062643242502412141014926153669573203671159645205830477545287103259465611501 23957186197974588354251872690474426873107817512052908779047234284068749387678 56963796011466921852674138971855760232034143231139155197911408079844821054071 1 55751383525534373890810072797424374712034369288079590640325200836254265500533 44808475072823766 1044 63380765051732868885682973679859394516971658887195248479476314676219552844627,
  .ecpp 67666731515484920449967138291887091580366875626689194877678313503286316314670439505188965491 28884984912588109475817991937892499247978399854923039148060656205009258319184487793165250521 61068890388612452784413035347819029524093491682127117156640312774441116530469463559283322525 3 23206105323728092202854844228307855438845724713120271963924905181807653431224864797248067419 901470140038584 1045 8956547874392819175596773778026758935799667807414917980766984181248346111595628647576648355,
  .ecpp 18529329010360328616850605106631748352634056234846278419151887874601249989288736150950413542745019083 6352350616700435975714330430360581661160968872240627367551875240290696216600570546213961217343394322 2293357818813805095335572204936859430669939751372077017018537695520511625704515344635143775542852735 2 6162651326827220991032516778579163106666069888411259623835135017424245468671651399860158453288618791 273832186 1046 6436887771298668957742979024555913559613724599083003882418164261364323987524304804547342219071109766,
  .ecpp 7531436383873795315009506236096188648036856522778750817396763797198414070984881727501992372613765176393353441439 3403837414801767240832558679995898222818163588562273251184930161098982751816299381618736048435265850584362910739 6807674829603534481665117359991796445636327177124546502369860322197965503632598763237472096870531701168725821478 1 3806771434774791963261006118918392026136192392117529473079725357881618095286143331516909544422367281429172281664 406460286806 1047 5958583110752126185036855884634127844800998871837904399750872294515189973065051242179812849877211702874405076695,
  .pock 239731 1830 131 189195 [(0, 1, 2), (2, 1, 2), (21, 1, 2), (98, 1, 2)]
]

private def certC21 : List Cert := [
  .pock 281993 808 349 249949 [(0, 3, 3), (295, 1, 2)],
  .pock 23812726021170976627 4461762616278 5337067 19169553769934191943 [(0, 1, 2), (2, 1, 2), (23, 1, 2), (1049, 1, 2), (1050, 1, 2)],
  .ecpp 289293211923667369796662628159203 133419282641119013498188375388390 281808329709857588863234002365062 1 11026415734885274495097706969650 12148680989588 1051 47469665845868195772175374910565,
  .ecpp 5475183190948821307135121472706256124647991069382571 2709223033523286271776437240966765113277228132846452 5456270816314738385941039142448680825283479468152682 2 3300174549494821477142747630998206956425303741912034 18926068657267692500 1052 5319206108552886732166420520196162144934016946793087,
  .ecpp 5867095657406641972902837002090398739954573766283142844287727474979 21770299285367873739899209655251943376454819169881791630010120498 1970212085325792573460878473800300875569161134874302142515915905325 1 2746438558474250316541314763569376390967636436035664655176909926337 1071579790627956 1053 818705787019704456322750924662081111883437053029843034382936262264,
  .ecpp 9134072208893759761197799772017032142160336673077416285638377099313844642499243119199333 3074639049306432180770794592742711928614654524142969255876539918784663716555779390404239 5094450102502208040913129652500818666463215240454451599130485645627724025203600633335937 2 6572688071013396106580036276202300468306047519221513103017934560966250945996197406473478 1556830285758657304660 1054 1246563765446960111392449768084733793866605521212458519462839201752658925298667465483254,
  .ecpp 184332298829605730392054747725782338698544624148525347384884305937266325780598099514234067423698873 160532519424193831332173538415267446184733421873257036929774007351309770090204154694570350559209883 107021679616129220888115692276844964123155614582171357953182671567539846726802769796380233706139922 1 18599143040875862678626778454632277371952426557108643972226287472965560808701862832786165015925613 20180735888 1055 74218201275861428063095533247796724459649678535086594978924746497736916150243447805978268371108360,
  .ecpp 329417306220236335798360399527498721935994059551903907085509332218338985349641593278897983436414889594690174583 147084056298452138371995355773397722176223055700158035872690846234905489040906233862635750457596240504429529887 207861806272380204180783703691431388762813390317406659610297008229383321143818020334723161450535790201183078119 1 186138763426799828743803536485418292560309811278650286280056810608790969096052000974327793021000946641494203810 1787084023320 1056 161035839487291396598575187393445384856664259322714598896799908999566261440074760406977453032180028336548884703,
  .ecpp 235188474027856392652246802323856295022368766799260450175418812394385166213620045201180317158117892450309590364214619 193606427519990055063807873473283088903598346216833307568007353025866109244978652186126058984668045537048771548547015 101349587341415811650245963081806588523218617089604109973730595771564701517558172780714533874145465749191968488586274 5 156672819897526442521857135090784982973816717121164509678202391545638901087366827522740373659589264246028030133264869 713953 1057 126276183477576229283162764020450231528520905626434585711305071314472107467390102242654067413989773158128051564660996,
  .ecpp 55097633110638794208033039586294817944393349327297266664661138708711521179808025194037085378653179750008203047345128734723628426417 5232752773592937485206808728642627004233473087155716481549816472008988462585129705306258931471034497958005202906772449337450512699 35808386948856056353367042290907029328909360066284810493386434476267135268553107415699891564454508243196085025470951076032711184469 1 10817268712596272700976112459478148283089167348606454558011812958879901881723482755303174492738302471318652098600581182793747549190 234270124581500 1058 46512171508642482406867269590832522869737770551041485328515225888797532372300909361791221166382440091320110028890056246941311519856,
  .ecpp 1729234896907290714042450742102389415276715729051520356013027153889247441011594980255432061202482153865936323110570624304090502961631590341779319 403328389978950411210453627425484160619194732745441240685564805136943078629138360626367446126315352913398246308387537015400148954224608814153518 1189866183941182611767330448217676838330733378391796944590858772667843426770405818421275118158090186761536370525264488394680620321104489266958064 2 1190061052752778046962337490661794089148438449032475690585021242288194934458930065366767518348108331268696809420503837978761010991116708804703314 31384921625125 1059 931792601150824652017138854405589776805252272937263862132441502338745932244939200392929180552625938137824647154167975350856384860223960141929982,
  .ecpp 1304366079348171294029762875829840314548003032873896010513317575953738032414089822971690726352541532871640424008564707612830659953069767312469492003476413433 429473273027066532186255309740454246430893403020863972398340042434584691550791801200302639886098199001761395489217912338352587561412624063568727547976884225 858946546054133064372510619480908492861786806041727944796680084869169383101583602400605279772196398003522790978435824676705175122825248127137455095953768450 1 1239508512758414904460009743031433914627309330625299000939074312774069028220034478433681194421958057017184231624924187329572460766218793310873462162933555230 754302426860 1060 71767965285764127392649411423370109365313176441448597937913929623171605725592383995822107985011805148677089728613398219098581117268971719215549192531051087,
  .ecpp 1474776048842967801497885880999373603761983245726177947032078519018038539955325005342096807085023465625154815504777042643846028616107697435520982306785635519428734467 1153554215755626336133441715101936883871477429225663940996772659486768729674434632611898312909096270860913900953451860679549883358667565148622880594079894835783036715 1046480271393179181011960326469457977241308823725492605651670706309678792914137841701832148183787205939500262769676800024784501606187521052990180023177981274567804131 1 1462812373193831657628180526257429044590439496812454181961170349211443956349469406144720489995893941460899451591250082727044875701867778050965787398295527428884215702 1130645815 1061 880132480120376096464623928855222467101844012949711342644406221313657650282467863862803741010691503014184968715474157491372689059851820435284721670704766209163051612,
  .small 3011,
  .pock 6336127586725193 451914968 14020619 3937879070852535 [(0, 3, 3), (277, 1, 2), (299, 1, 2), (1063, 1, 2)],
  .pock 12672255173450387 12672255173450386 1 10560212644541989 [(0, 1, 2), (1064, 1, 2)],
  .pock 380167655203511611 380167655203511610 1 324047568550931190 [(0, 1, 2), (2, 1, 2), (21, 1, 2), (1065, 1, 2)],
  .pock 6037822699942171405903 6037822699942171405902 1 5258168640690178138805 [(0, 1, 3), (2, 1, 2), (369, 1, 2), (1066, 1, 2)],
  .ecpp 6757139099758254090730367731079 4983660484058303234368667725679 5238044659583404185106135436958 1 506067889863959642625697617178 1119135065 1067 5020060714347595140366879149184,
  .ecpp 1451953065683720344249332722566523917999376189 606024682348980017603208474377204873267683899 404016454899320011735472316251469915511789266 2 3859913025317749608168831640743504822411430 214876894533023 1068 983550987050909296246936596362783314584211082,
  .ecpp 42765471883331741760324859072042281056876063088461043000703 23590640313171469380562624675385924628886973813289392365153 4415808743011197000800390278729568200897884538117741729603 7 3911194772844116446263639547795830009379468401295013145104 29453756387913 1069 23824910751650854543923972027605295945963105654748620298686,
  .ecpp 166443175032679608088730214540059439065166931319796751873350805895760407 151306026519089610302900651403306727869126362789208384010793903561528709 100870684346059740201933767602204485246084241859472256007195935707685806 3 47122689548401344801554169120567088834078212545450071321144252808792525 3891999028720 1070 6121587809338566109441372622334602745665510870557418769214952287794586,
  .ecpp 2172034834449645638076901367480924124430829112701072067777963558959743063412242112428501 3583713994323773351552098882297866492313621831278405868472369829789558933474149140223 1450412365629312940952302310908814660615428489688233649097623952526355081563810841045816 3 829962541898860063982907061003833292751726651942950632495573027543105815218667476559049 13049708010095255 1071 24940793664148784387223206532092672864073545725629962539813828949543654133631866528080,
  .ecpp 6684448749558963965604250935856397722317013224840956440726307130048289769158729168690136456204069394839 3541238786737762954496628467474362487810597560478764465182974996646259219349317479794319466294444016802 5915738187400036436162522620576131743660009102321403422496228585261031634418807345754600050880381272031 1 5109751510213677588400737652164228034056711113579846717526311267158414955070345380547664119502409843087 3077505316001381 1072 4031940823755124676539320074231115505080945705048489918295594082177171753783500784764382384012727444562,
  .ecpp 448026019679732004224084585111392975244410823338631435386493245424468399711301242856549653137620621426086531381 223173192557105704162942379260919355218378275060573083774432687712508060555463541221734038752529419768053065838 148222250182896937475894977310761481876367425634553633237079168475187947503517640676795500624165685882041910657 1 3987346473044994015852737737664269408957345401206921364765702677339106440972577115871429982811850125489612234 67025126 1073 7673044700263874085057030022122566103857881037013541907602115133677425572063079876914300214102004411355911794,
  .ecpp 1324799873436507262602264058543869700218646983630239506293089867261552991517377273889095987320782100150041298979831086852758861 825850437185238566372751016204632559502789940249987252761324562099104460602512094846855274778161874433459133582135392222906667 550566958123492377581834010803088373001859960166658168507549708066069640401674729897903516518774582955639422388090261481937778 3 925919245956276345551874436514041051551302259319304828984894790068089815303635607241707007166397625906870905677211180450321173 2956970834826804 1074 406702387393627522831015997750853434431341599894647183972360634497650811118222436910465438703913481991821625035851861247021311,
  .ecpp 13721466134297097615633287420074880962433691540136789688601641603687953374045739156439894961202049435728722862454320873957790379047051721283 0 13 1 13319401026198124267528772657656414377090224014636653143981199725227415717855857815267990949757335721941167110665227414516124120886383637991 10357387866217 1075 9858645339180693128754371747068009085962257334548130327688726269346460183522215502097598180670956228790859775148760359245222112870555027864,
  .ecpp 817764658377501286745351053798883274529006743228316100703818027103397485242573421279271625709235837182256442099298479060803634111767416718702441452721 814713769169504379414221266937648107855202709513931060142118366965635589396595336168304427067007198871769283328969768619113971722764607796366649473868 270554293320502490694363826692137647060466225266515339860139568942624564516872417019112409474926186853760708186213686059141436444587266291343619165005 2 590961344515961317028054428894893569957074617151233832164214344902383324025047975213590482488604411817348935642649992358292595372216842060720416282366 59597469423 1076 709603791036587396501429663851314624837664886840922082357693061533818315027928258294047116935965431607042636483172545048043383034826092357115406159678,
  .small 211,
  .small 643,
  .small 283,
  .pock 57427 57426 1 5786 [(0, 1, 2), (2, 1, 2), (25, 1, 2), (551, 1, 2)],
  .pock 97511047 97511046 1 20768110 [(0, 1, 3), (2, 1, 2), (1080, 1, 2), (1081, 1, 2)],
  .pock 79377697677787 79377697677786 1 66253757216621 [(0, 1, 2), (2, 1, 2), (1078, 1, 2), (1079, 1, 2), (1082, 1, 2)],
  .ecpp 51857579608197111662410709 11710863135552898411910310 15614484180737197882547080 1 41022412384681825228093698 653301634153 1083 30488504576245261901764887,
  .ecpp 337317993099112109324764007624132819 336109787710518925139533542280751746 111633860773975246984767692312456891 1 210816594545754838910326088152757291 6504699904 1084 317561072540145378981300585116816024,
  .ecpp 6011160890276295826536462125880900589912242058969 3586334532514989894262649513895930888829280285172 2390889688343326596175099675930620592552853523448 1 1265608145827881070811752349127073381729916339223 17820457293276 1085 65959655889956249879239052005001013363810964648,
  .ecpp 3795581779358337067405213557747424672284541416596735862365599 0 1 1 1667936930735786928575133877448874046864486235150327782959836 631422423828 1086 2674131879889866439161943757144471758681138009997518948749347,
  .ecpp 7215609323044916715603457856562331979770836301872715242064481484100906871861994913 0 3 1 2 1901054895532972332609 1087 2363972911174204510023544259628861703039271847535335290298971333714904267431629034,
  .ecpp 51997582661134371376850738415652309883008068790954226339474216509853403448189812876565176918937 26545179202739174232700611147541144550028476997280318040777970089154099144411089307451999214972 1821292907239961814250806465716632028414808672677349570136206114091324734387276230564702518345 1 1902866477689028017630464487846736417326452744278674681670979861373425341550168038667465018367 7206263578471 1088 804866837340226229077705718339973877539671256519098527934203631128976689519067317428360641909,
  .ecpp 30158633718559729594158052685849633947380459794611620635221496465300363544194590412093630600191587689984864585237 20898587692654179920305133365305535171385460631245093723848109303671571360319025402256868838885126971032163110954 27864783590205573227073511153740713561847280841660124965130812404895428480425367203009158451846835961376217481272 5 26100304981583181708140289122719947463758345027824701798741368836033303002635663066364296163641845428711919878753 580000688014710748 1089 3009692048208177342695708867511188738555823779145251657106902890569070056458061376330104991863001232402000046457,
  .ecpp 1493243337022328395802073027612324370713696399932692184565040225094268827308742697735457580455059043024661416561534538170144241039581 1479391358014700117547879400268981844083699216259847173576496252690796945793819296086705654847869255983616319932948874550755147894490 479278473663938427595099506079651421397902555080437380203621445160127100416349697046816626008766631620160343349063961230862622819739 1 303719362087357488634132065331571693315671448005893310848558019831951449272872938618652251137696521935706634715345757428553742564899 49512963715706430621 1090 116545001285725873286676651424510413273920566558339836704822405614136187868067962656957473180022623876829239040203295403437721909698,
  .ecpp 13519771416640028491769720317372990808764461511920197462133229856555400816116989243255946991776786425377139991077915766409903101720322398543 6834763560900089790948347069848165339855548547119292271714475750560206324367035787292051681550092537402721918417646243146328670622938775218 9262773786360270811391436582120893657420700311810776776915022645311953598439796714384225280056855365965266403647571710744525800356140185517 2 11153959962188700309794687653356470904180655289905777608175546580974154589145541873937717324682646883697620698001798459828662302878695683509 9053964 1091 2910809278315307200574206187477904830823618940078257096140862424580815349818014370490938493854641970621263586419947500270957604872441691179,
  .ecpp 32478546793075711945938228167806813915656921037499121291761473311603660241135728347001534043168644312962612922515188721375749195535025825851498359687 4036112416019328629581792318378672578676174029959655834815248228274244533037441328525670973334728234503725273959910912789861523931163041671396711251 8072224832038657259163584636757345157352348059919311669630496456548489066074882657051341946669456469007450547919821825579723047862326083342793422502 1 6544290881000047047775392616910100249286428755018092663429672718068027833339211325857244838690552337708164352791119549097367438370792823250937833201 2402299994 1092 30933377618924267530814532587418518270461277632940034615158355288624371058032865827105674579193713336957896131972407214054117690154099025339488860403,
  .ecpp 2461757021582324272166248155313036893697139996697461509576233211000055607912198979704988704446425834042795269603567195145315807867146285988353834578953870891 751115107451303066726289735894640153963908963251326147018176737923320344916938918325291731860087308118319824223336435713176027546359007079287298293512485788 500743404967535377817526490596426769309272642167550764678784491948880229944625945550194487906724872078879882815557623808784018364239338052858198862341657192 1 1392013225708230418909059335767049971603108192019929967483476549062727020377307715524337484144099674761442117416044121117300057261212468753238437013368066628 75796403 1093 698597588520321643507157245562603498758940116451869048279451042157449455840654322986399190463524113960598887147217096418952939282078856258658205493714374482,
  .pock 184117 804 229 68558 [(0, 2, 2), (2, 1, 2), (143, 1, 2)],
  .pock 219452744449884483071 21565624210 10176044167 144929848962469123579 [(0, 1, 7), (21, 1, 5), (18, 1, 2), (25, 1, 2), (309, 1, 2), (1095, 1, 2)],
  .ecpp 231268985908224701601325506704676587 89593699101853813237141321379470062 119458265469138417649521761839293416 1 159495882965981879034372770285324483 1053844127071460 1096 126613172472682040291985453439423293,
  .ecpp 3726965840665175438608190374733277795549412397 1493034147901928756655628719420748073299051878 995356098601285837770419146280498715532701252 2 3361601919562796776582586970809131674730913387 16115285956 1097 45202746568674691881036492029544740050936391,
  .pock 335426925659865789474737133725995001599447115731 335426925659865789474737133725995001599447115730 1 200350180640821436692878287280635035481181110702 [(0, 1, 2), (2, 2, 2), (21, 1, 2), (1098, 1, 2)]
]

private def certC22 : List Cert := [
  .ecpp 5658536070829041343718604554846448818441042847384455153429 2996229253785853675896097033360080447364960688078513699845 111307478914222002691196503957904025429626176257524082087 1 4284890368102868092123757811257350723560742583879169675158 16869653680 1099 5330218114316271267580573104788710937339781677649261551209,
  .ecpp 8974406178474357446890632772011315475677422731923897193369218181484671 4796302651775449182444463104764999924085087754217864380779287723381399 618199125076540917998293437518684372492752776511831568189357265278127 1 4841169428324144130797194369878182940750596374418588848283751169697775 1585994339550 1100 7028659711517074694131918013233282397377498992758434285942524924840866,
  .ecpp 28641194710197873954729219007334922283611565611436895587075748930276748168344633 11373731276622660269973359750088165597247423604636606515144571173252354767443970 22747462553245320539946719500176331194494847209273213030289142346504709534887940 4 25112533585307271561101800188876626025308982507663645846419259905888158560392687 3191430624 1101 2643897458472050972369083706679513319293295501265503214283239229058335110918417,
  .ecpp 267425578823829328300185962502925828715579006710775292672837813047320114361295093825073748674361 111938929119016316171453637566787269608288034398493990747773956753326585973405081601697589026109 74625952746010877447635758377858179738858689598995993831849304502217723982270054401131726017406 2 138482419560805248302375139711096603440346032504264156213136349832466064241606596667001388986586 9337095799590050 1102 123677369511011906088441177040633420097160988747017787140274296863755862575272007841400459933382,
  .ecpp 35314107672848719900653016937916836808577538258597918112125694952755370684498783752872763551170365713291 17317367575628638182452862551748754083973872078416731150912811861528677979955411622720261887010710223180 35087650165651572055403919659777060595034273558009766175359004542856032442969463583728683625454050624314 1 9559328710603506450337120472290143269658169432322279727460138715633525675183347813873211062687186517794 132052094 1103 17364073583156190221905487610956126368420510007500078402317593717209088723411996359969078102012177393897,
  .ecpp 22069189590267564070124438150539967075677568331703497463036650380962161156909290452071320209928443477848661671298177259 8251250610656603318322373761989772579371184624595218414442447104308019303300081161734600636383640567397245822303180410 5500833740437735545548249174659848386247456416396812276294964736205346202200054107823067090922427044931497214868786940 1 12934189683469241253679859684484467642362900681409722125733081733027473196465671101870656366371960680466824196814425318 624939749142677 1104 21215586371581616982864452497015282004343636903466909884392289066288506086236538095287251980981113376868439317167724283,
  .ecpp 537902590501030038524405709274099314272539456258213748925637684355834485741204839097920706965893221155253262262501203979939178887251 176420693248122037140957710932245504526275584512024181882792500070873354286554488279621456529412330589669018768607362105778969984186 296914658999091370935440377046196774441696875094087370897074228165860398104771271885721206674905960778197099933238642730499039618541 3 309621094802202559807383628325771667953571197845663994832463277098310972667647959337966965544494767960640930957526913284010128864463 24373463660770 1105 293527062975695481559438147239882871759393095952946231575086440347681062557589683131272478960404565390221693027748639843114621036038,
  .small 857,
  .pock 15427 15426 1 7430 [(0, 1, 2), (2, 2, 2), (1107, 1, 2)],
  .pock 277687 277686 1 58660 [(0, 1, 3), (2, 2, 2), (1108, 1, 2)],
  .pock 41097677 41097676 1 30731904 [(0, 2, 2), (46, 1, 2), (1109, 1, 2)],
  .small 673,
  .pock 79221257 11384 6959 23110912 [(0, 3, 3), (552, 1, 2)],
  .pock 1065842791679 1065842791678 1 153595442847 [(0, 1, 7), (5, 1, 2), (61, 2, 2), (1112, 1, 2)],
  .pock 12911619578399407 12911619578399406 1 5259695327346372 [(0, 1, 3), (2, 2, 3), (1111, 1, 2), (1113, 1, 2)],
  .pock 64737783659552070717059759 64737783659552070717059758 1 38198784470572141741354601 [(0, 1, 13), (98, 1, 2), (1110, 1, 2), (1114, 1, 2)],
  .pock 776853403914624848604717109 776853403914624848604717108 1 280375929375760726523409322 [(0, 2, 2), (2, 1, 3), (1115, 1, 2)],
  .ecpp 76753435263236272985385079976945025267529 0 7 1 955066768520283531623809844030199491731 98800410574852 1116 76194782319803077780591084223617870501047,
  .pock 667294366178576157334937885319560049675897127 667294366178576157334937885319560049675897126 1 74062226577354681509396227120375366018064593 [(0, 1, 3), (2, 3, 2), (5, 1, 2), (75, 1, 2), (1117, 1, 2)],
  .ecpp 544729005603060873496481476856825810273479999566785819435083 0 4 3 335693916907701927401180950841695508345124052246998464885307 816324898294263 1118 472177592079051790750760683974808913995874688637104875621596,
  .ecpp 1879982457145270738065486273352975716315143884815492847723303227980267 1177492796676165108322307351733357695485474193068321065489894284565085 316668757471372985719418953409159783103869667547432855504323560766602 2 1445913106023192639196005231560575978127439984489455838109350695103190 3451225174 1119 596530975150989895725253752537983645019135495727968212745504142703427,
  .ecpp 6411586947661400986261154573117458545935325364446809950032456719654255113268793013 5617672626732756942575444498240576808650890092164380237800841184079170305723195404 3745115084488504628383629665493717872433926728109586825200560789386113537148796936 1 2332621167932179687511422832508364700236899861480293784123032673134772767785863762 3410450413137 1120 1019936526555504812053642201681172294501875512907635040953273692811032976261478663,
  .ecpp 9952622005542406099569123781971976807114259166590380706290683974461079367826766125026649586153 7903009681580982951049322780489807186354179820594959076609300076195439646437580522284612287332 8586213789568124000555923114317197059940872935926766286503094708950652886900642389865291386939 1 1643121517564189104311049483638269514893370135398880912857465842219104851045143131837152500870 1552286834256 1121 5736205682544813550243065554219720068485366067793614776708172485497066738606875679841931116935,
  .ecpp 1746474493936519490990975804987354147268691481307378961152338979047200596267049530004425774375657903770228869 725144380523350198013796971661416049450743246624701206092491622879247031198599512457977953103343340161907881 966859174031133597351729295548554732600990995499601608123322163838996041598132683277303937471124453549210508 1 1555991961005532155547903732672879415290178321098093693120155948488218249032285911033643434024223056464684847 175478832910960 1122 967576696502130893288983936506812800681471907318847404304851067575310983817762830862840666085193031946251168,
  .ecpp 6400607943089950797167748429128898657532948351832448000991929981485834565974881562902768943614532138867993744370495609001 6117102764614930207006696785518120057515946028708760808195485720141302949972084725205833667455693909321851224093885729755 4078068509743286804671131190345413371677297352472507205463657146760868633314723150137222444970462606214567482729257153170 1 2692213371806796614517760816984857439490622845124925120670370566357157583578377864049808930170719153713859846280755721923 3664873415164 1123 3957467969333165884951530639438531378895791637158623154040579229445573321171906605630662036016445586815313588293155397500,
  .ecpp 44008303543144296028977026691071080077557769095769851929910474953735534413707715688630462211951449974990714593374894314758070459026190379370010015079 32309649417636950728480745954665306419528628043010003492823140763430696759559761683670926053794632384956416298834843301637515175910543303625405193403 20610995292129605427984465218259532761499486990250155055735806573125859105411807678711389895637814794922118004294792288516959892794896227880800371727 3 6137261809849636260944529475494619001762515956775532818919929678986045086326464021057617121116728122149515817341111574554219833088985065235039569118 6875644303547030476637816284 1124 12941877156936179247873735966828823589928338824566928305943718876000948004392640131288026589883783153099719407493694456712948751355247573620142523838,
  .ecpp 132980473367242282497284673037549604307310746277363901731233717012104672704818538889393037469151708867132489255106855362695273114210033923284519392552708292841535253 32179972460164175006659834453708294039469334285337470387261691306313357804545494682905537632267006095903722433335681990550830079283337088151191446339859637673165598 110106963884937638335963004994171932231186720375134248078996938878945353672909355714865716734279143308690807792295024902164068795662247340957140559261711953676467234 2 107047238642853161389771331495081042157808006821658690629631075961965374358996679257502321190658893846657571954432459526439035423711061273886138947143794869157853184 3021713237295607 1125 68875045166133993149323089825731096196789975620665303486206622215742662629104606790681027592777317921446049473981200779383830172596658833815759352464916200643485235,
  .small 1021,
  .pock 10211 10210 1 1306 [(0, 1, 2), (21, 1, 3), (1127, 1, 2)],
  .pock 81689 81688 1 23866 [(0, 3, 3), (1128, 1, 2)],
  .pock 1169157172967954749 554244507468 2109461 714905946356238970 [(0, 2, 2), (2, 2, 7), (751, 1, 2), (48, 1, 2), (1129, 1, 2)],
  .ecpp 6415080309273744664994829436787171 4440346846600757718965846339235934 821871127975923590978954413894899 1 3727446142709634958366436290372284 5486927213548879 1130 1029708265952097041893553156843896,
  .ecpp 626012152044935747332402108071198454888971970933 273768323468423829060987526629176135011079363652 182512215645615886040658351086117423340719575768 3 143781157890758422963647982237870397170961239876 97584460655927 1131 211327023775195888181041611345682624175281463257,
  .ecpp 181290970540655345296341165620857428376615838253332058255311 17548638298122348317456788227335272938113145466148707889522 68259690672678772562569391793506192087291120667313171771391 1 171736312727780457056968678662338434172048083805578575379574 289596567652 1132 155837172792451227248252802102630940085211107297929125266196,
  .ecpp 386801010824164125807885586949309233355959949517120582553768073156467062193 125310281493954867616570013657477112911449874748944882169194161354844206241 341407528212079328949637067071190897511606549510710309815308156340874178956 1 377778572303748962211336426207693753411482261842925850118347870958683298076 2133592255977372 1133 174215524439649275258040261862794830040124139129978009626069422755143742436,
  .ecpp 194019554795829548248293368816373367801344685636304188895256840399172745971199174283617 181991261823433340028806526514707915634174085745003359297789912177667680392173427602762 121327507882288893352537684343138610422782723830002239531859941451778453594782285068508 3 164334639617800421907331542061580716284996970932658440078322042032314191886174987378802 501600433728 1134 168247611950869402211131166669580686404355164723941335420248018183724325698381266534081,
  .ecpp 15285875876744950233361578662059810709922973165311044977507804827577977965264148989233516903468041437 11074977694849636396068322566521123077809371349568383019301632949981420562661922256790749211855188495 14766636926466181861424430088694830770412495132757844025735510599975227416882563009054332282473584660 1 1768594642458618381185352683171720044764916684822454782831971265778603064502726696971840792670680171 78785233235024 1135 2531949537452867304198709134727721752873016794574480197145536739132886149420589384481797463586588149,
  .ecpp 10950916244456164948266587032232243137647628077311357783636121371869495128406914506761481930726790919949139383 9800174219816760264710771836948489744814822981977166683087894619391752626035912166352926382823763649252803478 7115109495658149336413869714619731828204944426197387448475365530277020120503573372066296771050033350961353033 2 9759911418434560582546071196973797965182094817285765422734915785724676464339939036146479590922446420580655262 716407508 1136 1573302298401245937495398807455496855483458959666716236521567862086649553496183741636756013080101292560916394,
  .ecpp 1068404739616498534958571042738319150192965681458500583642756012803318509933878291124320756053566009113543683502200877521 59936194071932588143757567968595244475957931939154046503664367962246850805469016301517541507696271205733990221012008332 991972065413351101309916012345657241016447470021719272778937725692697643714774270156629031071626605035787743366189957230 3 440906002606102653849019981357468937807078367822793983189751330297276709183096927707686709156431386399511809949952073303 97563045481 1137 788839708733609808290314637858740986105782114122773853804936038142863529437516831985948083988424882943316997308740913247,
  .ecpp 289262763236417327771770518055317619847518496501001614373624577218850763187590730535603299142558233398558977950229487451351493308151815811327 48338650685499351519052773790821310901906023101329915340540351343270016870732682779124592544771168926321416997007272202129569677814233670910 225067609281277786193882194564092620499616346401554353142776619041413853372215608876485261124886268216586929964824506435654041990644032988158 1 54696096191195573846795245381587026221635233217459347930292242931885425048535612001764534636658857897413221742982320828168622426892172037006 270742680662618122094 1138 288039123483541231346936166979056914534093708609704592028888153803705825204742084523541638540442606247143340283737453511333372824485749559531,
  .ecpp 1294226406835104505497676663072192000114807432609289335101267710338421808077571397396121790922183142574655617270786344518902033239896957693039366519507 896296598292859918362410427734071348368922436885684354610862232226217341537856817967450677873304695718855493805823828177323378644681884616516609276734 1195062131057146557816547236978761797825229915847579139481149642968289788717142423956600903831072927625140658407765104236431171526242512822022145702312 3 962449921812129877419616355944227518250039160584877246106236149459104005404560568512168974852002794301419899847015043761084847942943471286995197849385 4474224032 1139 896842977366995489806087926032778694219520197972737366708435031955970535392192819250525039883340137413749873400519322736203688770095916334495397081462,
  .ecpp 9043148230770883075117023075499684067173721659041814135875479525408752373222932854933881907466688402392976845222437986798827170862557684913368233160442905229833497 8002799166893313304706557485643050523483586626016839063311795703505172272605947337346480859267836050983596171879770295758481699592957757716165169302973465026204339 6962450103015743534296091895786416979793451592991863990748111881601592171988961819759079811068983699574215498537102604718136228323357830518962105445504024822575181 1 5936638470858141103146914149042740656134092428606630693238963494463511843991984735571116758674886040951136869476604050890804411941558561852803094870664756014967447 6987300045040 1140 5803977365544575695440813893782205118652919835019480412069838725278683870896841121781047705621013589096256601973916275003380635418843781688268177964226111481432832,
  .ecpp 94636769428958775037264823448350720170675459076496851742951580776112760199195315842088461546336582947985709349797668167355892959378466964419758119289583144252183687072470897 75981383834679756442235080589882789851279222100802112434304696193957971727047552473373982717665957869272616105482859248274185681337049049201843800647253493574847284501729445 19108666080133579282401779243804953177294328375035791041885937203934394418299929701553167962998444263519840953722683443064159467765210377994643160668307947632503627310329331 1 42241140978984754659590731005059194531880958656263124226591450875235614213389128246525641776275296426952097550742461156525638358482155006605237873552514557324461445948025681 10465024681 1141 50482558695309558152569453925542113049840441421034950414314082545494746453588769411623636643566196469091089199266548051975267710785173842716694313697671517065379833430130095,
  .ecpp 41267215040422334483974661648064366686904570009438140674179723361650954099700910230785252690069259338258659954665319231524029098634861526197543518798525402524967838614637489874223 13500850345182488617447939127518169442073748705467803182611512900993914563953289941387891194908879901424283353957659954700942951984962195793263991118008754575141339951400877367421 17491357790326739068843355993017653682309449011933916825918560762212412480043692984102802189650093445908504543415320361320457107526632968512517624527678913567159240761577931308588 3 11222227759194524068003587244248933243461988367876834221922330391926315751930117188144663818476865112907067959011236369645299031390856453043369400751479145662023319188297096002649 436059 1142 22873258195561460433606214646350669728137941801734168633648142182714185893835635704446101901737449870978420169229781419561799877688619060230262480885006240714975349404454539552944,
  .ecpp 232463163452691875116448707769659008534278699381855126493428004605356531720604355018499811475366509176270564632976499787005616569401260901865779965512259892996699977299751557986873680916903 171288646754615065875277995198696111551573778491893251100420634972367970741497945803105124245006901498304626571666894579898875366927244875058995764061665184313357878010343253253485870149270 110114130056538256634107282627733214568868857601931375707413265339379409762391536587710437014647293820338688510357289372792134164453228848252211562611070475630015778720934948520098059381637 1 108279104601731592915165916772604277460011745347941083599222245302040251768720544262042890285726280073706881009588720275531079964535103473575257987790415629864934439237696339531444259733132 5633119735 1143 86397472571651498036170227366975632260080173092457148612516398152318269278957454741993358422115859965422139528384651843899516768802263165681821005116480942180099795888288280205098620797261,
  .small 601,
  .pock 117797 117796 1 75505 [(0, 2, 2), (5, 2, 2), (1145, 1, 2)],
  .small 8243,
  .pock 461609 461608 1 278341 [(0, 3, 3), (5, 1, 2), (1147, 1, 2)],
  .pock 3692873 3692872 1 2295374 [(0, 3, 3), (1148, 1, 2)]
]

private def certC23 : List Cert := [
  .pock 686874379 686874378 1 42320195 [(0, 1, 2), (2, 1, 2), (61, 1, 2), (1149, 1, 2)],
  .pock 161823482446127 161823482446126 1 98230193488275 [(0, 1, 5), (1146, 1, 2), (1150, 1, 2)],
  .pock 16444127826637045402123 16444127826637045402122 1 10809165823623934966298 [(0, 1, 2), (2, 3, 2), (3, 1, 2), (297, 1, 2), (855, 1, 2), (1151, 1, 2)],
  .pock 19756304053478279087018614661 19756304053478279087018614660 1 8321353750405674726594316086 [(0, 2, 2), (21, 1, 2), (23, 1, 2), (3, 1, 2), (604, 1, 2), (1152, 1, 2)],
  .pock 39512608106956558174037229323 39512608106956558174037229322 1 32927173422463798478364357769 [(0, 1, 2), (1153, 1, 2)],
  .ecpp 21358459551447355118191232080365853686989 4996756591608036497174217473111029707344 10450657578221142704179889008862637700559 2 13270503635315594221114656717572352245950 540547956076 1154 14864945827136627455831600543501294653408,
  .ecpp 44581867172164618364295529999089047302905271977359 9014651490363134161923431856206555326378353879400 36386199481219904944574813612788707524837747130694 3 38302082499466468228599263748606630297802756597960 2087316600 1155 22706360973917029695530095422542146995582594911335,
  .ecpp 2827085627393000054096499436645244762581722760206404256900290061469741 2742037009600124273390816842668987920506066653993715513327570707382616 1771325594538165661790089499128487385620273698520684513169900902196994 1 1769458683800009545815981368059281349392771342813501686394353770538279 63413351811297282375 1156 750350150243219018937304800686971109824160705329365715327708837623364,
  .ecpp 4029288315961801861778896716720397205188912859686584267856314609353477748023118053 2404829890296502812573213490894294106431429388563171249950533607882669300069207573 1603219926864335208382142327262862737620952925708780833300355738588446200046138382 1 3367114062073539884296582214832447435255333491450974308574380633944524090785810537 1425244526349 1157 2616430984024698954005041148466751515773665390523915583334415706220800749792171875,
  .ecpp 11480246980466104756803836756032806366497144853746850487383601387045518109095316283466709529 842169808546858227819166230939519604438336103948439149041402087770941991239044705192007468 1684339617093716455638332461879039208876672207896878298082804175541883982478089410384014936 1 8888056857327860641774869802886970308136919785438133874838038151060828555459419378871429443 2849199680 1158 1934853583051541905775572747315515302970659742874644205838366518746484698324966485049558889,
  .ecpp 40722157950477626702969577224319564786559477336499772721936516634635433309067350097494816370140890703 36699531357750887375775470869240486495826063069422762046551866285694786121668436293457502075915147333 24466354238500591583850313912826990997217375379615174697701244190463190747778957528971668050610098222 3 20918272384251081829903651670396588139161053536310972365453314854952412880005740556796514425606263265 3547149989 1159 17122708270829607688855277005954019413797765923672601267050941602188657277086115559621381683159560988,
  .ecpp 2721850172451324280762324450100923879995556652597695826841974690036689678968920134571874084118940029591096628195125151 2237006964139922563052193202659706007372732147943247093914790738383591065961971271090859641787828177786912485715504344 1491337976093281708701462135106470671581821431962164729276527158922394043974647514060573094525218785191274990477002896 1 135617680312059132089074538703010220780521450162997486423875948129788005488081004260312153342861746667945629615561739 66839536739712487 1160 740596064212872610219854028079355132721130729691659995305733101079260977481902148613252538107995800249749175790694765,
  .ecpp 467801993911057346969253632393329698441821925792111695787002567703451068793258021745557947676079828499403918483241861298449377 243625964125656670516700837841877768134412800016002673811278145921123662156368078310786727127963501187848120185527659902143166 6483311446751998021382681096808612609001224746631217278517908046265418506492711625338502193282391292097440629271152835278985 2 217471558581967287296305770456472906750309339876745832269211556252104894095416182605335271600760356469800753973529383743246950 171869120 1161 249641031157243773863832213299532424207316709313488791280325722397968809124254494721568289239373878798372532451898673983040099,
  .small 757,
  .small 331,
  .pock 25819 25818 1 23455 [(0, 1, 2), (2, 1, 2), (18, 1, 3), (1164, 1, 2)],
  .pock 41281 960 43 40243 [(0, 6, 13), (2, 1, 2), (21, 1, 2)],
  .small 599,
  .small 5101,
  .small 1229,
  .pock 6999636769 4837344 1447 1813449707 [(0, 5, 7), (2, 1, 3), (97, 1, 2), (1169, 1, 2)],
  .pock 42774766296085463 42774766296085462 1 29868270778497186 [(0, 1, 5), (1167, 1, 2), (1168, 1, 2), (1170, 1, 2)],
  .pock 10594710764812223988619 10594710764812223988618 1 8290243430502063372808 [(0, 1, 2), (2, 1, 3), (1166, 1, 2), (1171, 1, 2)],
  .ecpp 11517317915525850205843834181693951849 7168942784153845536290549847789092443 2820567652781840866737265513884233037 4 6082503821862355364964276605847989330 1087081862940312 1172 7038220729706289217467548813042385199,
  .pock 4502115657290963566675284794720544001830471341 4502115657290963566675284794720544001830471340 1 1513258441673889216610057902369302675342085418 [(0, 2, 2), (21, 1, 2), (1163, 1, 2), (1165, 1, 2), (1173, 1, 2)],
  .ecpp 124523357625670635371766398954192524108861429819504154957 122547018650260596774195643207139317929201485255903883041 123205798308730609640052561789490386655754800110437307013 1 30076720777156209520642578935083842008880608149398165446 27658853549 1174 36783197773531179078814946762610532616888152081904004795,
  .ecpp 33296915864602796947712990692064962909843916320780050365648231606074031 1287759486272676196146171756881745845520754238960492589245453316571973 11957478279049383113335111401942818200295141599567011848046379413072659 4 10831415295915933182490016800985520094286425355851250831122162951136674 267394940993292 1175 18732675032984475103397344318019657089129124770534243401750143324186555,
  .ecpp 1324542551043786408218608776004556598350617649765218896628514203807250778295302931 199789061181038972989780568606732473964687177871623445938252307746798452802079431 707899598589314100059243683477162164736455453750570893460507811598148196501206885 2 1186048007897231856239437470262677398906709286219048521835202112284805642707445444 39779736851 1176 1312211128798285063325237126786466741567818671854002411807974854635789478191812183,
  .ecpp 693608169005567358644714121866555492525590267839800032303506948217969420562512501367299254151 486854903835078687038619555435882285792312851631082162741299331379344700188741852753231326690 324569935890052458025746370290588190528208567754054775160866220919563133459161235168820884460 1 550183186300369252388773424051299072962984162096585086228799469835207504934950198303632976459 523658653668 1177 650167242319819613850377068740349311729373770080386005847364458732966496290758340625072066022,
  .ecpp 3687975481230436915719914800436428158058697376920350967161755793207786941635912856129223933051776740483917861 3432914421323943488630008721790458084164225136101684190032604644497688246205751738143953317069878014127440359 2288609614215962325753339147860305389442816757401122793355069762998458830803834492095968878046585342751626906 4 955098150270146230917921813911503476063977090481778071658238058362573518938277355035983696762061711641002453 5317087724785483 1178 1948065262309759124222028408175970990218329150417165198217389190681646715257956119771208254317825548042630476,
  .ecpp 59356726302841575762469269714649234575004330510681838001552021920611246317114918006288254066305713816409502405227008527 33031389855831980256451007358337261579690841643554868325724686778311862444752774272591187525026220486164155474878576317 22020926570554653504300671572224841053127227762369912217149791185541241629835182848394125016684146990776103649919050878 4 24184414694225273901812860545393963370617498751628986945325698383143877114406912846281835165294428967824257470719946810 16094664025 1179 4278758386552776011831676094633399717438418966684121490022721299295000636478705610603175384440537147414074247314673491,
  .small 167,
  .small 367,
  .pock 7465532896097 24157408 309037 1920639861291 [(0, 5, 3), (23, 2, 2), (25, 1, 2), (1182, 1, 2)],
  .pock 104606808043058488897 104606808043058488896 1 99896977021923378096 [(0, 6, 5), (2, 1, 2), (6, 1, 3), (75, 1, 2), (1181, 1, 2), (1183, 1, 2)],
  .ecpp 28433752145239174555223218138013 13105039851175302536036569199963 18214610615863259875765452179313 1 15338678933688233503939279985062 271815502998 1184 19159181429184277218559837174229,
  .ecpp 487538854836127569464187088433024661888559 343230073686000074242343769563348131318260 198921292535872579020500450693671600747961 1 308282938369124166107931079096229740289062 17146483248 1185 50749546052843714854007948448165590713445,
  .ecpp 10751214704264100075320830209987322827596107015737980779603 6996822267854414334732603787452067237006990280083447808946 4664548178569609556488402524968044824671326853388965205964 1 8253841422785850698397459761759103454845545709304723373087 22052016157517984 1186 6684475262594171572091934986455068760816865212356336842295,
  .ecpp 57952274994873858605796749613913630865183354103414136492707698368634121487 5147514565066968851159382041335856797572063821296911322758626675737665831 10295029130133937702318764082671713595144127642593822645517253351475331662 1 56387643875910312113668064786335368867647439015002840020558119808574394188 5390300220856819 1187 49474950565686575098914939312087846704756172919052602144425771221223331257,
  .ecpp 125328456951391127788766791130645881139878330174532906594162796358936386035844911163921011 19767302678823887958364548805108306107444725340307518779400086192447712209724413899051039 96730506420143343831420893290502791498215370343226950249041921700922732163712883375314700 3 9519900703247052815449460516364654482197383888023102067097285781400647372316365218931953 2162614961405346 1188 90856042002722304200075472380188755195714297082502151016208052777517835618816214528502754,
  .ecpp 193168016274421410108817412996268471016030990610999391937527799829722214970755968217106608229005777 131820837863247493864997996938623127433127780823439123374514772451334120918792379714634770023561696 70473659452073577621178580880977783850224571035878854811501745072946026866828791212162931818117615 3 176569923485315158769914163475323634323577644951270800838732705544862790319736223555991641104875009 1541294140 1189 173178711349945902323028248571372291996068376639360567233734248846671501803689348508755909680577562,
  .ecpp 61464134402480068071070683468514938161419426006274580195037207925473468083070034499180333684588022108923416777011 41124400029754351169110983559439889752288180162513536960818943800203630777477463171986951363465334646344430288965 27416266686502900779407322372959926501525453441675691307212629200135753851651642114657967575643556430896286859310 1 35155478247739048835479980360162247721598196490473489729400149799783604603375823500415627459735443013379044553244 318190017104912 1190 52535250405712467913584354610903449054432345756062000831227199734238938744749369200890629844848807919587775698578,
  .ecpp 10960077851988017031171482227689683680758320304751544052115767898674134233712141090961184794163087294633313361929055194809297 2021834173594595704042685773993373658868942661067440388717647349988557360383205700244375507525161329531772151272759415889908 8654608017055075156809445334455371559751508643879322960555610165775127729396897860803706867792165749443390342134543073799470 1 884923223366913159951377790127970578964292003835665461438443526450085679594991125735021082653198533439880597450801794027205 178316638777 1191 9205133916933771421798551691463966193921843951572541758158282641730953107860317054373984127865700398871975804772950624563763,
  .ecpp 1566475048539129439821989749814480462937751020704183645727121236181358324873806223766049644895532297014666857348455613282230877878088661 201416095637066162279462065970974690814865592276040382075916741530111872631322374300308219285745263241434974507811588908780951681221660 134277397091377441519641377313983127209910394850693588050611161020074581754214916200205479523830175494289983005207725939187301120814440 1 1311367473347990620580888041087003974776732077004714423443641134086152817443397989266482638366262153259273689244148365711593681588762326 142925540283 1192 1565602953145883409630762626758068472183149862814451274297587871202265516759068579363360633948585390843332855751046436492999118984558347,
  .ecpp 551944064755940078752145092827801683484678279944179073796771914985471825335774654212682956258076949768141939860594670748560191591025208907204715251 267241647297248174877209487703534784602669041053895405012434380265496293756103973727065968225923256231329474205876583520520607222072987831881486097 546123808035458835752903053687557645391564880665382985872804196833978746061252418626499282989333470666314276044314169512720532542065464492724134232 1 349567845996135170757651269213496939780510675940185947494936523459593476342239928375781631071137706534759440653132690154721755359812857985777880418 352347817650 1193 546405160458190338875266860582779221466602141744620795571879442732605781274822471261279007080095239783903753416802921991437907530841746314344599414,
  .ecpp 119532471477767605054174793843999541207417113503031316325525837600826553801874394390082671881213397846820654385486547355868154292770420323677334687008879515740621 9566316950849648395294630298770552098501314699358474907284612745602737658570056699201017625873612132431167179573083230613927661619492257853640599882360879945366 12755089267799531193726173731694069464668419599144633209712816994136983544760075598934690167831482843241556239430777640818570215492656343804854133176481173260488 1 21966148436008254915604886818033033654840875764301477760744431499944522933170700638496141865594210507489623700283194147949449116142053429529561762188794768194222 216566277473466 1194 27325946099612617239078790311164155601074206331341161888947750233847956103293780669260628022005294977249888451180918287292386944411383250624164527176161081131519,
  .ecpp 6885573708356806930505351255471250655615250171239565085223335035109746579606024809940201890395859576745771099694353607200525832844637149558524845982458805958964642307407 5356468710952467353629196674848960289423839533443461998990868881348479704617510791045048843153461393835315172892456614082527888360553656370075077896693102041844838177551 1275787904516042592251014031408889974410809631882452970919467575862404276542998924049965265303687736974953082030186540321509981292156721060541769936975799374908344682565 1 776905883460119200710422948280555899580934919271726603245035032549255563876626689644623846766934570827214969822390951384064404252252409680470963761580580651198514401881 57604211 1195 1372330521903932447223588926630026498906096595852983950024582663951102975786624951972358805330039350686615680880481590757515144803032362693486706763552231077761759257794,
  .ecpp 53193645363047428491370308446469609309956480560844941363428847958576455066558240319701707035338994711852685519455642623380265708086749292240717613046202627695436249634377079743914947414693110876349 27305387558083293126370323781555660308390341111299250463250779189520288507256529501897409546457869889127171420217763529607153602009374567511292309698189111465117188825975015812072585089010991693811 36407183410777724168493765042074213744520454815065667284334372252693718009675372669196546061943826518836228560290351372809538136012499423348389746264252148620156251767966687749430113452014655591748 1 40453819379107934943955455243875535757235890098688927305967167383101812467344089402669555769652583358426101925583467565039309467901237400267555402595930729643628530491426976322551439455446840692271 7725375925972290938145919798 1196 12734397070651452821295282434388083821568769677297354573987709642484690740381110034531630819429619309399814518229836084514742035130732627462743881427433628520259298508256923279741430298787740804775,
  .pock 72817 1776 41 14434 [(0, 4, 5), (2, 1, 5), (46, 1, 2)],
  .small 1249
]

private def certC24 : List Cert := [
  .pock 27479 27478 1 3002 [(0, 1, 7), (23, 1, 2), (1199, 1, 2)],
  .pock 22388313398279113 6819848136 3282817 4622669181383610 [(0, 3, 5), (2, 4, 2), (764, 1, 2), (1200, 1, 2)],
  .pock 675813628240453305019 675813628240453305018 1 407297986247803177970 [(0, 1, 2), (2, 3, 3), (18, 1, 2), (3, 1, 2), (1201, 1, 2)],
  .pock 14074266196729335257108597579 14074266196729335257108597578 1 11221845915683517300483969282 [(0, 1, 2), (23, 1, 2), (18, 1, 2), (1198, 1, 2), (1202, 1, 2)],
  .ecpp 5021990743793690979540777414459200802354657589600763 3850812079116598953301158800587220837513814688212978 112425361695107624860767652990426980997095328016541 2 996502268167432261375230460885851330682646601604442 356820787215232020253844 1203 4565394468672960170799342926712627467474416264771466,
  .ecpp 10059895567737806812072203323051124473622366681940013796970340477153 8517467815179191358477582392999955522161576948797488776396061068278 6975040062620575904882961462948786570700787215654963755821781659403 2 4490607386880055364306245102549825200350992698136712794928134041947 2003168878829594 1204 3629148094602439523767713702475191339504378182067253775125635818353,
  .ecpp 2560578990680217031274541549108173444127686281332339370462703742563368143940103 228073503016213325508666304738545687425489721904837515628686113758527669707468 1005575332237547894097291386195088272992888575047338133906691990026807827785013 3 1635214633637073283116906965888744181689689649041544755772139771368295415075944 254533357075 1205 2131096290389428283710077529642436347345663459472372837043895195973762117240482,
  .ecpp 2467385851801449301224622521292489904462215542394204814247654673174763026375974883076474024171522051 2225865158087170737502919113494555642440645072162103649461759573253966648514870956645336937108621390 2306372055991930258743486916093867063114501895572804037723724606560898774468572265455715966129588277 2 232538896974033675744144970155482899513332335303270264780062276584977477587494012101527404125635416 963604661594911000575 1206 1806469566192505396008904213045706951467706132513546095746931921674613951016729470648712115162244912,
  .ecpp 39057870235303491756802975129312554045520719009915464477472886266486275938953363571670119419512270855772210967 20979265454645561995148649715536482192326816920660964649539591923865993829902917474265508814882496262499998482 27005467048198205249033424853461839476724784283745797925517356704739421199586399506733712349759087793590735977 1 34516949969027871382498460796012935423819229993035627913404129760278635901690708274489034255343649684669913829 15829656398 1207 16090843197539727210111899711707992339068721715395446326641191593123498714145083009628390153231970864099666143,
  .ecpp 4511892073403039921025912698279079336962658132728138903804549463159822661521901559514601364254718637420279520732041720359 4266920009400804471572503923516517504282467278912449967607591946331955833621756557111697802081076982590988488548930552692 3368689108059274490243338416053790784455100814921590534885414384629777464654558214967718074111057581550254703877522937913 2 3771021755491844905254993598478001537065630149843313040610341778722787979321671695897053173509226296504865263880023545452 115518128516 1208 556487783114035298611037280458834981560988410371762632792301559332328985079584029715261822108540506731987110042761376905,
  .small 4423,
  .pock 53077 53076 1 39054 [(0, 2, 2), (2, 1, 2), (1210, 1, 2)],
  .pock 186757 948 197 137264 [(0, 2, 2), (2, 1, 5), (674, 1, 2)],
  .pock 101326602311754425976173 21298515719612428 4757449 35233925097443465519948 [(0, 2, 2), (23, 1, 2), (146, 1, 2), (226, 1, 2), (1211, 1, 2), (1212, 1, 2)],
  .ecpp 15078698584127429646916840077053027 7827733139019716068469098752491806 192255897970667496673785809310195 1 3889324124432161197836648938465273 148812831380 1213 6365707831961106003671531103703862,
  .ecpp 226286361048384176977943718581433841547625926738269541479 99473831161176533614386452589477145498062220480947739729 141744674456912414735572207920129377514583455900055006979 1 90752657152050418212518630897894183722699016792333976247 15007021977784222645752 1214 75503839521616883190198343533359689519465151332889250208,
  .ecpp 1773522283650823760351321108576175392125327787778370447714848188038120607333 961740153515384842357534847609337686838026665118914344499570113154366371771 641160102343589894905023231739558457892017776745942896333046742102910914514 1 1673301644417065646682192715005062126078526447371125790291289156201293940665 7837512943484968354 1215 72319329110186418278340626937021874725232761708309686355857657388881486743,
  .ecpp 1850896676739424016179113660077573524178185503771424201121663511841829558429642475757 1184825521602931054308697490409811753012967330763578474150807547731130515500244956575 1579767362137241405744929987213082337350623107684771298867743396974840687333659942100 1 1423260835185816890460731542830842199347067939231910356401258849769913613443200037888 1043627528 1216 367331039609336707253326162279207738519485659460492925472907388065552490420378789891,
  .ecpp 1395304012450045012868673369990459033922297678729000332205448151678870037778361411567179783 1190794617398521093197022921487540536077685373620884685139200237666601013795618645200164667 1258964415749029066420906404321846702025889475323589900827949542337357355123199567322503039 1 1366439512338767310227952879324317708791251773618954829405767361168802866767018352158346260 753853 1217 1197313862488261683467392123425098173585921241135357439348118118368378875122178898750104389,
  .ecpp 7330397097770502164990648334098461894076850456048747291704883705241791948183275835077724874206349681687 782791877503191204918642753530588607932708618428812095970398638130326114943092614276452379576833162713 1565583755006382409837285507061177215865417236857624191940797276260652229886185228552904759153666325426 2 3216925974975953961339755835807045884460889915606040659819099394879396654644332920729529627923554657427 5253620022850 1218 6773863925111699216701202550680138786092298613599201234713185555363970056831854743750196190030722352902,
  .ecpp 2829889728653460735924425513555539599015713667202277667618087729664779030040827901735034072289591873859726557321623589523 1621870555260615631278259863098852749636162299740033441026662763934362014711974440989343331143242875982737369552127906669 1081247036840410420852173242065901833090774866493355627351108509289574676474649627326228887428828583988491579701418604446 1 1609919652772453311748495014587158153795993381372649803854741074606892589027415700217015830218136298603764295224190295962 386048626139797435 1219 309254738071275840503949364645709515720669753926778055644662878674094124792572534400453685369450980009213330550084783618,
  .ecpp 95290876832947983360783180317955684917656126315702295901703868547071319582370590228800307733630009249081283186879115127996973 77587035992534888023023332033031374431494876671598055289570493343499893739108331397005742145268875064627434273648541490193706 51724690661689925348682221355354249620996584447732036859713662228999929159405554264670494763512583376418289515765694326795804 2 2397023169027464082871586952790390849474559644852852342135961292712142941218414303204720717214515797161589255115140254240995 33673 1220 27960269896090613815303385583849653609784194928305173359649983998149458588533385204965851358646125980614592725725609174721314,
  .ecpp 5215870278571998733142178156054409948318737650579862511998132167806780724748419341306752086023386555111281992767847802781236137251024236061343 3146080485487872251736551903651866318033524297175155165967127339312026468895871983645342528077598239590931995637749468344237670087919380481443 2097386990325248167824367935767910878689016198116770110644751559541350979263914655763561685385065493060621330425166312229491780058612920320962 2 487145464187807584708159928781071694414351954627260411412027291093200574919406631327556256256292296385219652199249582748768631721857866199284 54736302696802848 1221 4099682593182159667027619233505156359870764287808168223032116755448829893177081402282996537162251507562334669770059377461250807859228713781997,
  .ecpp 932312488502216868315410943195490251584830170451264135175719009806315614639516919911998418308744520002026385586676932001580035987966443174839044493443199619 381155891198960216307831520371099966173861438953910503054176389931036243709973581223362220877018933256851068315289175664885055280690703420501297822919267398 564874756966712433643691327979230061310851016119695047094690596556129367353154694119574286687594128838576174072418427777116715516449283338613880046427244805 1 45598536164440636382405327199461177922471221946423204301102025967579856995791494967540721860939293157886788433194307096102303892250402804329344145386576076 178745336580239 1222 151741879242814534034331295894840396973814663407287124839344917737851054383530491821856552798708075293519792961729414034535831614058551350341963852854547629,
  .ecpp 395635978545509256810154888494144823376048121079136244044658166143362867857461466762628072524169307613834960359507335864848957554687776084513202882181500284201606966751161341 5935073741043467897320573958931796364300035452142731713628133117329956795434457796136335278351885371006291839100408254729527478315767034155882016110859138830893733893076064 3956715827362311931547049305954530909533356968095154475752088744886637863622971864090890185567923580670861226066938836486351652210511356103921344073906092553929155928717376 1 86457962005953008875842016690928086043370611416307508530404451545177380855594689261963999978463585231836400416545863879054469240555916088963462986371973654670031020662030010 424359840101582536 1223 141762686780732449899016021888332060641759665563334625199120918154993677125770483334956849933513243381089109564510827672118911059083100359676303181913507362285167483044806081,
  .ecpp 76189752486292578069029892354238089946740436351880062691084429851337815780977188596829007535871795554083014884296257828926712170693579546716023520305794935059960726361408322460726019183337 66886470754609152883045510029101340598287959647753305670488214743514544553389704339475481660590521231831623260502105845244618529109945895770509581205686011700643329355297109074626857458901 19782229218583634759405320485702895469652035220830851725402236208147639762026511540040918772976949295217371176883665273677495975183607527992302549870166878842249160887234837020153473707438 6 69681565884497618894499007271092163273840001305713440083352511054252455194341004029626544316424843700626956076518115976643639130254193063214687144897645682202285200894055840366728682252495 192575389039166 1224 50234673904075792901068760437945108114554232431641367291344588502746924100521630177047185768651045575919364657063649848794521403481781653068869494487534340648655517022891489022066122077683,
  .ecpp 323107414630467218532558922077121090867956415719264965698044333641658247891806348147889046969385254495152475188413922172340858214145077142417439138290869982420485310444541844301152404935994064654469 34864609510067736744901604534870370745371355928318327029832177402022382199775510910406715305509568086446975036269008552786700512171719205024974582190409805931552474540278474854057375163682597300423 154188617556912721837388446738867524616480613144179424605791014416582592230302797263171969397141175613646791777829985461162553420943984654172445822350836402048898402868551914572460635196908151285387 5 133478314784697311412942427824440150719658872644372551796945569437799418985747681283654118426194215232486590097669640929118754185256402597371908748338231471661960095031268783611027049211633280098642 4240825099 1225 137208516453104848010313036333597245196236189814670084893240034398954816210081449649973864759854757999616712948082238935439631561309581387832056654301956182945250219049355597596662009485465660786069,
  .ecpp 19694864798711643182133259715783526849517756664085812280034968350866804262425769395853473272724413178687747652214531968288139905528645136697197009718251331778857313233345087824313085287136327489810678187607 12463034190065785521967589906189081226995033629709383284656297013607167971961954176157151807647386001353031816513930175756541174725008828893888267222078278460735492134821538450344481000902152011788809462347 14873644392947738075356146509387229767835941307834859616449187459360380068783225916055925629339728393797937095080797439933740751659554264828324514720802629566776099167662721575000682429646877171129432370767 1 2032799651933928029926914262631739514124821812716258892939024636055903772531134740552324758511377237241200731265218710634977094472601712809579652380834203620271802550415776451819537484386990160872774082129 60954543 1226 8664219815504724601724939595575760799662819511741629739669022508283166609566997368974132978060323028881906083508834702757429775140025290546269641614982704849928561892715013916350628766818947014295033151493,
  .small 3877,
  .pock 362293 1596 227 48935 [(0, 2, 2), (2, 1, 7), (5, 1, 2), (6, 1, 2)],
  .small 2179,
  .pock 2819627 2819626 1 32829 [(0, 1, 2), (224, 1, 2), (1230, 1, 2)],
  .small 463,
  .pock 18521 18520 1 12514 [(0, 3, 3), (21, 1, 2), (1232, 1, 2)],
  .pock 2889277 2889276 1 1849235 [(0, 2, 2), (2, 1, 3), (18, 1, 2), (1233, 1, 2)],
  .pock 1103940787 80106 13781 504156258 [(0, 1, 2), (2, 1, 2), (18, 2, 2), (674, 1, 2)],
  .pock 325338253974581899 325338253974581898 1 207433915590433157 [(0, 1, 2), (2, 1, 5), (25, 1, 2), (1234, 1, 2), (1235, 1, 2)],
  .pock 7730966413319327020385761220368519 7730966413319327020385761220368518 1 6308818234097986853065017062087045 [(0, 1, 3), (2, 1, 3), (1228, 1, 2), (1229, 1, 2), (1231, 1, 2), (1236, 1, 2)],
  .ecpp 26086518531862512179907902164870708459439584933 23173189984355967375411165155006846651140859993 6753287145616474190304809381714328280947378351 3 8098882695162603130412686073780253344582913769 3374289466181 1237 21061487466464191917323725497442025404091139458,
  .ecpp 164513942361243298802446533824746199958569657390360645087369 1 0 2 8590631664221815214453005815194853781009115479777191457718 6306473673760 1238 59823604321514402709539134280064509658769224396577315922600,
  .ecpp 22448245503142755175971520231314139743907164460269074734127705896252169881567 6800935550025764890194447720010786332092041322005047894599148455599760314421 13601871100051529780388895440021572664184082644010095789198296911199520628842 1 19260916806636685935631367871385881804588874496903812699828056035269849082963 136451933379910188 1239 5152567501039693763116164493429874729014071433466785137406084346125856242048,
  .ecpp 1644794577472531313088869227903958712161565468869841052717321762237110238127341735390849813889 237056536000516689776731599938609981155128845915183914013469293498142039305562432872713331881 1254567408982032001910400551895045795544462876523349977820527370490168184955269445509042097180 1 117378475965807718909439039244782907399781507636416239777831011173253099631936230688397802408 73270518056400444 1240 477798315218651034348776603141177583193583110201508307382641107170840984223179751027168589710,
  .ecpp 10370977006158727223160152826215806452874908327309221434899027882765890462615252664005292639868556729291 10045617437229881850743972990413967741034823903614603595273902732528857185254412579657210796802107903189 10154070626872830308216032935681247311648185378179476208482277782607868277708025941106571411157590845223 2 939453220285733901449548614217499462841962024279429855825595520604783535769489379392213780128522866365 6305332683 1241 4874569478145887815874095230517103892552837759936614720857675976788161037100502488781493600279364324911,
  .ecpp 279660920944753601672765913631385165379696570143586319010961128374709981277239233069799885778346459663244310713562953 239570702430076381699396289995447414445988282019164363875400514391812571765263572384164242056196676541385126582633230 199480483915399161726026666359509663512279993894742408739839900408915162253287911698528598334046893419525942451703507 3 245345458561075912910010494102200300237952292523023831067971903581827397147908082562812334816177818808303733949311814 26965725676441 1242 34803415993295909692857336560928258535411783030125339360410754182701145587303013450754447807784504217487248843686795,
  .ecpp 8406075565408944690039497340618914373224283142946177029375501256649715280113529435236794186288886036390710976345369999511196677 3872197211977682369919225764615454234696571523852545515347253034244800759902606691187793021883160377089273499761777558304321187 2360904427500594929879135239280967521854000984154668344004503626776495919832299109838125967081251823988794340900580077902029357 2 4905201178611210416435218068221178222640063915728475902234192174949523307964429592126084348553002414295258487203866007882312647 30058098704 1243 815458349236531423079657675406558405153642289908312722253396132801829352086769398683209056174614522627032510714230080438485868,
  .ecpp 26204270687434382004364674446206006822328056855824094099646754941400743958628634387668688187458307834797086603182040084108874756129522688084819598744445831 292982875771904445427595882616243544577398823416594663402926650434623132091798602392118207659486298084754967132263556002067313941677911638542389751482307 18836767211891808748238563749679807756246565746493504495644827662962070588847483069609010427383141280926914248738589984082230635814178713036410884669881320 1 3459594683337899330945082040970027717598535712072178241266273370095324247746965195425552158429293699714441764593470776773668989520607916480712925781471916 3117301347523584648033310267 1244 14308899348132459312484217454989092920163779233659581250942041279692446065222690182028508731876572744937194587932845811181243764908318520733318686313874253,
  .ecpp 348147399115490473298491045414894562475320947656181150098909190608449577072992416624176576404665376671883958803044029433020475416371759288687924293767446672240091599 344859574119944315981675092040814375847477133572243241983709293117499507635849463323030152472219171273622547620446950117412917850202537139389766448005584262170971391 345955515785126368420613743165507771390091738266889211355442592281149530781563781090078960449701239739709684681312643222615437038925611189155819063259538398860678127 2 182578405647739331996874963634957641769769543247506008292578570365350863157489539940743191683356587166478392849424603786396686625208673039284850673704317094615750971 13285903022 1245 189526597430532985857977437165151754964649208731026904143782378107713442980877235935104653731735463430278411516897094202647843598153725285170007395821651352307711986,
  .small 2707,
  .pock 498089 498088 1 251801 [(0, 3, 3), (75, 1, 2), (1247, 1, 2)],
  .pock 13637385829390622419750524737 24698095377296192 552163461233 1933697558281554744798996494 [(0, 6, 3), (98, 1, 2), (143, 1, 2), (22, 1, 2), (224, 1, 2), (1248, 1, 2)]
]

private def certC25 : List Cert := [
  .ecpp 77655107900429862457551916569007197763301 72923286977374689953688989129565368474216 71346013336356299119068013316418092044521 2 33562165650750287691317894909258249539534 5694281064709 1249 45493115129384780592034138219545270536635,
  .ecpp 208787270720802090186736180960536589854838435727973828407267 136890282176034151012796926267068057363141670741973222851433 160855945024290130737443344498224234860373925737306758036711 1 166349198717270751295495552609145556173253753693208762699486 2688648259796524489 1250 179070405938742892312239921256300961826725242039240742997068,
  .ecpp 1252161394445873819303086995852626422296345618134706819743285139279143 662496987639694731171630430499627764399465438206563433853786341419383 24277526944505214346724621715543035500861752759473349321429181186541 4 336336631858420338663750375086840049749012929893820787768543546101330 5997307164 1251 1006846367112314612106063747568195830459092100604012065095960713375502,
  .ecpp 499263631294714403221939265644823092366671969618738720426304369450929483912721717 151031009413823346589634477410283045141299458039123169072878103233805996793571595 267108550040787032133736073488463060883090295232328352857353525306180492499954969 1 334272639780712947064338184964009000807733066637106957121620639953600614528319503 398721469540 1252 51694659423459539260765353440894708975445535482963134045395055313716492818475115,
  .ecpp 3640045761688811317728208234201979901696610721109027143772545628602083453902115124844383 537190043736969841640426916126152847787993706385823026114822838951630188094391386396803 358126695824646561093617944084101898525329137590548684076548559301086792062927590931202 7 2948115574787333391965473609079999576236213160261276594704323939068727168813041190724997 7290829 1253 2894029719687021582865989996805788014816526528180354977123596840950204646655664461169296,
  .ecpp 464583797026699970298155337651811159517483892903160974617739604519129137678186277645882275637939325159 141047863335290863425157548814755222176895965471226054153606678192091038202652676671886155466913534042 403754440241327222482208590977710921129586572249591352514230855140813450587225969545178954069901906134 1 270007648954343567617466049857035153763484007136301473345615500362174209177737861030533223557134428589 127631306704000 1254 56884801367176329075708538362584916459636126511421921071733921817475006959772447782112671031913701353,
  .ecpp 8769458719694016136078213966071387200247345767981493780803058337019851416611829612453488041291173009420794910397807 2383728765293562832058900442331496419119079910692490759227770644175108038003382157613550780215450702828147059323078 1589152510195708554705933628220997612746053273794993839485180429450072025335588105075700520143633801885431372882052 1 8422733383218061515677497610874571010520041446815080844276905086507965354635980417738624514823643740933534010590118 18875946117402 1255 4954055807613732731215186749246076941241045246875335248591173075866935727313589913156639620712739180129795774040029,
  .ecpp 190560118523246510294225784125426742924910137348410016119968592778724208605553504813037357655669472846053387400321652060907931 132777735539745084086801325034669234745037212929039378105876063728700715015342604508023917248443818579011462370832250446065921 113516941211911275350993172004416732018412904789249165434511887378692883818605637739686103779368600489997487361002449907785251 1 165998293148983100373128852167724343972261811337171819649510813264684857618950433573379788396080923097578967280735104568164707 21729974975 1256 24214528958543152720373543113633544264391145960308067109150244598401892824443464723280642272370416579676941994174617405518135,
  .ecpp 5010831236515155857102147729776762248244825666243063407195344171179125200417775255903786770704319964846250376178731512074183471448143362742733 1951311104679325780752152270291222589116334095235030861579125237550062860990004053595234775328549898077878653223066550516137263374177368561604 931471060734049088635487117129376036073503571565686679707052259673708747847413652825717443536626542488421412237844896663455194016188703834561 2 1871004853399551546434348193614641625398041535117253399138545535481120478878789473166792929556693754917089828593721088703105067967701187322378 26295277707354503 1257 2025083435401092730586372598058632999217722424465215763447891117606141284167230469142689956312608460461412718549285634899338234931904342632789,
  .ecpp 3005942970573326672264554010252756889138893573151892361182460838304072958758417238072381489584175792997995976159041513649560697160874144685603641834587 2562479424647309021617965936071369166624577663832356763623313146192535942689672629742609474280597950645905113866302482750215691831040509733548084864555 706338626240430456990459287296660481370087251504273722021388484693666308873642673804279152992340036097938083857854483950290228833735624927164175964841 1 1404488378372300336497424087120640041749827424117936323180251288267978966035664147389698565123310381049514058582155739690457008440757383692588589096145 599889086 1258 2221385923463367263878067301416765887278386508709316566098688317158245185501899329216947970538005764779773881789063735413397099166050458818632362418246,
  .ecpp 20349071611830818894726646131105681736722256821677061362441638536733609409815740630825805227014593977152688845878553861225908319613258584462184912814287646491659 20032175083529712619891438881947684779608783629242676715161792029689189505851510485736616944397208186707350695144251720013867344382974342286961719617207965046074 13354783389019808413260959254631789853072522419495117810107861353126126337234340323824411296264805457804900463429501146675911562921982894857974479744805310030716 1 7728735024499831488081839993807437344917622695898213814109351277900448008939999257167286572924263497508300715448357802486313733462345965881484996741043861467658 6769613333 1259 3455766169466613615195924191890655856811308583685231274217476430642031280576875288811902405941118913718714192259842615539105130981627777142174514342405526639497,
  .ecpp 7314150089033376233549466032438939043187872392087541719959876999785954739303261796347190866375050399997305190143595435559515912856727825447865008406094305437269582354601763 4384172692866680125602025119093159815918969216196993341602293900177645778124776784365681637204053962049787869314931130773224192402826044871321016451426886554839411552347565 484731765566661339218194735249126862883355346768814987748236933523112272315430590794724136011019174700756849495422275328977490649641421431592341498919822557469746916697789 1 6855256159003540404737705470726835493526373313072254547833559793924834031246166343497753972794913850319183736731792564070424881894934744109795877907494894911066052662746421 359434092550 1260 5417631879419634025621341080063061299540460331962480718077881115551369718566991147817400526584807254465437108040041901543258193406322740473610589771053704705868688518594996,
  .ecpp 23668845683365121659934246312283542106622466636329008069750360567002342044801230787142381511530587502189947308630423511790365374305969328694872143230324431122037624889936380308747 10740151375565177114872010181296183229026121539966675010290564713657545086404192349952427521605574709416251581978576410974968372014282411341687123930408814140680142800493634458084 15049716144831825296559422224958636188224903238754119363443829998105810739203205162349078851580578973674150157529192111246767372778178050459415463697047353134465970163641216408305 2 17343396624346874049071293019593228888856842092228343771256721959645012875676099067635459972359562785074678185839508465440903322562090815586108557859220485576522952982027789574253 3236035 1261 7661583069699185711068340803767813318872116920851244682416757007085373972566032889384956848186401168854616144757051322525531715293499965963069583321581990321720987377165689041418,
  .ecpp 24102245710859920684503285758169769604808048027255331491517761904539950606634308789203030505483314155722222621793264312783271738432262331073673979545587166573946406212908474687474256757068911701 17931584951069049597487346870822476078783489649845223309441727797793775047136376123441979346335533859125059492640293982504748877857409161918503224803501763456597132870595101917507865705397802690 11954389967379366398324897913881650719188993099896815539627818531862516698090917415627986230890355906083372995093529321669832585238272774612335483202334508971064755247063401278338577136931868460 1 11905773970195699424451395016651789118827197253299259126443591701569213967865374862856726342653385978335557701294141556640726860539919821025311738643751914101534996011505768155554979628518903643 1018310991304464 1262 5921687860405056251606075319239766828371735900114282569387670984064911869428577053772177820848664867375182244225259751892112302083732300623367244605728785020555517848768472436083823590563270667,
  .pock 13697 128 107 6848 [(0, 7, 3)],
  .small 4451,
  .small 2789,
  .pock 4334107 4334106 1 3472671 [(0, 1, 2), (2, 1, 5), (5, 1, 2), (46, 1, 2), (1266, 1, 2)],
  .pock 2662173215467 2662173215466 1 1701876130651 [(0, 1, 2), (2, 1, 2), (75, 1, 2), (1265, 1, 2), (1267, 1, 2)],
  .ecpp 58519288991378999696873 12631894073490219416719 47434122043246146075728 1 29865378839088379873151 21981773632 1268 44403515391980688412487,
  .ecpp 1139955747245963330980576699575567197839 709233876781223207405220622178219994785 278512006316483083829864544780872791731 1 875721464875620399111777496398879878029 19479999960592488 1269 338029903563615882669457946288483470221,
  .ecpp 144895533230879914584729388590646375770902091752831 125755121579922710935496450207406945550690144297396 35538236642988502428754503941389171776826065613987 7 90527524531452664458122815924754519215458293996790 127106278977 1270 25661707160373588475479758066902979077187193188255,
  .pock 20358376789248769345707680271626563608845443362675801831407 20358376789248769345707680271626563608845443362675801831406 1 5619891562514198269545944175056493871592690205944182367239 [(0, 1, 5), (75, 1, 2), (529, 1, 2), (1264, 1, 2), (1271, 1, 2)],
  .ecpp 97787096163602349033426067696736037051294195926569880070349068323940138631 79036201236244768596202773973646639371136087694304761508746399608089558486 85286499545363962075277205214676438597855457105059801029280622513373085201 1 28983776065068043610617841973396321127418189243014559280309924301793741123 4803285506300462 1272 10157892302907147166711771743065846501083253443489252404548102754439893172,
  .ecpp 6488035015175428104108280982990646308048420129977536666411376986352471324573007432664547 5421917660966146091581795093397555062481450363514932140213661002385896144014080902936423 5066545209563052087406299796866524647292460441360730631481089007730371083827772059693715 1 5156385188707141237331402798786967519720257378166497712632409399071252698124702046643325 66348580433564 1273 1191012649498491463882019926152508287943568240328872239991089750482398258972270515450977,
  .ecpp 14078565996162214693078536233323575629037162962547717641692561687892298190043599534368915638076289 2010619075288698052052557957343686879779628555259654587729337177617380747826886282442561897078492 1340412716859132034701705304895791253186419036839769725152891451744920498551257521628374598052328 1 12955595939177286594000525793245001167593672318562037761959627922695051150447510046511271963201509 2169927561 1274 3394701761789287100116322605111777998087530678977928003542166208753246959757065158071853001324168,
  .ecpp 66019170555245136750871381175601000988664658543218501284053634573683574460226643135318257183150513592369675681 62353866601230287796674591791609332208502429591821389249600426329470466725765035780087265097698774332881857268 19562854215738479614159267469205887809446733546808092405049072695085786330434476141618757670749011691131346285 2 27846525544195699734708986287860125788679338440640605348804540283634273417064654882094399285679803162555432911 4689339139600 1275 10730432232407214625412406999751663804591705793800992276795272228314202693970137020397654305633356039028118110,
  .ecpp 342963154304933875573731834338924678843737022417849238527147311222067133521981633441115991937424922157757653078040397830823 248168723150969018900753659901432415365391712881297150170986483395925324284130712247057581029985744207848956769849458827682 153374291997004162227775485463940151887046403344745061814825655569783515046279791052999170122546566257940260461658519824541 2 204572810141095889654235543355000668278781257144015317791104677925695376414292834521216248249948165019750594608704663197038 5194902502114 1276 258023660034289961951107269213092611831525071250832404017971230269078090075055855093623543874094963741960704856124216347476,
  .small 1093,
  .small 5501,
  .pock 330061 330060 1 154233 [(0, 2, 2), (2, 1, 2), (21, 1, 2), (1279, 1, 2)],
  .pock 19753 19752 1 17540 [(0, 3, 5), (2, 1, 3), (48, 1, 2)],
  .small 149,
  .pock 11831 11830 1 9641 [(0, 1, 7), (21, 1, 2), (5, 1, 2), (18, 2, 2)],
  .pock 94649 94648 1 5382 [(0, 3, 3), (1283, 1, 2)],
  .pock 81953569958919240671 17064268210 4802641927 49645189032558199044 [(0, 1, 11), (21, 1, 2), (23, 2, 2), (1282, 1, 2), (1284, 1, 2)],
  .pock 9712973204391190565845579 9712973204391190565845578 1 5295779142995880454424273 [(0, 1, 2), (2, 1, 2), (1281, 1, 2), (1285, 1, 2)],
  .pock 4309944474729807325823429369512360411 4309944474729807325823429369512360410 1 2593118838171039959465699265837393756 [(0, 1, 2), (2, 1, 2), (21, 1, 2), (97, 1, 2), (1278, 1, 2), (1280, 1, 2), (1286, 1, 2)],
  .ecpp 25101493279803877927647580205110468738204046063 5012846470331420150176676656395570447844192877 8342323807836774524706395452948411913412627569 1 3781933390759851219928058117680588612965218672 5824087393 1287 12672394435779072206518239306945523750495487339,
  .ecpp 2119260664280250887744214059013033950839576485701416194653 1676219796979555186065412025867745933001083683887097143029 115699065025822693676335308810627293161868426148046662719 1 945699597722649301094486704534279856089492745782075206604 84427672914 1288 1582095840775999950326828536311232895297673335746387232109,
  .ecpp 926566769337465450762347510170212674562344439956177710690547156718629 503763749214074177072126217399492887414729568490936049000516247167408 362829409172943752508719119809252958365524611335855495103839277317001 1 314787699078267400986082707785109339809450791093051588210998192654790 437212271692 1289 230067341536106927167214931937881012573867029276660210482504446999625,
  .ecpp 5780972006377024680409744637834905235899411731652512262729889865849454154379391 2649334775203400600835384188191542962863768316319544925884002611141117138077411 3693213852261275294026837671405997053875649454763867371499298362710562810178071 2 3914377388222486958424518829804593901629311168805041272463386268289065683093466 6239131596 1290 2836092667113314372452505910853837040389916420089431632169248199740435498865236,
  .ecpp 501094704963411356053436320854256862578417607035867958104724596086892238344813557068693701 456470315653126114698028262596363858118744053904658937716919808309209812666611236587622645 471345112089887861816497615348994859605301904948395277846188070901770621226012010081312997 1 208019022795446202430104422077493567502241813934588635525791857545826042904537741278340936 86680008900 1291 315273608104770506256458585956445266407313237843180499295299181626786611023059147011049373,
  .ecpp 26521758145830829571462674139353316273052508561193722916446035580516826380513276325274469102955533 17844869530051418110002260881004127773927262560277029115348354968576281722414714271299351971193973 20737165735311221930489065300453857273635677893915927049047581839223129941780901622624391015114493 1 771803152086192685628395440945370318168129324160616764619705868712530589878345163302978631949733 52927636 1292 4107827442769557659624503164718119884872642359157360592531727388317321372679770185784082214756403,
  .ecpp 106210488622405349599706481835346072261821068152435117386898316117608802892852841463433702186681093327512330522361 62619303185841187769308796616299894508777960714919170394994414397333329377717102533782668200245451242288417817673 85107916204619381079868211570824848699047048039408709090607141582163486165397689005022449291901760218904422208118 3 44511360935363526417753004571564783622149751704876450356494380067192747362655969565830153885444986554801223733585 4004654896496801 1293 75901044582627324474288789886554711651341537526549853135490832189308785610382938379647635963702598800924946710211,
  .ecpp 3686839203203908875430996692179542915310607843499662532720252170412169301591070559195321429910935928304254470448268332994195635951511 3055127884788885297454261373265842817015260981038876070963835054510207051163231984164942285589119153161269256837165302644393842109167 807805522124620573159175351450714239573304706192696536402472646202748266911797803044854380422434126006094681075354090764864016088941 1 1720581838513887304008024173803391250002974165105746146508312436484504429084812114145945256644049298118205734420000985077755345752975 34712571715126838901 1294 21116541502373588458969812867753042803176661192702787761224768487774683750543429355765620307730301318957077425413408679722346585858,
  .pock 76753 1872 41 23014 [(0, 4, 5), (2, 2, 2), (18, 1, 2)],
  .small 4243,
  .small 4129,
  .pock 743221 743220 1 310887 [(0, 2, 2), (2, 2, 2), (21, 1, 2), (1298, 1, 2)]
]

private def certC26 : List Cert := [
  .small 3643,
  .pock 495449 495448 1 324461 [(0, 3, 3), (25, 1, 2), (1300, 1, 2)],
  .pock 119898659 119898658 1 78121057 [(0, 1, 2), (23, 2, 2), (1301, 1, 2)],
  .pock 992753290941648740617396235622905503 20417336650657688958 48623055392960369 216543328538353694675088694974066617 [(0, 1, 3), (2, 3, 2), (1297, 1, 2), (1299, 1, 2), (1302, 1, 2)],
  .ecpp 27203648947692288305162746892438830120264101940932637 18494959133052327512199311728919249962455536654136472 21397855737932314443187123450092443348391725083068527 1 19018045554235366043145863311322055117067440103407489 27402224899087484 1303 10623330756659678462912338971528525142172660199784405,
  .pock 150333240073120286708603254480945742031885404371612993511593 150333240073120286708603254480945742031885404371612993511592 1 74099133471100732221491993188487057334054202679032701187905 [(0, 3, 5), (2, 2, 2), (1296, 1, 2), (1304, 1, 2)],
  .ecpp 15190177259238416773212873788912040586044094096947228682563729586744999 8201751307595560613667816141711476662647581002515068953835295167075313 5467834205063707075778544094474317775098387335010045969223530111383542 3 11894294580208566654132228620480549854750090296318601334439720965216585 101043370394 1305 13485810951195348617778566351343786093671181180041980331015452177046977,
  .ecpp 924096894436082753635682882052656544091110770381579464925797275793608265275930263005063 0 2 5 585916824248682353911434021518189800990347939252542391986295400449398441937671206617664 60835162004055099 1306 405057861860879769368830613629979912461229315799065667414555630698149494138789954968660,
  .ecpp 209687755033870445890640206627864759339540756473523830497602979166193937554656872513678489575981 10453771500739660005793579850233265715657330687068600956752676559844967219510679888774419040799 6969181000493106670529053233488843810438220458045733971168451039896644813007119925849612693866 4 106827273801413354074310547931561823214794267384762973841424091107072891532591619469456972962199 226911005 1307 153249579151769259050356906523719192356273611538667750250036964786324631133911280428666629906056,
  .ecpp 18447714163387972081115281445851952035605364320627527013147362368227026773881839758720693716202859812875619904677326721 13897285072547861583428190533451100095788800357802782368906521402117494695784150761166489753316429020030118987914038147 10002850115114497993386213744379699559543192313187500221156343112778358514996018479622626762849029271167594704815209373 3 5239635031952965981540632730364884361494374320268747075558577852246342159241890134740612623588491115693505454442575612 87977069335346498962590 1308 7039850227612084030756983683489453023589783639678145344421280783719881723078075952881255179629162378783555700327239340,
  .ecpp 5188003612498482749043243757049257548495605814211061821713549190574430476593537913142404461653507749054226716930158470544244803 597631253281185115932329809720496918637507237265897646432400385027205067810470593289451938025232961637772593780603917875457186 3857089910519778576650382377846502978088742034317972978763966383734423696269339004287904266452493807127999540473841592279801326 1 4962137812256581525117125513073669615284217241243881345862482961849150370960101575024281762449497014814777312142029973350349667 281227450 1309 3353348600363686427904179410888257330095886239563646559084109513866729066102412738214833275146053405620787385021686370875009391,
  .small 1559,
  .pock 54401 3200 17 26141 [(0, 7, 3), (21, 2, 2)],
  .pock 108803 108802 1 90669 [(0, 1, 2), (1312, 1, 2)],
  .small 2029,
  .small 2843,
  .pock 17724719333173 42952044 412663 1096588211495 [(0, 2, 2), (2, 1, 2), (508, 1, 2), (1315, 1, 2)],
  .pock 11450168689229759 11450168689229758 1 3126413120636391 [(0, 1, 11), (25, 1, 3), (6, 1, 2), (1316, 1, 2)],
  .pock 1161619613522359050551 1161619613522359050550 1 1003997339535993929878 [(0, 1, 7), (21, 2, 2), (1314, 1, 2), (1317, 1, 2)],
  .ecpp 8255244032305390301882863678216938857 5896602880218135929916331198726384880 3537961728130881557949798719235830903 3 296886478347525764847760247086975120 7106667222390604 1318 5410799419393931936409930007703075155,
  .pock 2800572996681507102007143473923275231992577179 2800572996681507102007143473923275231992577178 1 2213492261499677200870694770199227978895458775 [(0, 1, 2), (1311, 1, 2), (1313, 1, 2), (1319, 1, 2)],
  .ecpp 5919326277845373190196787969824784360583166155931631991122896533 4845214486789121775018559679701137362333230987284875912337292893 3230142991192747850012373119800758241555487324856583941558195262 1 432712483144654891691499928374555965404822027360561665677577552 2113612566021089784 1320 4443998829657714817883526052742688793447254175125360446602656428,
  .ecpp 1532372810879219666846370293620589618018231169951814889774153968822459611907 374103255953335757484009085699122734365741861394882335845932442286985479557 498804341271114343312012114265496979154322481859843114461243256382647306076 2 47659740025212311214368354475805956507700927211414851234998879858437067030 258876219852 1321 699056397468235185782722617614897842574967713881757870798150966184476194381,
  .ecpp 45887829876673250727980403211629693522589703560666710859352103941154775926548952343920577 29875503908429398486662971212456015712809779257718859430680562519451794686740485734147960 35212945897844015900435448545513908316069754025368143240237742993352788433343307937405499 2 40526785474568100206538022634631551955003205928929342718461184128514815214500009959319260 29945604327412 1322 31104614052915769995181491534395875943254679593899241109681533227449979992915543121975184,
  .ecpp 740683259850089542839174395404793441805200085886221681623303636394961226193524452977947091374298899 357477834451677933745802604319014934658828895216061450113123207445077937713826406592415133837326925 485212976251148470110259868014274437040952625439448193949850017095039033873725755387592453016317583 1 547079265933813873590347054054969026839646561556639023756802391932532095425850032957279682428487649 16141169932 1323 363917683700181126080195688421579347922558627720562309914372602488110082581227157867828543009678321,
  .ecpp 174249916896083198539247207686111148320270410179210346050872569966499960236488676162512245927606965915559564591 127548679972144301884171513707767834771232772262616409691367700147356939078755630604084675589283344094529448693 143115758946790600769196745033882272620911984901481055144535990087071279464666645790227199035391218034872820659 1 104579081464300854418914904403625946172363486491584352403432355061155241470520532884665520534789885748585578264 235255643460 1324 81625651734617523990784785386729026549143241067171738486172717935520551613320346159111770600929631266793384190,
  .ecpp 131000268055609921839337880403168874871518195097038587116150308718344497444830568622793920406537331453336153249817445002421 114683302184171208266529063100571648068142586678154988562628490533872642706264901750825434745518346841445705300920277493377 32788778770910831564573415265991473754922326086423796669702224116466929322566411626285649694833120743185085784007703328111 2 13437480578110468552066075307139303092567819709924175824967157878523720396804814379519859235450081902749951257467924840674 751795297175 1325 2611328704052575095030343040690243010168988604376837527937856287101114723123412754270769195310277141632208937801462186452,
  .pock 21379 21378 1 13606 [(0, 1, 2), (2, 1, 2), (5, 1, 2), (940, 1, 2)],
  .pock 143981 460 313 122108 [(0, 2, 2), (21, 1, 2), (75, 1, 2)],
  .pock 863887 863886 1 508722 [(0, 1, 3), (2, 1, 2), (1328, 1, 2)],
  .pock 136509820765287831919 6981297185394 19553647 4062641307293884495 [(0, 1, 3), (2, 3, 2), (5, 1, 2), (1327, 1, 2), (1329, 1, 2)],
  .ecpp 27668422539132555428950271006811181 0 25 1 18270271311994326727877484797236152 202684483680519 1330 11170804841358391668741980043694386,
  .ecpp 3323655915407500945889367126221569672316190158723 2307407256226473532875089443943540251128155209747 430386199015148706620270587221836943313373420257 2 3021835707819982708822795215536516798460140359095 120124517785816 1331 500168206868564796402052991559665148616551421143,
  .ecpp 565317712087894987931775713170441773108718874425693559390099 335810012165799531924710104387633420388121336088388034218186 259307445525101046589021568126697302814588823309286192494215 1 213499442437657868186847328576707803961612676264524828877227 170089120678 1332 214958960787583688000699810010950519446876426507873824089650,
  .ecpp 135658802415331370882398687409823621920682002453793858443841699878867775253501 44324353659170515126003575723322742857198451049842642381994029575295015495978 119988770716334590672268175422097576518586969002424333883890486302775193832986 4 64940202483821162343094354412699422803484942198294901459911125955536914903332 239969135080344496 1333 95944190277012283515587506800337076542496812434896558599228798509081051770860,
  .ecpp 28896479235215334052585758748723601658304200330131450865349619238489452179788748533317 10189952153646391665743741152689803660541115790100781293498500572491928551760028128828 26057620925907817145552999934275603545896877413488154772565413207320920487699184441430 1 22225698246733524413487144463730242561338617386099423562301068824451657996952086703447 213008509 1334 2347861962855969776506466499487144971780250333006961040506016130340294900777907478945,
  .ecpp 120067398631030282795863944470580688386037953094899498736490236324419123188610302026015603042631537 115543959726039457082607771518393335263072330171959202442417435187847038072498113090142396199124626 24944336527040675221100738316235719052127241288498845265254074986232757342496137555761178202520809 1 107426869006518875055097855916185189718692436295984423655734661161845310591608613395054605544468872 4155087464244 1335 78626772546811297777346064509670074927719285498822126265572842442672175864938512659472030127661241,
  .ecpp 467282777504527626238734514919136063955942095419431480768778687977876205598985845723125764727027944939520821 391955097917206900592942721543139826782205481567512281523447809280657335796838684088384405351632611540418222 261303398611471267061961814362093217854803654378341521015631872853771557197892456058922936901088407693612148 1 3197998351402837122324197444906324336588507644068175976324939312182304228634183553837749079825044077091958 3891837275 1336 407035292065509706236339877154569195880349234058643633115831403164434575799094642991819711988515919892530148,
  .ecpp 1224721520064119488596350204367183389075849933159057042657510865196266522836010791326704071401133481210606910779328443662773021 732561685966617474954519196006087138753887060659438356743106326825072337594913857414556747801028791225499329399422211213071565 80133950623038487104229395881663629477308062719939890276233929484626050784605641167469808066974700413463916006505326254456703 6 456235912334856226691721964031726647030037055736798730899433875560666720529678558780841585586212987085461466984740452012193907 2620942990034022468 1337 1118164422798345696883778570139188916987072125027888042443943830358472375094783815620148536799591118651520471353515688357074514,
  .small 241,
  .small 2003,
  .pock 2896339 2896338 1 338179 [(0, 1, 2), (2, 1, 2), (1339, 1, 2), (1340, 1, 2)],
  .small 401,
  .pock 142591 1470 97 138588 [(0, 1, 3), (2, 1, 2), (21, 1, 2), (5, 2, 2)],
  .pock 4459961299 4459961298 1 3047699518 [(0, 1, 2), (2, 1, 2), (18, 1, 2), (1342, 1, 2), (1343, 1, 2)],
  .pock 553035201077 553035201076 1 229239493637 [(0, 2, 2), (61, 1, 2), (1344, 1, 2)],
  .pock 1175704627199083313603 1175704627199083313602 1 83711672358086015754 [(0, 1, 2), (1182, 1, 2), (1341, 1, 2), (1345, 1, 2)],
  .ecpp 35812011952588677483548405599646191 34974304070656778595044349328309435 35253540031300744891212368085421687 1 32575262740136819108828417800218738 30460041684028 1346 32373383958382760395716074694272066,
  .ecpp 21236495042588006052644656696927811148254546650604511113 9741852082111396516697516403659296565860558516403336386 19483704164222793033395032807318593131721117032806672772 2 6774404825908228096026604184128301555027786572744715911 592999216874575021808 1347 18327793707884569394564351624523458890443868755519224717,
  .ecpp 336411486039733669203141165902901972632491835012201094899733480465109307 260890540194079172035089067434903570612952851642115134820201474646411284 123579729565616449911357979311270112395609245514686116493779645885142174 2 168553111871235848190439936543682594582209245213020227404109883417857633 15841196269209618 1348 14933700047417114982475596679842381826949094314238280666624172747371139
]

private def certC27 : List Cert := [
  .ecpp 927507854223749648203596969644540902543415070820995507174621127123214285131812780577 532925893313336519415941432262485162401139592517088303437013739271625068075108266839 46114644134307796876095298293476474086288038071060366566468783806678617006134584367 1 862683006583403261435463578573810399901837107637936016010658990034952443622484357868 2757063574560 1349 109442263428688701639570854505393187899816729333654940780560605625200782040535561886,
  .ecpp 276665215957071464748068874202070168105083059865070009159402433959034925432345488428879388103 75944262671632363757728791255148624601545717646173392134466483295531297348533595534050860355 50629508447754909171819194170099083067697145097448928089644322197020864899022397022700573570 1 230895972596807670432412368897791282850608633505401680136789366574731676569047171438444804313 298288812 1350 176077343240958485624875206980241129097118572990203771420852581258138300185387669276737367836,
  .ecpp 1069961413277248907658611907316761515645468627866321781950514994723804124762614663453368488432684572349 918829327891821912299418495991657605128303103094706985999142688702070893825078915454540479812213280337 155144357245180308740612754005448624525602176259954199381675256878957067004157223819352151316933134767 3 846760554265890813239083147427250521865780262907192280186696388417787738596581199071575658130067715458 3867350688 1351 317320100426885080213148803531333473479031070070079813974140207723620871019885162203490926056510278311,
  .ecpp 32121136712513189115976265106442149595422492179810249263525018157461646472432011265304212714571397916940730303851211 23971290934704567968834778403551335934238363998498560359027981194281870588130057259070323135087980308317879651224614 26687906193974108351215273971181607154633073392269123327193660182008462549564041927814952994915786177858829868766813 1 4307908995199715746786393091418751864785154037992249018600131055015070939448895016630578330974621241317177775375509 30020836559075 1352 733330717208718877348293811442218575618378556295119105991750998348980431576540723901976963254900371867506815068812,
  .ecpp 84220155195487670158656487067478134349796866192499728405771393505239857032510215712458342020029297911463127373953631754217042869 30778442214219999913660472433072970050621764230215024601539604053445265983786029920901310410518410180359745319733982601957688646 48592346541309223328659143977874691483680131550976592536283533870710129666694091851420320947022039424060872671140532319377473387 3 3923482066725800487831954206935962639221400526299295466115983718023210486844040996816657440441349869500671661632078100057711432 2621954383161 1353 78715355675329158743282344161888919909786506419184285039715358264391175417875260002295214886253807388627958363786079427863750075,
  .ecpp 46518238004902842687998623433992104547999965572878134411243899366481646588205251587795609668800522455820958198762334472311104410352901804527 1024293346006306439134758870408412915147426140718065874742020105788901447200062131321331657306187508890750129192857394397490366581083366871 18920390488321969026448737379358744566491408993352931052888033474790220353401957633669642080620799181576153163563636138762002692054578491079 1 30150392592718300701995387521230248514496151659480969572411028709790221190126565357180401288479335317310745651108061354379886132525879095366 552340920020 1354 30019174355082010697894970528752367403269689969802107779240161351287088080965907534852912666340911274493711414178740201588167192644035961032,
  .ecpp 28165330764638749121820426564555948328015408227459961388974829203184152291905146959848035701765826829418856654823116544888938693210957956249277057737 12906814907624819155172046203441633357259721223008885224275299654441056538641857959749215626191813319730371318070349681461083519700115902317155167299 5468942005897731688146251925397513420178526440083002228951226577224652072932663919366671151618275293209428853803676878351693474719109066058147814014 3 5648358147926200872646342770758510901224045930751568315408035518413683531125476739017010601650049812431682659898720097022726256558476411149629589849 605468564 1355 6948637251216759635662274940884729382584870045620216923835965242618850164604927858840606399443146599000566223850198780648223169677130148789273563800,
  .small 1907,
  .pock 18156401 7600 2389 5498503 [(0, 4, 3), (21, 2, 2), (6, 1, 2)],
  .pock 36312803 36312802 1 30260669 [(0, 1, 2), (1358, 1, 2)],
  .pock 2687147423 2687147422 1 1452777114 [(0, 1, 5), (46, 1, 2), (1359, 1, 2)],
  .pock 102744022220003051 102744022220003050 1 11017226152042241 [(0, 1, 2), (21, 2, 2), (1342, 1, 2), (1357, 1, 2), (1360, 1, 2)],
  .pock 205488044440006103 205488044440006102 1 171240037033338419 [(0, 1, 5), (1361, 1, 2)],
  .ecpp 556239605885694643328218705099 248878408922644188330686266409 517251080525423798883654590245 3 93655102796654455025043591961 2706919555352 1362 120585372646627067794172899209,
  .ecpp 46156720213493650348629660790028576735084251 4146425061371504465227456354670133997457301 2764283374247669643484970903113422664971534 1 10740757259285586573443381832705388347048296 82979923984375 1363 20314592808689637132522734378231368876895595,
  .ecpp 1076845796153023180143974868897118340948165429202449882137 0 9 3 6 23330206114563 1364 844040374022171827419795433350720993150652702109022319893,
  .ecpp 33913999186143821493274449957483477259193074609263992209919049710862087881 24592607596969788685181472483789188187952872816074473883216153006707011092 27699738126694466287879131641687284545032940080470979992117118574758703355 1 31613148127712613727111304777290561806699724695536024741881309026164375915 31493830692658000 1365 1783266123741750819475291098106206858533201390917086689478436742345542184,
  .ecpp 86997431693354350269263700929609460100682462995409058468131738379749018712501564697 61800471049129109470904446025546401046540123291363602322453906685133879574665309767 41200314032752739647269630683697600697693415527575734881635937790089253049776873178 2 47954702803184472360055224939999826962741841316272892405863339136053659101371928614 2565236592 1366 24291859445093227421741952802418555933833142849361618364204734484804173758483295245,
  .ecpp 29002699950092110626172676884176045462072879039868684813518869223342013223715462721861752054583443480997883051 26890731087474387293051779740628450314770753030016085416048884934521268605290159670668527341339935923677258935 16519174816571109306620588398053903444979084680108990679052600430467015991243237746316868418730952244237756546 1 24418397316283497388226414521084247039568485699749587656129551865764678755092964634293012371246920747103070133 333374208704457637988914132 1367 479570950047357986825618207509790114741037569716974794078080031094844866042462182455358020016582991018483336,
  .ecpp 46793641261054851498699087726492483909482704762122288818798667841862680123715019963740797819298419336616969599299027463858384663 20056608236781620313485981204444201814429771674663997746161672419813225931213974416709152875552188724095457022480017394722814501 44566832998557647874790045953957790482608317624524191043306893507783937369952662920299967129900405373808284414519363239054132776 5 4491238535526154340605958704656193173088799818621949154322772169559368280169911779855701051111924071282801809586400549462646358 1613423624061808702 1368 19480793711181770193724067489900931835545539023253263204650913606130271408866434039464872351902897985100748405517949447488181119,
  .ecpp 3607125062720181213384791322987818165669713661293227041199869911717516545034951067058994133070631999140070946696879045804281920872255581796391149 304897529458185931733030676667187604935653844016130728284607915499123878794298787169083966995113524812561664533635179308912629880391442020126717 1608905060184308313438971343218856195137443012452583318112767191238004020070715405245110000350362032796772534943806587679977480131273783292299339 1 2719359756499866892302319460990098705604578576135848945212565050968349876246332001429043073875652887397900961809491582352202882690236147880600191 77085795537828747 1369 2933414577125182792264188886453327465111368181992190734711376246872368536796592508554723817998121729325482829242281246842328070938662644299281636,
  .ecpp 27301303729566518418590768252561737488684561525478624909390823271444727120537301867949533399725834288898476172520044940867232510005937509178919060235951644689 1334538580820394768532594286584631247187404816911415719198579145513334988044567425795390993658014995767697936900331466869404379868707533229945191679635215044 889692387213596512355062857723087498124936544607610479465719430342223325363044950530260662438676663845131957933554311246269586579138355486630127786423476696 2 6290329213170655551765663320361287180222738250704897821209665986124369824980250403175510477681663485228447044453529494508012406945998560134878617332738574543 7568715598948 1370 8491741222021847839036550521979565198092782619123228696475568151578006374417299370181940693504765226641671155611711012293327978745325111470474921545692969754,
  .pock 74587 74586 1 42907 [(0, 1, 2), (2, 1, 2), (61, 1, 2), (1342, 1, 2)],
  .small 1123,
  .pock 105563 105562 1 89086 [(0, 1, 2), (146, 1, 2), (1373, 1, 2)],
  .pock 183437 484 379 158032 [(0, 2, 2), (23, 2, 2)],
  .pock 5416471 7290 743 5250305 [(0, 1, 3), (2, 6, 2), (21, 1, 2)],
  .pock 315699812263449767679176293309 2963848717912177692 106516844249 123296922607391256519816154792 [(0, 2, 2), (2, 2, 2), (97, 1, 2), (3, 1, 2), (146, 1, 3), (1375, 1, 2), (1376, 1, 2)],
  .pock 10464432854537496017212302533881481639 10464432854537496017212302533881481638 1 5073364927934546286055606092438026507 [(0, 1, 7), (692, 1, 2), (1374, 1, 2), (1377, 1, 2)],
  .pock 1401094673777223985528829727725748899266627744301 1401094673777223985528829727725748899266627744300 1 177717080174931238716556498481299877071931990938 [(0, 2, 2), (21, 2, 2), (228, 1, 2), (308, 1, 2), (1372, 1, 2), (1378, 1, 2)],
  .ecpp 5275435346470524447950487919190301593088275680890683788423052877201137 4913135342563566431837112543957960846596147548867983496361833601972189 5033902010532552437208237669035407762093523592875550260382240027048505 3 2659634375545386372144079005506278409458281922342452530645482108837527 3765224038892696592269 1379 2970661980667102412976046327844353980897426376543583694556775040634127,
  .ecpp 95582402713471952962464274706393372163703765878755717301139364178574018846126314005629 87384941224360123152222852986030753698673058485432129626495058099426178989261423540431 84652454061322846548809045745909880876996156020990933734946956073043565703639793385365 4 31869876866673444646623615994482479314516297158425992845003596229870907152229670614587 18118391457004657 1380 43009166930567736479279937710324974078917006343739372778523661189556318249015866113832,
  .ecpp 3989750040507202201182875447011815413787747493579299261693553627734719134392275550928019994406613 4 0 3 935379807916810577807301267313562851096513241312363297190068077549987731541357974401634234504853 41741470472 1381 3537231080389527267448523314355458301670876879365519704406701980087294641586725918806290846008171,
  .ecpp 384095796901910827219082792637921386202825739310966869025489813197345514852844237594096553072586303356057617331 179200327441964997491705940905269952902932921146526292209032201240176429250754567974022429459911373572417197010 366965702223256939061968852086333732604852474632357345953872872719350410618620836496728756970743932548575468457 1 112595792313653539638038396843347117901927175878688027131489131581927086156167104256954278947011117426757653319 96270641770100 1382 301965034382906267676916282534281217854908450568448415444313058854164219822922693906535481863730715866006816003,
  .ecpp 1365067470948495772641352497608942164358801263493868582989798878472576090321220431753666484787114488819429542600808455740931 936702845652999683257087035283373804435284357611863953989304064209097399880600647941882323349171845489514079460905318512720 169446073452501197957607190985935148170589150576619774996269749981872903146660288043366053970409734053199538773667393761503 1 588513661510911047438884550488852114795754825713795618985327166605587135349612070745198507379602120308485783898594291454329 3553976591150 1383 12124038855552423834289968332236829735370353387852942442404580098265440454600090256210763697015816832647637563440331553266,
  .ecpp 2120840013581376752948935828347608302395207751339275636870282541703976422351619872228453376197580874668677880095296894807422709331125578013 2100846214754064629221791008731425554927240357668919507857261865772044824152128556769200368990371676338759321103742988813492176746663040538 2107510814363168670464172615270153137416562822225704884194935424416022023551958995255618038059441409115398840767594290811469020941483886363 1 649526173705784871723302251858225779903112456695815134456034410925731223583324320675457893731049316070330510696404004270074485707218360429 1553652151792720 1384 644360691452430008795461434744621820333606500825159936037195764033919627594377474391504377846615595211057765857528159435794782556110808974,
  .ecpp 2030829187555166309152289268276663457916830459164905418531368303068745144522212150716192865437685856777625561307784188603509913615470077077979605488017 587327953685664673954974722750997983580888720173527409089501158714548298820211555503098354594552115649570314653491311870548513734232747893613555036289 1745438094160553988738175994018440960998479452892288551747246307855528962228282470812860813354825314951463917307517000316038951566468549981062107016204 4 2005036201171638562014911207421354254131658167312803542503591305707646510267284234640406271883209243916720935569321349010887846577243738558556501797323 957558879760 1385 948087946844903773814449895488086959804763155752125554341397109207265129980144627893630107997470134197422705539794284714763103530792319346805333369780,
  .ecpp 14224031644645713029810656196961493453398468120213455059519429934315237567222386077810571334605514604369126745521886450576829423941945122001209009390846470330923 8300842262466255862260099226316179620402024401483478120744179648530583437691465879323771466500316261265652863923907121273240743352090350468824254721807697357060 5533894841644170574840066150877453080268016267655652080496119765687055625127643919549180977666877507510435242615938080848827162234726900312549503147871798238040 2 13235616712752438226760522454039278286989212098345458826144473608506541566401588099971781382534776557653996214188706811316416041535835293055793265284026683500170 7004051218 1386 1133558780682509636901435995003014826385039641526050135500254387329624852665746515744133743459597006794078444660460687471944784684392083248309823971155574111064,
  .small 239,
  .small 5717,
  .pock 16361 16360 1 4790 [(0, 3, 3), (21, 1, 2), (855, 1, 2)],
  .pock 56713 408 139 28048 [(0, 3, 5), (2, 1, 2), (25, 1, 2)],
  .pock 19891 1170 17 17907 [(0, 1, 2), (2, 2, 2), (21, 1, 2), (18, 1, 2)],
  .pock 113051 350 323 66570 [(0, 1, 2), (21, 2, 3), (5, 1, 3)],
  .pock 226103 226102 1 188419 [(0, 1, 5), (1393, 1, 2)],
  .small 6269,
  .pock 12111709 12111708 1 648707 [(0, 2, 2), (2, 1, 2), (5, 1, 2), (75, 1, 2), (1395, 1, 2)],
  .pock 3469814414326752893259724249 69287594066219616504 50078437 1231408976047023923911773429 [(0, 3, 7), (2, 1, 2), (309, 1, 2), (1392, 1, 2), (1394, 1, 2), (1396, 1, 2)],
  .pock 373470842937170449284695136647127867413 373470842937170449284695136647127867412 1 365892258532220932327473872110962466822 [(0, 2, 2), (228, 1, 2), (1390, 1, 2), (1391, 1, 2), (1397, 1, 2)],
  .pock 261271931580498445617143757309224742042638806529 261271931580498445617143757309224742042638806528 1 51877261507402336330848771340292804537380172567 [(0, 9, 3), (1388, 1, 2), (1389, 1, 2), (1398, 1, 2)]
]

private def certC28 : List Cert := [
  .ecpp 6266438477181965428926279079954043240878382098175201381928176723 3895933467111839010126570616982948449891716228431938366906136514 5194577956149118680168760822643931266522288304575917822541515352 3 1956318962276558572748260681415138398734974795519102594938966763 23984353923036169 1399 2326728407836697469781285306561757700756564109495529810641251754,
  .ecpp 180151526600283284336794339400439054863695547782408939967872972935173974537332499 131230277652457335611407262820223522047061981464967077044412344469636932317365007 147537360635065985186536288346962032985939836904114364685565887291482613057354171 6 160215932823568138103115313475588639647713881306816398129920798966395533858003378 28748630862055143 1400 668840183793523483385194017364275126026362072626368737794035843174390009029580,
  .ecpp 1908802686017027907142212371724056765189403171766897570027260003747449935390444085201621600951 715665868667568066409393808285793482861825264055268474621910062651587833988676881080773049735 1113378141117388013320333329431881243637684566625811506423693376350208534455932615787722566807 5 667184641501927484110661890574804609652690052667999040179726809482711745681090713767707746867 10595539888220 1401 1579247889218353403024347751129663864889811963689527861391117575651372319658244416132496656898,
  .ecpp 66292169459000492328039685855025806650736362796754468536828731167525650472957450472509901958482187679 16180713244187114444392704625778806625841552172701364007177149622505733172005490006925496304571370788 7648509198287340528657401713364710789154059903236217655211167726665053211466012448334497389320838138 2 25512788058697742877680869792215926761738089836482522892110335574058335569091752645962730446752844199 34729713 1402 35666511704757157801706494988633995086185694972679902156453279035425075014216837234020977860026614413,
  .ecpp 61725394470689576661768964704235228278369681784423888021547179019204432591926241686583658568196090670353805904746425243401 39775791801513179265736533009049645415837131587944237297319942064375621920020087665300911139713861369127468659399349115499 444178328326106588130259929525993772130902057134776656184859242806271184315017378319942947409747711533436029624353475459 2 16946696893468362306043880017583870874070234080178184354822638645551416164093775171335658388254772914264776434168119034876 931111396329617565149 1403 39464823064765951957866688218388546586567085155374656097627585354338176148497789044278822827036781028794944200050158833404,
  .ecpp 48502646328174355775063115192779297095565901573015066709859861320824664251462755549101037571436707414220478438759204447383331317007 15136249668244273402104975397231064568445959354918365491965813457453619713159414968597040290052856119461087044456006992958306378618 34286616784756126081995546259843782862964563992056196069932757751237177626710464712289788443030617926796797335266955160733244156391 1 38997869311113198745495077175392628899701919571844441695974861355871858851324158224099800086379846863505957053722917057968829319527 785781067 1404 8809623292533321768272028133939169652841263394779024395886946723918943069356057888829531094973837979663460120863622234463321998824,
  .small 109,
  .pock 14461 14460 1 14130 [(0, 2, 2), (2, 1, 2), (21, 1, 2), (1339, 1, 2)],
  .pock 86767 86766 1 32300 [(0, 1, 3), (2, 1, 2), (1407, 1, 2)],
  .pock 347069 347068 1 335500 [(0, 2, 2), (1408, 1, 2)],
  .pock 75661043 75661042 1 53706936 [(0, 1, 2), (1406, 1, 2), (1409, 1, 2)],
  .pock 1868071151671 1868071151670 1 1631361795117 [(0, 1, 3), (2, 1, 3), (21, 1, 2), (48, 1, 2), (1410, 1, 2)],
  .pock 97139699886893 97139699886892 1 76611963960102 [(0, 2, 2), (18, 1, 2), (1411, 1, 2)],
  .pock 5884334460348430369 5884334460348430368 1 2804711451847732306 [(0, 5, 7), (2, 1, 3), (856, 1, 2), (1412, 1, 2)],
  .ecpp 219109500910273122711102986110554311 151886458117261807549691744894577525 18286521641887641808891198674130295 1 205880465155315283634528411263069545 37236071876393468 1413 171191394891458569463895854999573971,
  .ecpp 16969046764257843066145541397215815377341170331 1179883074991737779760361978220562249233070432 1573177433322317039680482637627416332310760576 2 16438373506561086876873422343564122981827166241 77445508724 1414 7497548162369018553997807809580530485275491736,
  .ecpp 6469408619807404348097112744496193351461477530564285312340875619427 624296230120663645974179850807372640850242451285992783289052579994 2988864513430019643997944049241894638287482445236085481832361979801 5 5671114463458274618675658024577672994829491005138891246366061106962 381247615713689731800 1415 44150597013641384285876071807349236748396917703800065364949143260,
  .ecpp 64687789032024435208125578765442684827021214036815193277706536514711167336257433 25952585180682085495635544153847072098775760042294149597932117001246932986303378 17301723453788056997090362769231381399183840028196099731954744667497955324202252 1 14817614092052919471492628604114144026503466396183903521495797341229845324676424 9999026624160 1416 42065200640199979805675257297989372463283248758155738558435761584730035376337033,
  .ecpp 1978163798998101175012220646400368523807549565021180915032696391595213018680356774754553847394761 14 0 1 1830883352619504213251660990963458351726358926205594630940653782764597189051617977316381208252103 30580173300076594 1417 1841878760520129860239968506025976259923764206721577286639939822252775498751578743929360318332231,
  .ecpp 7175404485373457052623224593256010694044692669142874368704526655107857466108213566664296145105180653685717 4663706056711616024652434665738537106894270989681906508701598037677178866490862270182923717116534990606520 5500938866265563033976031308244361635944411549502229128702574243487405066363312702343381193112750211632919 1 1218786145079804403779078281117828023696886217809306647616908295576928143422587778002376101853013679411133 3627305529 1418 3076937554095849317899231243998755741577673043990601036071712599108496419907962857114104707977572957334937,
  .ecpp 14222029058882886639152542704461221715711002068718032560816943011223031555544712421604776579046274630893867472375749 3402114088780001153594858588763234357462880607350552703790688642535110060272225048355823857174081037745573699393830 14017504824295259297561506587991793620424508855612758645598880197528834450726108345544282862262957804256676580775606 2 1580084811955228988663682862676342140927958673216011932037793404825413868295263210996360128680106478658154038586080 1982052592 1419 3120230129109050172269714766935451172323951922649113185785600540052119164670776013096613256128039937717040781184066,
  .ecpp 1487437417260769658972913045015566592713014262865605437918503693111959469273629666243503083660121037164768238788194139203461791319 591587168867778270752482079039555135834828086984177244708705049943096938376305228510930934965453822062430218500801790897031817808 867618598088578114581404807920415613125039357864220439387328415654805453121102454511986327873045608406695711833426808436822484181 2 1409426357978524816382031656418735883624617321356684059733099196938554982669762219418956034390133091636388112778529853536651394679 104586863878733 1420 1289711849443289686041675934594232593549980059019442707372070950613661199517800110215799163324713706507892843058094864591671695433,
  .ecpp 869196372245583086654367692547772112358804140976627327726309036199056872479631196027656475598390744823598593021355430555792506524758987711 274545759624079336516313035197652815895980695819191582481898577150789242001971053153784275810920548557944602528485202751859242746027581038 472762630497913919895664587647692581383588510871670164230035396833545118827857767445075009073410613979829266026108612019836997338938049929 1 48307509374357079526745816227846665330100070451508429798766219393477613668818895062729392114093684355012682430716369625214630620165156248 584358281 1421 678599894743272711945882571789350669024291514960609924997417780116388165215487118314592327170689353389142462310853713694969853570922713400,
  .ecpp 940307510200739423914091553301548425875651686317674943020041694311199156464256973643063951615540310731572466465321169664983558365326826934769438319851803153 914557738886320769177895427382876028742339010763508885446578473666145271735848194142565867360514004532320772515258879386481952087006738998747138588975824650 227603265685517625517376764704941484847508310258671455761803162620220103060056392879361036355092416246351842321566088959989165194041982524848813670364006041 2 285568196878870572810309992292901431668649366440057946842568072019161682186554697278903022501833656840123066960009023309299591627287746065721813617145711566 1081812511218195200 1422 747895286882344719634406477106181307931641985777644553746490609487623316257268460609002618228551003518267914645039430433037629431014387582191821578119156775,
  .small 4871,
  .pock 13633 192 71 9596 [(0, 6, 5), (2, 1, 2)],
  .pock 2917463 2917462 1 2214382 [(0, 1, 5), (297, 1, 2), (1425, 1, 2)],
  .pock 17504779 17504778 1 15582243 [(0, 1, 2), (2, 1, 3), (1426, 1, 2)],
  .pock 1575430111 1575430110 1 581300416 [(0, 1, 3), (2, 2, 2), (21, 1, 2), (1427, 1, 2)],
  .pock 283577419981 283577419980 1 276837692022 [(0, 2, 2), (2, 2, 2), (21, 1, 2), (1428, 1, 2)],
  .pock 954380374100895463 954380374100895462 1 303432534795279169 [(0, 1, 3), (2, 1, 2), (5, 1, 2), (504, 1, 2), (296, 1, 2), (1429, 1, 2)],
  .pock 4974201878402644126292111 4974201878402644126292110 1 3575577712476495395908501 [(0, 1, 7), (21, 1, 2), (297, 1, 2), (1424, 1, 2), (1430, 1, 2)],
  .ecpp 1969303071994227037553587900505398848961 1495421247093937478533710857069674579691 340513140731215973171277937877983436807 2 1382679040546827562386387039678384181315 395903326832128 1431 163513987628846790778794970990611120209,
  .ecpp 270482004932436053445840893237010315517372480152771536761 43398499425109440322649956720707687598605840003664835746 22204994028886685875139202538628998448578933248588208974 3 91335078026082768223411005697963816010275129513421950353 137349100186255620 1432 40845863402358432385713011837675175388455335642614290382,
  .ecpp 56599589197132586019395946338267387437210265356390958379786119122331 52510829593861610066029843797035054181728154804386504525998432793634 35007219729241073377353229198023369454485436536257669683998955195756 1 25930663670234012914909129893186586422080640411281747173619047524032 209254546199 1433 11730549958381178058986423930078409746280133784610749186043890110638,
  .ecpp 36435593974980143295501585909059916480956413997471327589733344840084080739145961 27229744181256698755806367354147323374729746256426104324040078277220056968607367 6007964795844418072037049599744910089501026171793627019448937238118677732689591 7 18130754920057825431128308313057020112097134297255358121221186895919512936369139 643743081740 1434 23197257359556123806881865366480042137669674011726060034303385783730995650856832,
  .ecpp 73491896449730900565397336085432214755215699346156671908976720003345449543532806936328165379 56486020369135142834011386025131534057286195679942874722095597243849530754404822090337129143 37657346912756761889340924016754356038190797119961916481397064829233020502936548060224752762 2 52775982552652643366353603424132248327168562016474917483066550165608096325820965056104089653 2017035772772 1435 61412705803452464904268915341531527020205086966785702042404657458278284089834640286021376169,
  .ecpp 2041520060460902419748919347999533295155299961520716810065147636851267767931501501514133192278328767532585003 475492998872198925321008693946908765789984510126777839010138594470467164305936189356873072275900132246618041 1995004038803533513593957823928900551156845987849514992056949883861468064362249253485252891220086021350547390 1 643301364354870118425373943094390919669931635954908037997824579553984263970981003405171037427460118184991019 27778845819515897 1436 790697172965210283430913689601095860028027863835322704969528343481057499401599777571271371285976513749877437,
  .ecpp 299575403571982030934226840516923180103063465735020592833393961280211381109274980043256609592828314127084221113136253575261473 154107763607917645531743948136254087140603904810617128190319478622399810775839518063800777254741952050022286436256133309414271 2880041214617753376420351918528331392714781295404554515748331988196080147468018694781648305551863324320117253125337681189023 1 117683933662624905217870450535188640263418454568167913389920762000926601363586981377276618958851226215927652220167751900792473 146741346986494264 1437 23657270008494789159384404092543330412791962944878404263878605645189095254802345787021208021888283786006647275587231349621626,
  .ecpp 23421618749580626096014781072398914752725448649263762370068417358229558747447028033130316272003427210174699833879546217074656737282563539 15352863671517244021036533496302823075990684848243141681410581240006931448967576136451254142377016910482681899403205389277827928536820770 10235242447678162680691022330868548717327123232162094454273720826671287632645050757634169428251344606988454599602136926185218619024547180 1 12468966951407834785158854912065806167153862066812012233227947850224331688816880996192626971863728471391629851233550641952978567807683048 78182716172 1438 3700022062649600869571954938942140332340349963399070331118076224244639394491550801008095180016672819593629003270402899608808491686571597,
  .ecpp 629330947180806283873298596677874099330683962201222102521109760739234395752760244493459979245886993258740375493377258526384862476389524559206892818729 459602092617506147789904920973364997678814905636978274955197342170445986864844495359558038351726747276060463310401921584210221454532393346615709348727 96624412684735337235503748422951965342315283024244815796428307867219192658976248741885365819188833764460183709142194880678526810891754044674841959575 2 86020914083958204897697552130922235066809223509241253684887213647967888380191284893036863556655444646272981701123935189816709923540183453998360037193 26869660628904 1439 318199054455334119912540192305990623563464609979679205380774380518644403298090919266213233656768220619382802760154385337914945780606386527426720334565,
  .ecpp 20186140038830994083529886042462564634030915947887182817853597312737914258093827313657704986991194664506029834361965358230636492368454659432129464249201145897 5568693764109867329442762189526331017749316564775011878751175005371056439688362041800311126364651791739199192317121476671939607000641678385902226963694855659 11833599200755893070299245284266915181154083233287645323219384246990883379596597701448468758885107750961987362936416469496253192545987374808964268462582470231 1 18180376804236956722390960340200626086853897402353539222946224986304252865823144663197625280743388191322476626650989768121242461389384768497114748939844631383 32075556 1440 12672340380509090864193101104098949984982148101130478721672944376366876434004926457631538608334576267642734432964455409436017357741979776185406952308667772798,
  .ecpp 172922879744854504854530929401935714967660957193083425162944668814383026720576967838588212962501303548383105406558216804817295675395219767318612636778012988769589665993723 129798637986185185354086863367538084714917080851968288806851649440280488894234881401837551334557450896291415896782762855515142551988898763530619474974674754941867781953877 86532425324123456902724575578358723143278053901312192537901099626853659262823254267891700889704967264194277264521841903676761701325932509020412983316449836627911854635918 1 72578512381404410082503265833801309893427929914761267048628623563319729955930366831205428804061386112697523951122423263328245550738122083677062010677704292362138474387904 8566416333792 1441 111880512924037168947299325255973497212398934588870581016662584879371007085996938175504845877059932093325845227788467159838160343583551326057445510909294717869735941571668,
  .ecpp 4281690792998357333082252274196879100542623969060058788850639524207035759680746385360158674767932567078384602651006451581401008440917574389551848532193129183116548825066550277838851 2566227677966285725775081130384233795769596825815178956881904121216285513882029949156969086720019499232287806234367788993289197791733886858992090144536961225014805700075992660113340 3138048716310309594877471511655115564027272540230138900871482588879868929148268761224698949402657188514320071706580676522659801341461782702512009607089017211048720075072845199355177 1 1809816577693480846056812056289910935124190769391850386383224849554172836381216784709703512893794218235739774690286658402996867007772127621026380040661456177348815296952070468700707 24760695631 1442 2632486025262258537444840845631371117450415920777504876887864369056901557457155865234895315733236543931486717018074827585309654391369795956560005886482672396111052137093000326255504,
  .ecpp 349972586756775544548012084587362334287402747505966666386727332420855067198021733011026994500964490665063674022841317036788307443364488342855064646233899326438623163239473820027424886901664077 315387701224805500266745931578972293034045256580870915543037600284642627634355582287764845316097551711281296654154393156976530619912302396290135534753421256791074772156454386994859674074231206 187201877128556970656986519047054834520458510437183443132898578765620125380459621043001797420820408504999279523644979518109835864306744299816804282181962124762350920715623302641529640831198890 1 219664941341055174413964847465043582356348737860946744865036398556464374468865423280010902699488905957686614774135752238847306625269457705766820802516850046369089506601084197029787650395203446 81737006168 1443 283598910398479965465728974143466177524250701589268747432292596312991343994568283759395074203701874015765091082064129231080052226693286696061812808900951182831499028830390020708514089861199361,
  .ecpp 63342186030336164109264457742582784625442068249546408996938695257273554923038224755684300838944407316082525246747349205200816514610874820953049252660065665519977165120950118717546504971915198497693283391 4546957954215464386412773179727538997534969285586425602101332805370252758940774162118571678227655442550063966943350981508667474344515763511263717130249100698355467831374951625779831917824309909529092411 42333199129784221839681094086256110196977212749252122475452451510819031182736354341781434778043861170594473594651420982107387051811365170036913764161184358432317904920066480492821383940485179077033525715 1 42115223006243226555564118687387672532710217297059034507938445335452507041522904090643815858049960657042120669479542804369638753397539948794285278782892555511248033410726626978590719679736140350302519518 180991850297 1444 52987044130561790143531711819427336771540862227120457746477700125754127541143937626746953995967285617971898061562554075338189628832303488389869473965293867936658359980841113515362761174797404114774156108,
  .ecpp 422242128654364797387267941307934236731354717258890134739641270442878055883027307394419496456316553868837061421305537181260659637339533347623836933172554691449834791674895956150079415751085090378114043176472252020478123619 151091555123304037820860543047455270921210696153546636012476567789340277448634637694138649325326770602470628868788212058858340299282278150236624431572628076040222983798276703078876491833530649033855170742219655083245690219 60708030612950451298724743627295615651162689118432136436755000238161017970503747794045033614996842847015151351282437018057567186596526417774220264372652537570352381172736952055142183861012501919102213264135456104168212419 2 60112263844989343124844208283171197220649364707111532721363474886930978013789329714997125600982358104597761175472372286067096041016401776251743730919523556966435612214214389546971460134854625007384077246448884254208368156 6666049202219551356 1445 280509711101937587270980023228597070829152729067965756875572935380445557651458343067688247210557058285007487308464294771396642360510904421066455168296357319254073830030531243261481734758195952304743224477794021272212001929,
  .ecpp 38755820322024520553132636220934762057176974337165951483317015717613906981625446883663130800927116367996043470909000991780347099005776240531604584830573482202944346046870239614687927057249577493075630846183026073257171493770492536193 10457919769435188085765949456442713570984262916378113892323639161895816169644961857496400374853348861205281571515127251750252391795209461730750443525710304721429426711060223388090393015448298688607709910874784813418601831652355128812 32809160060973139092599057118251650418774158169029376917093769919673148767513605827439687450520310152800883361616085495687066327200657134841570018904189191282915848505286975335185546715131917454455560504705207257783848883615231776670 2 4245021442019357146423589555773787837885591767160401480290775973184087946768708696864449406964311778714062244798441105575406082534831319314532867495976013213700415561623600101838062846693987911465851281885617495358611733186857244631 91785773356 1446 17577602727212643942646553755371431618541233062631069459655913533539408405140179570373586141656489811908158707951006944073137291184946448188497096330893490357707148474414867570442747258859918258008279845854084821287382941652335975936,
  .ecpp 24067593584496256954497787251254416259969755310806373176136451746877003328192012142923020683190750529886062946393189391356580658078125071332219556404823598412370958725028284987704620322774985208274930839561293011935908399639190016702467928887051300853 15068829604037472486401964611160534801191650691697257191605873394093432705629183343681629910911328704459394935235507884571975816231438131227956883478625196420087340593705563765908203271147984537072056742656243613951393454386020500718634206460579858193 12069241610551210997036690397795907648265615818660885196762347276498909164774907077267832986818188095983838931516280715643774202282542484526535992503225729089326134549931323358642730920605650980004432043687893814623221805968297328724022965651756043973 1 4026611271935670990030246679265964179052724145494892868357154241339940228927224914516684984721669226106335811198229391009675713056240315346052245694219186880377897360246896886922678094147763332843814851760906841910547794598714029679763598480537466090 621005913034922898 1447 8050759141338976287475728583781274763504583539854341556107076018907152124967714527042017614658227155076232040825005770128030401426545342102808837930596251801683498891668213844509001198444448986992010663104332583909055907462393034799716613236862238316,
  .ecpp 10096632478563150175336854112436915056879632084827390307131752486101605956730849927631947934720542006444301334824330042497601317591098148398705027647841402624627727699478264761670861485209933175164374238799373720078473116422099320754928739875476054045938401789 1092399466796226207204377558327759307560918186221562152386281863459159339954345344148127683788973683090452016090104627177783730821400181195803304182634153394368121756334793339477966448347994803040191879186709861189497528233559511581259159753235829440377978120 7459354630239584255027487780509782909627033514032634973012022899707176864456796847853383745673010459689835567276289779783590032274998886396338887886983704012663899637208705400765885289038618652136377411990722387511980429770439221557458599752474588990877586606 3 1007049551435082394013207232713082538329218986472160248151523152191233305685229023058924105602570765783949084979514025257727469978767927126456798108937003295228510064556146087905302989518452702172428936339731004207378193885657046319824283613744361722947491267 419511508 1448 3662249476659923741012581588226545802105053886970703008368639110786861799691176768606509339115107589885592461455077583185435253638549511884777121679081156165185714620204821754055132140831866483755586149330561516691058707348062704199344356449627909388203020011
]

private def certC29 : List Cert := [
  .pock 10321 240 43 7522 [(0, 4, 7), (2, 1, 2), (21, 1, 2)],
  .pock 3867163 3354 1153 2493178 [(0, 1, 2), (2, 1, 2), (18, 1, 2), (3, 1, 2)],
  .pock 14879 14878 1 6249 [(0, 1, 7), (3, 1, 2), (473, 1, 2)],
  .pock 82301 82300 1 21759 [(0, 2, 2), (21, 2, 2), (48, 1, 2)],
  .pock 4816351 3150 1529 1991902 [(0, 1, 3), (2, 2, 2), (21, 2, 2), (5, 1, 2)],
  .pock 7927810073021 7927810073020 1 6803274907259 [(0, 2, 2), (21, 1, 2), (1453, 1, 2), (1454, 1, 2)],
  .pock 471831544305917837 471831544305917836 1 468436396482255256 [(0, 2, 2), (1452, 1, 2), (1455, 1, 2)],
  .pock 102180371460871543856040137 102180371460871543856040136 1 92636081649962940787883126 [(0, 3, 3), (5, 1, 2), (1451, 1, 2), (1456, 1, 2)],
  .ecpp 377664992581909809401610131328868440497233769 231175734477836363560734750554630562298341688 84686476373762917719859369780392684099449607 3 359117014804511911694345662562017758767532066 3696062043839124337 1457 184525570320161848468968881341577053491478453,
  .pock 33958333944070907636369966257359028231128426046444489 33958333944070907636369966257359028231128426046444488 1 14675193244185443711748025395342283435983614047110074 [(0, 3, 7), (2, 2, 2), (23, 2, 2), (1450, 1, 2), (1458, 1, 2)],
  .ecpp 356102433878636833802732775216631270956132514749270868991672723 210835212676479436269887583832899951450872438351881321840431670 21855997158107346245680797483056210648537453984830591563063539 2 351203273176311980590732620297302838912194744717361147152188601 10486451852 1459 289614244583526606616669209284990681319845563266578733620120327,
  .ecpp 5670878765096846128602577242526216372139570709458928395084970254032759374661 4701800864307315838054601160863517961671785080224327999029992283884582324261 5024826831237159268237259854751084098494380289969194797714984940600641341061 1 3491005514538988828503158675037673818880896713908247834864182533524877084014 15924852586179 1460 2724882966630356295486661780221255564185042383405259486843517311796111983302,
  .ecpp 6451769336764449397176360345822814682851970306604164973162773192204148168443380493341322383036861 0 10 3 3944699620408140824682760200850146978949466513134012736036641122698355543038204028514853929846190 1137701863152820791475 1461 1936220052856813489382969897067824776870278451206753696192184891971626315856780883341154090463030,
  .ecpp 9472384511928176373743977437971523352328337172631324710199205231344546908196946995528870309817246658703 651851326864383377664406197634429227358716926189584602602490183587906394560397982786404911200595215168 5330299260190670050129346471438605208638502144842390245408035689074536951266975607797639807274399603461 2 1268121048158081508004706444745379092443830863416527112018949858880186042038940001854143011661765332055 1468184 1462 3470227424556053093304408975576629746516142983998632831349853790223729571400421587393897469768071070491,
  .ecpp 26518481023379656563785235811848354651065021778653314461095025864670924690755214493128947903100188988302186945176510521 25271621677392776760471907817175080369656417813863566399474987668677097152629240684805697377917705290078756912807726866 26214339493935756860749242454860461471090266629746266829579754382273164308083144729801426686128704864097762356197600558 2 19900581193174883056590611372062140303411067988583637131398180430171403498909447033265293946227852634150966208839219467 2799557069287680 1463 5966466080398153639636875060077947161718651619334190805239922177407297706609347778771676695908055729458561710683035721,
  .ecpp 4051688550826580494245621488207478774460605678692841779835317844993502916688374361566232699323237965407947780076071104134255851720398213 0 1 3 817349882225745478857843944186627615123660616288748799455429972061749043573380038811858063289096657851165894779964003174430857714835978 152787354119357916 1464 3383020126219439737327861052023452544776756452476954671726638741862109974633071809286164207656244115762482362189126625371343692607403288,
  .ecpp 2052515899607537189658062510288301319220088186299643356872038447009109785199307642979819649341139430808405574273388032595598325014253920781462391773109 1492459071838237852635802975751576057929450116779809436611999181054791868471898267558072421460343248463617941187669431687244359728651013864689728113136 1305773462581804740295049797572667637499237426939864796525319425736685896229428475750823345500077854348688730159096564717793037966783378225765506893145 1 335529838569995456865665178145549381736648167982294175371804771164864244540154078628500265039527869351738272021766305892887411088119347001629729255940 506582841662103 1465 1429443399125952188206256288104448372822607729986530738541688000189518852800465089875639246354668321256515825610059437173276375257948390499954835668781,
  .ecpp 7847582165915527354846124353321499051401465126389226243813722864639702017437365088576896801246310196901504042028738212058275257837777204544768545083687713121285729 2202769919673769036966578436032883129958456773816482525540699778360547788412453333894973848343705655079012735323224442410776802627671835277636665691921703180750132 6700234723726197594541801859569588120906614600137139179569615095333499870566545614981247099726677234653677851567975102979368040310299359881603473850406277534690574 1 7062619380789938818539048177273777307916486885393520811470871791156929300888730350816959198690492388082378880600895866921222552977235710576070889524418207779868161 3823396528824 1466 1729422675940862531831577329841611228873340279901647687574868415346453544558507997821962070724588050598064579897679486438527902404062203302606449771650134333926366,
  .ecpp 1114420805618554202871236826389519945457587572220701678284064254214164865101860358260782385152445414116433943159773350393473465480993117497001165760420372088983810842981501244058081 789097042636412594397714098407886730071770427065912643625290907053114658598444501347424073155606663423452033553293157505783636139696959717044793220177122028966903862917960150817902 526064695090941729598476065605257820047846951377275095750193938035409772398963000898282715437071108948968022368862105003855757426464639811363195480118081352644602575278640100545268 7 921993515519025474691680066010805296502665202920873145212074316473331610596547220492368421169412225490513203286973797932006981665428882626365628348071229045064378555687788375775795 142008172970628825 1467 8449213513490044126566343591724564952636324873368346485857495096517984648821517849841206604453099864529908288074016521255337843983831098125428407354635278060764729082233883132860,
  .ecpp 2308726637846263226666892522205119849165411394380899914972565086363163710228817372582772434020887872067114677785512314618848620123172884391839113724144830438562322702044959290479159559207 2045083762710762986815933043774489288985024356967523857505980667308069450623868763752561316364605588419038978545981220930316258180258663665029820123073029414779544751909412247731709821401 1781440887575262746964973565343858728804637319554147800039396248252975191018920154922350198708323304770963279306450127241783896237344442938220526522001228390996766801773865204984260083595 1 1022878875352454805751694096544049806276049661768688068167570945901843944402742677570254781942029640464612018111831150123940092126625655567296447117233615195267377636610388708788850263149 2071683 1468 984875977755536267838718729880946453497877982812898302594913547076391096149028303101427021732716705310671659636184309013165489038566745694506111947634094084951279843342664930629299015858,
  .ecpp 348131870329806360538504739572866171436736937953256578809317681434284169448516093893622690590847161788007176614272921989738124489047940478889755687282214075794967526181103150873759172802788272758751873 43440970288677385052688668622364855412546489074300015918135159563525216055243008367780271430053792280789599871681142054235239763463961589826861159534767700162459747643561273783930323551207690588144176 28759277518989163329460648883594127562909317596581193457344638066989330367971329928060007903230253673296274034179499517538091048530558473126285302688487641943209983418169862321848020903096211040896629 1 226432870328150429087377395631011361702566683961785723303124105725921088879247686066441020677024619854208173203341140225155317694397574223040817218951113280254003982283022423641034863394459245844463410 150789558461788 1469 115179617609974461457551999600057799780257889192049244517553073500709768994173331486872094676858003633901383934427390970155852333803650016214937799803528297625262809566911562018262075198928191011236982,
  .ecpp 59288416551943338727574080408572281287377451615227988184724603969919549034666922046325034891393072356252090591628758887874047726310519960003842884287249890786794920772590729188828460538228527343484192489948363789 0 6 2 54931377798601342092567357920424512008897986204101333204002665506772554715459514608409373196660948944387783763133548619452419069221282845480378733671733914062594382079317778681364085312689131743644038903271072621 170304478288 1470 32330254022961015709494597352278015752256337746915559970464460520301383743606142627225835629283384998679263601488700905855780786468031024523611992896238573741746011669345431474788450068931465529257510606730316393,
  .pock 14009 136 103 3243 [(0, 3, 3), (25, 1, 2)],
  .pock 28019 28018 1 23349 [(0, 1, 2), (1472, 1, 2)],
  .pock 68113 1584 43 54733 [(0, 4, 5), (2, 2, 2), (23, 1, 2)],
  .pock 3309013 2268 1459 25937 [(0, 2, 2), (2, 4, 2), (5, 1, 2)],
  .pock 1740540839 1740540838 1 733024069 [(0, 1, 7), (436, 1, 2), (1475, 1, 2)],
  .pock 711320749000843 711320749000842 1 400101948353866 [(0, 1, 2), (2, 1, 2), (1474, 1, 2), (1476, 1, 2)],
  .ecpp 138023893904990719576590751 0 1 1 89274110892537928671691966 194038897500 1477 20299371850540835563618245,
  .pock 5406473493686861090599461760672063 5406473493686861090599461760672062 1 1420851317754967043681044849070185 [(0, 1, 3), (2, 1, 2), (323, 1, 2), (1473, 1, 2), (1478, 1, 2)],
  .ecpp 7416161795580809177863863800236333722896990106878587 1516197811681871132160017860845881453098477660451301 2021597082242494842880023814461175270797970213935068 1 7151373410932293584245532863299425987801671165367411 1371718885562032450 1479 5387407619942855888033973716243942307059933332949001,
  .ecpp 398493690948608673038330494668668755723453208931406320759378562146011 328938854685629210110057669259203368946803946407656698229017868366395 172922678948433164787856562566491988113436455922604717132438116391186 2 313849201026151171387326967464863514197738512810961380211801341424874 53733144169813783 1480 215457783589243343829293821347571465173557866154590685625638300272044,
  .ecpp 8234586308429466885620184930952926135135104352863841764171057000299328193975265577 7310296008503710398458735601968414017926062027542390137580428153326954621182123488 6386005708577953911297286272983901900717019702220938510989799306354581048388981399 3 4764103962038287432668737415811892183446709335873537009292243089192925282160139431 20664282761484 1481 5162242916431522149509465530187548293462188422193585884008643993716224796957460276,
  .ecpp 60798001258878933888659814941196219829556942224750498924565870751415941130839461171104546937 48658429896916556155538411397586901577955284792893673720044731351129066778915655973020953429 36518858534954178422417007853977583326353627361036848515523591950842192426991850774937359921 1 11195421781812951942213230861993092557827142960087053984725305798537830966236975700539895355 7383249016 1482 7904429173961144814114336056818079223121199621018745199453747374141876320353344531342856478,
  .ecpp 46134910222398829037513070946446360452470594532474312207298322560386184881921593749503725992010222289129967807412291 35465960408370970973364047232548809874849180212170996098640832407024636764994535263809581413826135411225553869255638 1153036988762465593638992030285386047328312417087015924222787315646664138071119935575715893091291592504104018261893 3 31931683198224029678334656388829101419248181293943316724564428324549103204054183802465800512713310178893864147010944 758822811065047824493400 1483 29264970202921240356556245152163041025087214989147321393405939685071248053815191674167350955897459291049737147077502,
  .ecpp 569768134367016966687498504828303579963676110110682747715370264827323137220923223839143865406876138073565891693639764457363363 226412540634702924293562042738806801673525928838764714292679544813591332951918180127013543377395599475173891584140634421823156 301883387512937232391416056985075735564701238451686285723572726418121777269224240169351391169860799300231855445520845895764208 4 10392889274875806851272770522406824519852779143502357718825486889106609291229371912933706969893098826969589042035090117064098 12350043202 1484 31265088768931967746626445704436425424868424953238097526824698663671241273367484339468542260252822945923298899683911922514659,
  .ecpp 156410106357415765181511549351532617250657525441260676386554249423716247195643246794477709398585019031852527608040960327393976555943723882071 150129946204018724890744469795640285623339069259909599993029475158526913830099909259055607925664373180360258780405632737775748553351535999481 143849786050621684599977390239747953996020613078558523599504700893337580464556571723633506452743727328867989952770305148157520550759348116891 7 97588177332270084912465850520349347370802507240611440207381458822290608039175147684741941249067678775536474205689922910177435781978559426447 274515363220829 1485 106557770484714434131483512113717579784216859805284538949350334614825358607092979036554235810437836284481547857753339778593238707383089224461,
  .ecpp 17159439948259368766533269056257940373335135801109826285016093595777062046959901466095848876341074303991375638705999928319880372356519508479543967 17055628169220545224324340400375235868890237056020694590246228158183742297991236362018487114513736604933855792823693757119902085900490728317368318 11370418779480363482882893600250157245926824704013796393497485438789161531994157574678991409675824403289237195215795838079934723933660485544912212 3 3988043682322782160236971178829625858312089701090776197021400327499123297972407161244199914981040654510411542519888785682584796387156892712978786 109708 1486 396643942619218871228767690453603793325617208970761069951096520424851109393081886727821023112545084037111436483821144051315893625797338756761138,
  .ecpp 3147395199959701081263011293591991584489863943099440030839080022395926081317225758627271426633157848096669710292327618361995063202541779674002798585676051 564614818321051058586350455745245655168681147395818084157178780598679551892991488109497240470783432763948409664467525216538778041755140821537998978509297 2474673345520501426566241166224824826439030060330172076664172535329737088806811497824512444735960853907078746637863429052355894162864613663693865042790232 1 2279999599709012371105541885311696286752409438540956833533503588760712266253378137293163781956083004361552904927054766592203055940758052087289565243298979 183420625 1487 3038914590636095642956058167328768916477842590224717595242927585933620542397186604832125250348033591852617547280540041909790194927931349486802595191064918,
  .ecpp 29636951834039942770491269662010574496624513071536811167075986228638195199926621633623215257499099566967711072653379807846351177918604679002103251692371508381108043 18145072551453026186015063058373821120382354941757231326781216058349915428526503040993805259693326265490435350604110086436541537501186538164553011240227454110882460 24193430068604034914686750744498428160509806589009641769041621411133220571368670721325073679591101687320580467472146781915388716668248717552737348320303272147843280 1 9637009209423913551088450225667496062042580646521845124935305319686468578802228652890366442079505828366354176007442864438983737808317846123083243880198405777945291 9416342706 1488 23222309054689553046101426568462610361748304121792848522021826890241218845908217114903553221529285883754113446310348254674096276491930399320738669663279867378837566,
  .ecpp 9680197188342038994784757228460299265493463582229536323532209645150002787622888555862963083912672762773242906283035181341486500515649193491688360204890190767989916249361185287 3295745682762789115970905936692836568690079649664114785801283338568556222984693543219054945507088741172335151323448550119478496503136366317839231063104634269203634958170097613 6591491365525578231941811873385673137380159299328229571602566677137112445969387086438109891014177482344670302646897100238956993006272732635678462126209268538407269916340195226 2 6335712484160205895625442683001617495007525248715981712082706991321545093651160991337180867228428792853942938721383129940895781611016167310369641535353824509305290636376352010 326625937868 1489 9324081412064082749677381197321306168655348143979067233102970774145023402266504405666452507892510533292217652269539239358138993995533074328504258382483591640713225676421964144,
  .ecpp 6963043279151935385260634152489320944063572302406363313807306655433558205159444721340676247903232264078005633069442343500128939812927123202095246385879529878815550360748271356122311 900449788274258550208155470269642715749403371380092354108663326168959925030248836041592370894017951150558542461911414327103652619626680948440283537852051959264295396948959600179543 1881084585562561439217847477095225692142691632304976547904659970310626915088012994413872314871006350676604653799105819026440732287282136692022907714683065850294861732179054348797097 1 415649784775385121894625386894371646152809367921844318283539185231269666965064302337733457551238215506690263815119245309700887170954676544338091579506431215903366219441835123062488 719308 1490 3003876148121847178712141294408964860877070150075922602755553650081825255664892923967625685161081121039309854035905989745719601857424324031936351783157614999391863962374588983498371,
  .small 349,
  .pock 11177 11176 1 5749 [(0, 3, 3), (23, 1, 2), (604, 1, 2)],
  .pock 1676551 1676550 1 1265469 [(0, 1, 3), (2, 1, 3), (21, 2, 2), (1493, 1, 2)],
  .small 1987,
  .pock 771439997553221 9070535780 85049 460837784156775 [(0, 2, 2), (21, 1, 2), (6, 1, 2), (97, 1, 2), (22, 1, 2), (1495, 1, 2)],
  .pock 902764232537819454098159 902764232537819454098158 1 674710659523501469068524 [(0, 1, 13), (1492, 1, 2), (1494, 1, 2), (1496, 1, 2)],
  .ecpp 453704552161104236125754441935678277666527 169794595557674752670762923887132935109685 264431247758817913822426763236648049295299 1 243614196369526377018940422220643296411031 502572582971819517 1497 17171137324778450801934614887773877995896,
  .ecpp 2648144209630045623346948005605937796132751464455109 1124025298072938172359272830875362305361340929519702 2381415133973932770928013109702462339192705060844639 1 1535745244952910807058834730014507447563089451332461 5836715098 1498 1580341355509329264451914552817790880350006186181241
]

private def certC30 : List Cert := [
  .ecpp 5072027834953276994369307967385665624513649066163117443580985349 1 0 3 4883241209841204807580808106952460965444372447290229382710442898 1915314058996 1499 3930713368909191314377415038237382270392789412912307854715044212,
  .ecpp 973710805197838370309186729474884450283932850044773870307817748626278681577 134939111277217261309803807174478967405956102312193004270424273129176024279 89959407518144840873202538116319311603970734874795336180282848752784016186 1 45218394806202807867782380275245575134121535286468486405105165779370826195 191976628852 1500 763366712983674114324152793356338140256045667925522325184226052462653427358,
  .ecpp 12599334500375074071164682649006468797229269963109043465630374437435707755812951341839 3032999517834867126464720035314721198725222098806797954478307411709970553851868087053 6221777845348269441364707573211970398226571386907546458195663086951882954505562505315 1 8338131985059146583800268275535571824892812087420961794190892716174454085798597379508 12939503632 1501 9197265250502238959723777738446587574844788590212812129404501705052694715359015679077,
  .ecpp 6896621627638339124621896829597147873944957215112706055294381781847145420886292871261928969050891475393 4638470444292786077531497644951572738499348746733660587720220807458373982364621448685346502684688000504 6266072644124834758942463043709045296404552868961927218674893649065052713367014333935249716881104701156 3 1657358759194954457010169906340400317234723676052459324356417159393954723880785604305865743278938566777 547379834024807512 1502 1487954430782419211829850555071229982031934154373523042519774498507491178661720320968097738622374055448,
  .ecpp 7965757981544042898405982066191152448237101106462566108759785387169427211411632467479259284894061346017969625041 2594982637179787580959993036674897579041015093965638219559093185140097852324449995512891419758822910255814231569 5189965274359575161919986073349795158082030187931276439118186370280195704648899991025782839517645820511628463138 2 4560986258401810631638581301702400628829661760413012406897792102025389853305289293554207481147821066790378615150 1155023200 1503 7199716809402580059964161788216056910487531464402356984318952908785321542977891819049974243756336840423488089950,
  .ecpp 92791142230442108933710177933397809676941055281902917677188572732001498935996637253507833967145968321888161950867098365267301 13414978490100921699370603454740532181410911544978258261993004915768026423321003639073578481879131994632164791618211523021906 48817018730281931910397530584119979467528233820605316908386864131691201543093550603267382631554165433472273705779981485784975 2 22799074943922277244519361078551219604641651163701935757848692196405439594011025826532502341979298387267925915246592066754124 11648752378045 1504 69099040060781024908937389463548979483616131058486773410073285409455648895369960810089693338431410865449711411384998382825436,
  .ecpp 146009892871389455700963077312265893387739890545388436709095867565072761150360783162378126900035103434919224134398488960677011057943485509 9577797627203981859014498659944169043279733926702192579368543505643074870186361471452692984313412824290193448245093662554658265204647500 12770396836271975812019331546592225391039645235602923439158058007524099826915148628603590645751217099053591264326791550072877686939530000 3 23050377146881309558988793002155574173932600832000075682598773721031513460062638075017501388019938943468934720293354312110031867130515974 1573532660141 1505 102231966407325641579374187450757942045485179313441151680260676860671777065399570788699711607105303082625073196208355959289308750937131615,
  .small 9029,
  .pock 52009 264 197 1811 [(0, 3, 7), (2, 1, 3), (23, 1, 3)],
  .small 839,
  .pock 118423 2754 43 62622 [(0, 1, 3), (2, 4, 3), (25, 1, 2)],
  .pock 35251 750 47 7202 [(0, 1, 2), (2, 1, 3), (21, 3, 2)],
  .pock 423013 423012 1 11636 [(0, 2, 2), (2, 1, 3), (1511, 1, 2)],
  .pock 9306287 9306286 1 5634580 [(0, 1, 5), (23, 1, 3), (1512, 1, 2)],
  .pock 389479 834 467 37551 [(0, 1, 3), (2, 1, 2), (7, 1, 2)],
  .pock 71664137 71664136 1 12779434 [(0, 3, 3), (75, 1, 3), (1514, 1, 2)],
  .pock 1900532913241 1900532913240 1 25048082139 [(0, 3, 11), (2, 1, 2), (21, 1, 2), (18, 1, 2), (25, 1, 3), (1515, 1, 2)],
  .pock 19005329132411 19005329132410 1 15309184457520 [(0, 1, 2), (21, 1, 2), (1516, 1, 2)],
  .pock 125672179226851609888630867 125672179226851609888630866 1 117751625453121182144722589 [(0, 1, 2), (2, 1, 2), (1510, 1, 2), (1513, 1, 2), (1517, 1, 2)],
  .ecpp 108420353310192731783268028142937272530159 66782110016667879317337635145556909981468 80661524447842830139314432811350364164365 2 29041354056243512004205037080472768578739 862723587489340 1518 101744737187720196509536199086290325877601,
  .pock 545788058563510211796971253671546229916820407 545788058563510211796971253671546229916820406 1 257454113983152765372294847923787263564744708 [(0, 1, 3), (2, 1, 2), (1509, 1, 2), (1519, 1, 2)],
  .pock 1788947553362575103827378627088057217221150989022087604461 1788947553362575103827378627088057217221150989022087604460 1 750181019647732746967591729857689796403863732475604904306 [(0, 2, 2), (21, 1, 2), (1492, 1, 2), (1507, 1, 2), (1508, 1, 2), (1520, 1, 2)],
  .ecpp 72033370356547167275826839737692941348830230602759107634258009112025747 18991637416333131503914436898835243445253865072419968854229486324035773 25322183221777508671885915865113657927005153429893291805639315098714364 2 17891929652578517621297558090529314506577583581428449706022549675903911 40265780973372 1521 54430007813755049273343637016353120946029940185720023933511939446719489,
  .ecpp 140376089372865533472126508593373263539761076848746624523759931810033020343857021 8715123694756529387179700150914381627021551664010968839197353783902545351303344 105204224508252394830990605930134684529202786784512374801436426251892074030975806 1 16272004638029148807294405227151347490900875028019178767442107361597971459897321 1948764700 1522 130597817403611363066669757784027177264608041459453866588083692477034528810006576,
  .ecpp 442065079552243765901159382090412631602605616648871681306510289545207115724821539006888147 50874057367759509625774231452568110141838071900302537225116726246308582423374764088578771 215187103007760601468085435966895024056652634750027276735659064843480481806106865120401077 8 369291825180816320108091151402627667024613455036568734689068946541867169888866460036365696 3149147989 1523 68339450399568208436175906521852003751542137005652942195560082016922684605520677975913927,
  .ecpp 103590088823563410331316383172118340137004942318157333582392630453005741301244258750655369405197891 101476005378184565222514008005340414828086474107582694121527474729475011886933151429213423090806082 31711251680682676632035627501668879633777023158619591912977335852960941214666609821629194715876885 4 88089306125301718797531515674572165614184971808745339133550957315986159185974630576925157706653625 234332214 1524 18416770546663046217187015189696490249448852807422580472771979668872730087067639975521295424692330,
  .ecpp 4092507328927399888030106760920615676488152899100172043783921694106776301442667214945410937938915006913926291 2564250228578223673794400758432179319296498777277859593115677324105769523050582283923086485401655176852683484 3073669262027949078539636092594991438360383484551963743338425447439438449181277260930527969580741786873097753 1 3642861541246177553924934167481568718192665030263730374476133394520340782169101936936211357761245150336643449 39506746016 1525 194186286527208879590093559998817576903380752500877339656992981544088589180213525928300020694179241344334821,
  .ecpp 169467798255636117345006891413281876002550046034262368609934641688903409509427241271161847551088202094786433555828801 92991940053660286665249004341222067220037669327206285830455641973546259568902911828611487150842220211087291642589165 38537524320597063966145940294711936354225682780350473785612165269107922466216692234142629084724556097239016035148901 1 163732180811850492036705236346510945459108848472489664660048030093458936087301870173190144568448115903031181572217168 41409284 1526 60190206799150699762930774316741493580473683274926065486640502032505598546033164984428026604468854439503403882023181,
  .ecpp 247966073652796822464245967353090049580010283263497631721055408441766148740457393878054443434772958533074773320012739742205871 190473025826677634847415138508938026082979744479082887705173706073224317807079714758794401063948511106880279651193742490370193 162969781914425233892122062958922595239096085904399236451839668650680528551946497974558148612249345061180450390269329796639780 1 125060240255451450808873468688847794765537546133157305449928174776922740507009853038088263532646401790704900919867698346549443 1463204669 1527 33949437675779995612060846601540138585898151212774566657050904441126255228557734177799423457781969772422174596721049053927029,
  .ecpp 24494765638867511151916549745777100298497746540040085841082376850207163750579175454139937240543282326005200455342074221839890907338271247468609 9349039890416031992715180250505964799498134607211241016818187336476420450596595953875604765472317325127106817864809908973440576399763955865441 15705637346625580865087429515646094132989842489057193236204618648909873903626030389215408659311330615087724540582821286196775909229230957584198 1 2268213935500404648609613634641237687496377513552383888732963209543518757772342728211839761773135913007620363612248223940221476892225397362061 98782729742154924 1528 8365329465506311535734004727962910566789760577011666132319312624230997140283296694647814377785553998492046845151722768404265889803753091988945,
  .small 7561,
  .pock 75611 75610 1 64020 [(0, 1, 2), (21, 1, 2), (1530, 1, 2)],
  .pock 274093 1092 251 211264 [(0, 2, 2), (2, 1, 2), (5, 1, 2), (18, 1, 2)],
  .pock 27715433784837743023 50111710000014 553073 6234762665393406575 [(0, 1, 3), (2, 1, 3), (18, 1, 2), (61, 1, 2), (1531, 1, 2), (1532, 1, 2)],
  .ecpp 243084550250226707021685042514237 0 9 1 78166977945301059807632129321459 8770728689919 1533 110743692664143852033962745575839,
  .ecpp 191197284784923407884159671024241183608063401 85470393248095634282244773771137277071563724 170940786496191268564489547542274554143127448 2 74834323988056145479109137385489349206288618 786546428344 1534 160706563568081435569076663487325402957313412,
  .ecpp 205705791307413385206974292121790422589293844960615573844001 62437103419367736381556743956584928452098971587635682085380 154235955085440512975948610382869384383599304101889467169106 6 80575853586263186976089802187579613658472744887160280249492 1075882387863460 1535 86035148588920409046342632629021765034157858022228439190470,
  .ecpp 22660667396364430652113183409312426050685752086250923188008873036340508281 1 0 2 4634924588689374637357946136203050569062786106465815565501951504131241632 110160570844112 1536 20813778850697029102662108585831453732116845896974298737187840694832163104,
  .ecpp 153192072307965823075049121119460690732730429078079421226609460836217707834409911558357 3 0 1 153192072307965823075049121119460690732730429078079421226609460836217707834409911558355 6760263042056 1537 82801931039341577973298734071925619866850355585536989695521581637549620838280798207375,
  .ecpp 83679747109055969704392324370079183339348085869491536744062179967075635736592759968074760521608600053 22510341327582307639778052169728903120526385672494799358051814494067130081188695663926543766046757906 42900143254740194994649476236512329860133619071493711820055269651736631966323383765309282684567371955 2 58496102815655625083424915708780168775195949854176445870962914202246600042256358140760315126902892490 546240714994915 1538 34180899471573314030116183570169877997060089291940356716561349207261090536159033059412598416555095552,
  .ecpp 1638003013429939694633278050531158413797994399033910945517817646452892003442021441903847008681045276035845632437 257586792329962336406748171470681013534441496026779655188995701404726896851704938889380266456351537170871167951 717725532696621455815591464490840146955625797029156751965269683087448599048477106560869180531249450125862656113 4 26040791911096984696896885435014211955066728790114857825727029504913507499291954550449853681090873310228349152 19574664958 1539 1470662131997168535150633948293435800732063638563416104459713222699653284343588573246304468680215628295767029165,
  .ecpp 7083299611082608451816882540288116186411446680594490129535428571973852514847487188897212570829862234795875209982803150883039 4072446909617583217684249080322510714423497747342842201741819281597140391315508024907254130620391163367133555136489306717432 5076064476772591629061793566977712538419480725093391511006355711722711099159501079570573610690214853843380773418593921439301 1 2452322298185700221459561663747243625521012997302484411406744418240175512029366764283867287828434693750884972610243770970922 4324350781413 1540 1187830656003125843751524406071328864952926826342426200472620234912891313836415959423727197743408123216758514265714796647321,
  .ecpp 177436375212030919170006182697683789867194821203225201680599322770578516191901222201878918634768485138620203513731066024850684322228037673 11525897315142768956141198050662182606563615362477243132943942382586853361849354380042211225963103701226144519389931546503205772852767374 23051794630285537912282396101324365213127230724954486265887884765173706723698708760084422451926207402452289038779863093006411545705534748 3 35743141107330009606365110485520767866233261853568637067406960445586975104836545662152691084596972719283720952881802800297515263331730388 25049960463964 1541 173270201157923146301086451916806099517147816029778657875968853899036109146568321994929587260512602881644519356013412829828047777779838104,
  .ecpp 118692660615367607377588250510366072576076119595701874238584187676051367444105366382452590383321968154611728245432638419123632147640644209261859047603557 2 0 3 48930754538812380692987015052635702267833252589175981631885861659598426302409156162853907314267896082622642915377324336759299900865145413364483405890224 668930823646130 1542 61191157732799239392414135669873609073762919322132672627713657441788821143849653656355363528172548562160409059520047094059579722194799448306951648372236,
  .ecpp 248568914002731866981847894852456424713596996796511213127744492104710944961174794060264899459572208026502707406349420165776931581948402679855023112155970430086431229 162986937310223910411880281676437406965498434766312911348778644176306606620569076820302546354142849410174082151561771523919054388055267520968323815589540811284339977 51603307078477302561275112333612259478266581824076406379875197498601512186642239720226795499142327195896971264516081921374118129441421574721083012682074128321499150 3 169517148119791423662673989933781742734225568857771228519799410791220769460945321715401235871453188598019189760877083239561623629043272427381090850923783408666109145 2094223119728 1543 170864285619550804477261165809036546767043465562322803700651045615109719748493845979187052898349163412004740037646006073158928116646895975102786114850030763831604401,
  .ecpp 23800505721789003112415164473977563900393730416009009015073785478739440024991855864237069191903047519793038175460050005951878562956561381078094906551900787976048998794626874748671577 6412693009049871335816723400506711168350912681957847401045645966304104631468514362328880196544045625009932164820043623867033326488411286282813553087311450604579489346873219651622830 12208630579962915261349537091663662079031851926641567939055025803782549762642961529631609861663712923270967501700045751228648405311127984547907337575507896395069325829457771350639079 1 12832073524370121320993243400462224503340503789806840194739360463540359909034802016890910112230484685962078789018852636502384826472500569146840264913478579595401550173559447020177335 95750129565788852 1544 22381839362068651974029760142628892723601626013064190301790199859647950724657416363374077436590600586758668552191881990153351335873390230249797890350153791142455244726680043414706672,
  .ecpp 1578550037694209671761225589068718768638371669604255321898546836393696970120649993406862366291603180402872475765326469462825655351409998896527363057137738770052708541957038231904531969804459523513 648664974283717406557815567015805922335765269129746144129500138188606958529060501155578395748651302591591706440351989068618995513477801335072553651435671164101255323417296908617125841646293566269 1484810007985284718879360770723016460649424625822667644018697983054869285766473663041627174693502988662976121470452305687629767243258533487733277805715606622769309243582890093681105207633835393188 1 544840195056193212574457359613340672342938652764963878830283844448560408302675841473880260254565659951250385116104777744318837179466459661417643557550898600777093202226423865845431764041531730000 66324222524779 1545 928793377166861679095667202105825491247701204733852419419242127409402905440985614637840836883417185748462551810361060618450795193484864302068523565104886962513680653715821110407083481895913760253,
  .ecpp 484409165897511660480765193257927500552773835027376072953023245605645224218976582011239176577893003742325430000197232876375087447067510934553220040628086670799651227496584379685462450533464447083013083773357 5 0 1 381905453135223092458822483432053007765593256754586527855221679139338849068201468504948714340858169239563399084651835343415977323635746891054345409601140452609965637229952337351609032769131959665768996332848 306869693282 1546 383799418436708601697874427701259402846925044973410793163590496268090929354717405620955063758215705822551369114937549310194369818344594864680223996836426560653403576506161996781791279405090623941093825502689,
  .ecpp 511937395794640728731474395639179910795507726711443248973728955190722258250132402598306089265839691851953747091294311936162931007107160941982347760506496304451648190233039611919517674048922780689963815269088332828928157 437771240564960107487154155974635499507885324587765248909743265835158976412188975828363745015418033208229965612818042385451185785185255076671032740623377880184470133030544466492530872368155401577769497385846571897442850 413049188821733233739047409419787362412011190546539248888414702716637882466207833571716296931944146993655371786659285868547270711211286454900594400662338405428744113963046084683535271807899608540371391424765984920281081 1 2824960233511287134157303646781054750751036577560073278152351579330295323521321572676748982620433498649470695957565297817731054176061427611061141316062145891612551538276552641002698426619555601921625448567553515378762 1056828466171 1547 301350533046108626630908427073726814086846916070848906347711043614066481114798884640620989632202845680325288138954173354568044241162088834345676126493805826337434707492696228044964017158841431610854973620519401957234865,
  .ecpp 992852566221517497763108550144596370877457809135248206966458948034988006093783104574050161086652591928473773302402862896542631693620518815705994817489411392476294713185815443428531532578589519577037640643287593425084744823882247947 577813469400387167424538702967218110344129175185447634541767008340685661615040295884324026569225295872174566578353597065571889863860523860793292138651066807091500945122176076221934162927155871532962390199529535142226433034948295385 108516248386171224723979237193226566540533694157098041411383379097588878090864991463065261367865333210583573236202887489734098689400352603920392973208481481137804784705691139343557862183814815659258093170514317906245414164009561882 1 215564534572809035408478142739301607847112616601024124561209407183308730796702221885679086186974509865840940548156133498270580274215885335713119801823590603026009430970761300598782902226214337817113168186577918840169772889343574817 1939402306566 1548 701985971706084480823275991191414462116814559737793156889242064520761753552275758943221051750217991319935639340702898091728507651209604921639685793106018546172058159411003063753367722848469353203549846349617758512169143616411995024
]

private def certC31 : List Cert := [
  .ecpp 83622883283436533559410597247359861262607524292190138325724134090878360439748120259861303061253178723601712497173218326551830838756504743366156340171856863622829256214256062782000894851655235730297832440175684410579585541817943106026219853 38492862506767010756922145060476467965177339009015838374509775641167822655395707077109236633455745931910650552878693016189367680401456721163828570902469528406521456094651520430273363290510742136501569423234940334964035353840775939955261839 79198111103501525529033059163088577707772293442751163941254412218516550353776982856099416531692054150414771569562663463769767186787443876007156874593911659082971693530954048167698116004566068092101370044371815250145242319060348955282422403 1 68866722426220189477015304231547957481301860926621614992314888207195732962056250010151537098930711750714367174232867566495643268243821495776705179641137378574366587166428109516905972895693313071595367215326596357040058867278799685237055165 84224875 1549 42253193099223281745716287644175788273295097338389328909954603025983526112487112219908520336985261775379608431310546821993000734273173210294810366817150334561358436729754469662188929232708674525624859126946531106661393789959174233340716922,
  .ecpp 2726814437510821554950241240669724956578938852447462458212785887215502441450491955880322426569472213431126824857297660356651694117766007302561578298955529340681896061590561106392457895275152723400757770760485293718264261752948168510362239122704315936537513 2303967478627210623087707029353889660733855972646242939932417673284321023397188363317306270393170302487741729976260995663271290241577974291372814079060012381302988450692548593260890779266266753590805420044942607614354763517476407311853544517365684855652734 2444916464921747600375218433125834759348883599246649446025873744594714829414956227504978322451937606135536761603273217227731424866973985295102402152358518034429290987658552764304746484602562076860789536950123502982324596262633661044689776052478561882614327 2 2598412791160610860561371750911977554557900976676934603613275589892378162457587853845892660920737994376541303923390057889496794287305781088203704018141534270979864859998030802950401234902793163935031929378653828667022320028396375463491532083567640184016289 32608471873283648 1550 1329955702062221604861771314211797694498550208637021832539679040271785830623692956870037069303141805146441543918608822506758508081955381059862261846757256707934143538463818892718992693231639883539513173888712217302452129567324103870134261843721019372139278,
  .ecpp 11764279112330023619376064984169125548424277285902195549743423712242801145825159913292900645407666022183185605098353655144787056889072451543022309987705009157273279186805893862208968052172964162657906315713625712360229338238714473022849540014660986591911724609944261 4792494505727425247963290948182048702416823428025722764700292705236411863644986709075460526571730795841447435818194283485934763512845462529964924304884766985127422305495911593867732071417117885440635719023733361768682773497770847971595951310655160374259471774849281 10311419045079908203743076258965773452697190332668362202848198177729482866801702249864914250564863068516325116123710263029508703646818100554294002402414692365927656136263180079226632112613811901473483063936186386478320144076599288303077781752427209362983203903113795 2 9418372849477993603416943343717951482290346688434194174720222469901192448942323761604226004030356397520524284680870700089426340308326073058456038046518873356767189634246839472589341582796097948165165103598524525721873335013397622761817281323159641227491421671866782 4314293980 1551 3767045058536414445495372442763102201021281469257054794430368563995597030554309524091114401678164916030998525120950935805415360337732898963300564091248631881115311373414080851530333270227808394882711925027847946007588357651464890237146936222189180757278945424313119,
  .ecpp 757750303503404630502485122402457867259120234245556615807171722905490897960025097173573682795811681252042100069060934030580498086660016593410286531494901213323953452534976906030673266491694277298712605341748510903045258898585542743501917438482178725654103909207845299698099611 505235037121043017048242180629062308757208175090181786215027844158772709426705978683086994006827554342039571261597021259416183482042304427106604296470801489074272233535908470950383966620227271896565964927565153521856817243923018360334751730477471706506497566473170970535358756 589406792581830221532989827886860828257845528141973396079075803741012105604479018179915890269822263312040414197418325516470955016914875149207831708145501397157499306535597949310480399910716273697281511732292939315586297795477193154723806966479040712889033014051395746922939041 1 488194406609466974002327464813491724668814054279304855937763688116496396162025598904472433091652839022383022679453934108075950299746105945262430664617757534552096180857984474885296730002780799761430324662414416893048909136141217969142587983083426446290343992147747300804244004 64411112340 1552 658626266439311427489778437571124420106781247493335877289328054578568877941260686155844729317656333252723017175417254475877840644216629490257254565277393886221930938737144650561626013947334765779073253375152419323055065747745190343364609761392938425914705719779663899595231273,
  .ecpp 3324553642187821693689562439899317281884855018254702915423441195102621174624287417418032122872512664943002084736808738374600307715226256295607326882996229406497925358102077707714121058316227960101638411148293215071974623979467584979924202856010075013626537744559438055702451754492848971 2180346996060836056116636037133682696239464638834335105647001476644217680754308945718096715199734757606080858536314813363868530612066907712239986025277249934526258972357160906875370818757220152350581973160580492152856551153660332244910326179079816998119047502268717182967617607877602821 2907129328081114741488848049511576928319286185112446807529335302192290241005745260957462286932979676808107811381753084485158040816089210282986648033702999912701678629809547875833827758342960203134109297547440656203808734871547109659880434905439755997492063336358289577290156810503470428 1 3141317257441499471188135210585678075896962579741947439427197707225228007341657041313216877815026841137826786720070187375878319850113640309843236384767701886417774955060450207267878525094385743080740770337874919827462129166477057457602071229341549783527414874148447707190565581531849396 4387399948 1553 3103461014655714899824945921032660808805510869929756591293317130948860150957149711007119428984045992377577285310567193127569068483472160655140064126844528103599616892454628387100665681645258831775525464272189460035807484578323478687329400927604141094775054696155661109500315460358734897,
  .ecpp 167828414552181528194824617374924527680070338531690917240599433852638486405663108747095014778414793364623999241332627165302408567131527755941455051328884774484654855905810117279500191995698738197192241566821955419991620939842607057840219499807721198098395438069170751048121115745607967898194552560990137819 5196262698934149979726580868911062653937727524129221188499411438318838199160472185826125341265428805590162914325701163610282980958540641316321762190875828105099242523705483701431491432296575184972429697644137204767499074113107289689803230067147855207366083603305329616169830562323238742434519080797836864 62871155115972709371243646950189592765273749542735933998199026535304613067434999163466505381158836195661550299545143939914513496988563440402247366697462695635017275333544017361742052574961679645693986785799501413020539078765012072199810806692104206309286590827464023170933479331633640955977542961393828425 2 40720683009022575198690654183450459742882177749817569687311462649317092168499814985816329693385739646205479422924584927727524016555803816039416499756138971348628877287922828511595422142285441581459200314188117331504183604164522140651176949573008119329861284187593730148587478370789424655926919272742912940 50481487927425058414 1554 47922320722807524452157729771333579269649665240270831991699573578357008421640197771921799813444544037484688166414721425025310733614958239302894976905105060954810146448611710385909083857412975991254733105714046655759918930029804051494214921402484448386523115133197377485410947293577834962038450878707223800,
  .ecpp 21184645112092769940976321802001973279999918692178281101446385336350850862014042890928309525449742536829758176234934861821792428611878485576977988219142467568437788800583799100897569635796311161272419043841081988725498343179115380298844907361797176307474199479724737173520630964820250251539104775005024291228437 5173730442900448945295421703364134957418063675023312675849827689768740902428473467172198476236583274053186257969185580893375955096500067355497039999528944504806169906707898604437169818519005632416513405709252406947646426463550010949956286055911346719576166628131420819203438993560842832310665027193703762014924 13959855627898188574052669538486171036557391130757177268281898698475271490575978919872367810132025211014167736037225728465098749665959584999655382739086081862554156142471797839548749636624111230312824222226030538838694683011105141366223350528480854395259621997416806816778128979687873860260588294593279779762711 2 12653959658608896290685070367512463365151325247510742518452890056084993577199569262901729719582361180211117618170142240419261002866833600260064677545838589301834500877876865573450043956041290645253899083320225479355802515895857493839560808446223539214714308650440334575275429359394458379624706617802082064430714 126228 1555 9224756768644756306085567286197759564983408228066797664338758956560451863944794452234911179917118895413305141485845851266023628590907066596238062799678930986825002932756355598085979689474595316278588991020622370336812801660097165760585112026586144223873414697888672617563175920303452791710562397529158344246583,
  .ecpp 655676396017452350577409967366269683445274924918282001277276730486556086714984899909399141399534646236390686597306516194280374560392551477375331385719585998541048357877040139666343492946004856154671153570292028212367162422761116871330847501352748643729729801511325948299203485959939125512357407468981318826224645310861571 406116507456821332989552859672203038605111005951629734182050452810520064828719898758048820585732646644653477050902933806572933131188662826993237101988638674958345608245412404973174818339126599693166995222480696528302024795892417447093648881254817039015165231379760500143953902778344501322691206374234513823474361061276111 52185539632063438467231917326045464588315695661659155695608058378161347647484965868899499923976882350972089168166450472955163900661591392203714272752563783791880952871261556760002047910749447743887612291556454948078962389674572674285483420385628478100200220416065017329568106532249959044341668426495902940241358937230217 1 389730284006437281648423787405636376440186952254491517164418213049191214421858731785581912177232379379718209445323608596130922852186287111271407408518068590009096609421204539062947792538244325762166615381680631347574842685019693143472040919100667818143430565029569495530384895387291174878389710827305242949556565124810183 30950548973 1556 407117494234812555952877737672498109945952622536069669142040002053898745180717068650057278287682244407369128609003943033272021468177385565888726586682618524960155096932298450743138507057064510831123914347731683424145979263737979310848302810805611293216218165614976686611768930018486638490571127351948601347057788189118070,
  .ecpp 103409347121496480018965635593203856854888089508561927549444422271956706660167128504310976186686207196526120746007599895064734993417750863702773014167378786173902910322803756354157811359586794905600241071118108970673118109392936222582873963709391326329709506994153521470957356577722599720621418029415511282329383870006837445247 45178445027329083811531011974386620109368038845615096524732765436947625538661556079726568526140233206296282977944722764140113781763554283983157963405086515894821448061754482973679503461070595656401710854081868342679908197805520783297988382914443692649483578786109238120334872414939460119799549950931305444467197117675862912972 90356890054658167623062023948773240218736077691230193049465530873895251077323112159453137052280466412592565955889445528280227563527108567966315926810173031789642896123508965947359006922141191312803421708163736685359816395611041566595976765828887385298967157572218476240669744829878920239599099901862610888934394235351725825944 1 75002120052696838511809917201103004092213633683062395766760981577990930453296786189026811212457285169864275851385892942502015613082644753431387245526936971963977727667780935038883463502201450274308255263448753155017773229076453481238230205328719560486344082951002243942823522623456580811693011252911426638190823226268185284909 157714 1557 24931586636953648645554406396112972609683455768539254499652827912100513474423109590667599340047551776403170143098558023795101259780363504370064961098725509632724478557057857174121389696478933890037503892969864544262527199315160813780866804648385316909544438480101912112112869124302390686741009195645683984596930632282128648486,
  .ecpp 1735046578921189805116143161143377117828790979236974518335726545967350711410167478115528672565102523489496822529248710196187383375883626967848012365129106377506376299232375080143088698271769609850042799479606884057939639791129213576104146543905539274132842382691718360792649201344109169091351153828369141097960567970362550442809453361767711 107144911060150698224606413183985227271579385723493510205032801035594899864739066439957571349396184477335460847640847902767562409810389148765066163767179110079617948157277207884941700473044419405788925152021187148339268019729862808328229666859751902955027030735457966012546283329827459926203413597894003960750121109195513158004904911428461 500009584947369925048163261525264393934037133376303047623486404832776199368782310053135332963848860894232150622323956879581957912448482694236975430913502513704883758067293636796394602207540623893681650709432206692249917425406026438865071778678842213790126143432137174725215988872528146322282596790172018483500565176245728070689556253332818 3 770168807680464241521662345036931964876680697764091276211299767144192001601351934824248480671500693295821828437398260223777070506241666103201936094599302578764633028427296687181309172096596607392827353979775737505371901685161002150306232920513783676636886951365486334227701683609340341659266251088383271296884866409857896678371567180405217 16778430840325 1558 1456445555064123992007305662040055442588428281284412924940890656863665131191200776629030175636101790960584531419607465114875680975720028930992050838055607187781345519075754357512847798519362006585670640640106251290036569624722877137771484036292092500024599775910020113148841966775394265717320931092741727935931518463917217295255380129204318,
  .ecpp 2559781884699009245890245535218108853640410654516498748906912466600925231221165076995485956253525791902470752653479262852132898002392774327117918714757210673883879702933192983268693261128080975099858574554334255145202235704526752702755426833798523391176596165584227940402831902061282306870260452022889518607476408169348265516723708045909458680167 2296153191154454782171816614466160689904841699419646346359377174722571403628687740667633616238273031599517187073047885322366905065595955015811215200401407886314020574160376845986107578236740045363887264087245546666184854416075038436318478667731404405761316157681201958189126915379478817831422099891670081325974269228172612710097955589621973904553 1530768794102969854781211076310773793269894466279764230906251449815047602419125160445089077492182021066344791382031923548244603377063970010540810133600938590876013716106917897324071718824493363575924842724830364444123236277383358957545652445154269603840877438454134638792751276919652545220948066594446720883982846152115075140065303726414649269702 1 1406703532626635586438369624505267519919778412766846580078907556305197073362741493072270187603541384580618600223078237601528094095710894635951762505024249494418337431023917897420860639849181488859714874439169884845454521569082276717198710859429013189127995845412025894073855572740324384840081981090914594684560297738288472833476072638172999477425 1475339 1559 1586218021006344071384040129659135337584568894646276142902566778723865634348598531784075121108799326465070225961966433603656903084157426515081737861903876058099034995286666583876869518959239553146252179407093840630423274667898670896166831476114353965273370290949139386196667756556565624220368492984869952425795954601918668788845765467230826509583,
  .ecpp 98992995990418044927080291704516990247224440769686099778185144508401485343335245843212848941141363454646034618922001663017761257226266407242362121713813055809869861475623512054617023747601498390589143002793791547487100526950241801482695399417948592772755137052258266497529219844774391211466174640124136265210825113950992456978798227544509921767746108001 86221646234660293318489634784484531010348681614311927228981348319009335140846318284713576203338583650956637885591760676382917691293648480462479741513433567173973184274374246170125241405350931687511318954528768890908481915815126833535156023350332009507901255544161952763760026940570863832540710707946830132449695207391644954225246277338554540234608345147 6395698466742522444630462176193183726062751121377927955839047455104289283941835289145293184347936552546838323740209837715904197131960613188790306874104423572395414044585767242116364901231687646029583109959088634291180166002958017233279844629755006612518644330389380240763246343566466372658618076588662223921943845357039958469289717401881500690521178682 1 34274974382479163638718159251528942957418873863720716771400745987031833859488587998706583682935792929439547984657638471188321264343416510207689467792776767356192445918849216758719530614862517457928053276526739964522025116634469335110122790181326484615077927538045824677748022663239266565933374309831410799804961920901683618868479644307006675491873819377 38672434 1560 81405138893529537582927746464116379915297535957476049924943397799980523188973836014835151447423300500047112089744990939020457218648644036189819433975075102064325559724527832148853890220000737083244303151618053969253801408798694284225304394542926682937262798214352129941541399182743706806882896853237127702600268047911831516782184978679513606694276537259,
  .ecpp 111543328022083244662935531086815654270767555370466903508063457129176625655163288311215373929899265513426058887908933033855153029417412462352548791504690275025445162513503060912900793860406696116133756200956671671304019310662818320559665668017033866720961170745400254968328279277856114129018670626633859635991655976844904341002174836584460539626340092445913013 103815676318234207015861643197698562659122552800781762273380975229361293997230084706853264246975314262026227752127932124330372561015415569138397479178251458377609277868803748646529055451977546246984827866985322938164746507911799719438792284753867754952103114177884190022706377906558000088123479747945984601171105328218100097435334067372484580821589444680176387 69210450878822804677241095465132375106081701867187841515587316819574195998153389804568842831316876174684151834751954749553581707343610379425598319452167638918406185245869165764352703634651697497989885244656881958776497671941199812959194856502578503301402076118589460015137585271038666725415653165297323067447403552145400064956889378248323053881059629786784258 1 62749536052027408155330167412054406011793868405959643111994437020980031338012835006707410907084378341049864467049358070678927975130236595213556948354080014190900810015572057528504903242582422220463214959887226314893670516814432591592793518327852078541851541177975027239392148695046173456947638995872441925545392155847482021530670840095408138214702486430750255 1126780 1561 37086845503618942530740502950050003243549107545409973320192229243728286110940545099897010441015116219251496483137296001485643083514764055835659247103732577772769329519836021100861218231975740707106001761408536283133136098182047333060560979322934031180223045023310766081467092985827810538870505819600870061351064090251525259387815138790942950842637913632353653,
  .ecpp 94480431471893916224019971365159286171816540513307658772660315375463662597711417486857969051376540300485716478671496768463568772106493901643180265620999260375412565075191896425435289192919690911119985636144655455498745819365887284877834538435573194086564518036116208613528233307478767490480395476435762254904935479415800818662223124194021047481334530421465957173037027 18837271713567233774735766214869403780338059904940699593360399995345038375332466144939966866307969512916604805738015954048214515957319995036824475102639730268292408801857081177698980060870902152754318639589741093443098187009882582975153376373635980410173586059101991338963778431374534291679797899548290792968830498361166955754746791614850157767441354196700138501917313 25116362284756311699647688286492538373784079873254266124480533327126717833776621526586622488410626017222139740984021272064286021276426660049099300136852973691056545069142774903598640081161202870339091519452988124590797582679843443966871168498181307213564781412135988451951704575166045722239730532731054390625107331148222607672995722153133543689921805595600184669223084 1 55851870050866728867845146229803660354865560161981549395771128266186702721972118142599326841267893780798879951840265020043190487049225375827299735126178879726863541387359372924747699567769316158807483274903933025217834544284853442985004467525362373276739098232786096195572152938769923474279206572029766158378872728012655277121860195425587994692997419728091989897623006 847028981 1562 10277578883217689669082356432363978766455046080420827238035462880302962201654344172272680010470081341490755406250897536185385256292186563584287744685204721158845192822288624664200985625528083803820174774912122988123863258317308663040953110392205113592064984751828588814620701354233773101912742524414843147466434441234079593156155961147244115738663459744036425683049163,
  .ecpp 29982512183511554684412163738495426543130158205781063953685810021098375494543157833721324413379147455434981415815978138351936156746269214961400684180727842139276745036958204637428441273819961924347355739332982466301111797209659683541902220709052237644981762290719598928823343235798789898651938675723321185315868825424854470927895315530578283583673302359385094958963279215478268473 20386514037997926870761200705518205251004834044261755268866334407009866455385199132515707016796283170164154241313852901231110308160673027621803437737250455900283503853904423884093791286052157597111404585620588281642274610102319758827190452080463372020206361027910482607919728953797823791549628711115692203173166470033353170937691988799297431507066712212929364036060081306828476271 10790515892484299057110237672540983958879509882742446584046858792921357416227240431310089620213418884893327066811727664110284459575076840282206191293773069661290262670850643130759141298284353269875453431908194096983437422994979834112478683451874506395430959765101366287016114671796857684447318746508063221030464114641851870947488662068016579430460122066473633113156883398178684069 1 17554536141679970744498102896831429997877225496287501295078123915709637656378787229968477376497147147509529422953983656962466566448892664974684038552393444516736577878251341410237133538699274578369857461485119939778146155091071377042570092619509879838267229223628888946156821867792275808838509623656731069167524585572730787227674835560240258212565199065218292097728235030916003924 317340974384 1563 7947513481769710351179156395250531556399594077069988998462441697860173463377509668354836940364587277819343900361581383845274931614742554076822466604140451076844525903564239500674264120625226385852540638031203306016914554806394526253203282986018871712624102778125441748377936177851106630384305238867357374542314461711272408853261644198181798887318114091004526530201311456349250403,
  .ecpp 611219956063982984360769379554286737112197620812839917892055370331450882104910868353439574887651513312643071172539015187555771529838860300194685956279932379763472658589742211823782461085576138247687951772470945299662580803902128129721400428158445667294271428735366364765122591423438933859844803012252576451574438355115379063249977273214013284649225120764087399192290270410481762892408861748807 259849304899828853394171257682472055513123832041411378330518159540876911136115390462943973879623862160237982076755777560024161359528577417928904835312592852244014793770091578044350914927690814432524483186873003751656699445869909476385702026824724846178600782194753791527214539130833883289958870516238356751414391617353638871632037109854661284306811409502823273305699158959294846368358942264214 173232869933219235596114171788314703675415888027607585553678773027251274090743593641962649253082574773491988051170518373349440906352384945285936556875061901496009862513394385362900609951793876288349655457915335834437799630579939650923801351216483230785733854796502527684809692753889255526639247010825571167609594411569092581088024739903107522871207606335215515537132772639529897578905961509476 3 98139285506560216139485524653682989493545579089415724640888625936791751611765206023429592528113748036064316208791630875638843028899772456452794493195764322410162370626025225515807416760670522870870128453243319061474476864687012777666011548139088232161855603169109131013276972840769561518031472788581667496208158190143331537610470814657784804561446383518892542130961432681460165517674434883324 20385882020924 1564 502413059306699639272767723565446925860277574866822594954508489492879513823443712796506404227707832516332226300643960660868128206635711640707167096287687490096529980980732413412570723359172584049985385657439589501767955900764270994827170775844803650080402862940592229160693372160481491117188354219764460112832098514489291756558346049565497778873530377052910883742112490194986846844732517499621,
  .ecpp 14956419690155197743000420430738033176913522434406476404556412335995241160265752182950233701113081910381987108045585260673194029732734936513078823103317432587485767282124077949267991061969992532898924601444466122586093258969540122662609003670575951218622437572342305129025747208445308312077588008205454460908291264209256678227896247396726499176399914579305180731396526316046839855907150686344766094947 3287438930733131839785105692345266753690790384407790240537782504691968613289817446498445076941338758402930705339811778051962072431966703549477127984566809741638884130634228021252978253097746837962077835148003954858916899760402567893198778727650944028343210120537181250478669941321827466490574127527430424095183934739718842697787284100269920646328119780130192265504297854584463078731587810366683128377 2191625953822087893190070461563511169127193589605193493691855003127979075526544964332296717960892505601953803559874518701308048287977802366318085323044539827759256087089485347501985502065164558641385223432002636572611266506935045262132519151767296018895473413691454166985779960881218310993716085018286949396789289826479228465191522733513280430885413186753461510336198569722975385821058540244455418918 1 4013613389533686679949494280819520607682864961197033558927947301020482474836091136323101074291141336397564645592098096927767404732198308781497783400635498732229504010703835070586469118963928494161801268383744812483809640460383396000103242326555575822728163053215276447178023818254260164428845608529758150126275943687582714537187924431089587981049690432683630562785717376794570324391758331005747510876 24469783 1565 9108353983366874136587503969955210338807117962701230291046968890259348826084844304177957328377430937881306400306542690878726242466573728422896565568120812240792311972339944364110993511007227572738193555471721990867591733293240738911264842296845089837293934119975879988228933649738033139400324536557026019336870520836705587011403126015515517462616917809617765614705867485437427743066635655147354120240,
  .ecpp 131093018584210308217398685075418860795647024137572765685936954124998288769729317883558798390256162944498117002019554809800545670607421718537135884500577296629312750227817543225333941658166984550859074154099398314169213579928199742058329641395879226454318183599304525309423958752949712726376364178713565585886772808288864890939261742499742154775756543818636860735185734328006504934298727713832001578436847 58869723000006935377160895163252045461953559457500075026761034387204650655371924813347085273526588694077633310465163730108978273342270336226396730735319749083321775434695097266044887816719511873121745089931512135213485905087731176035660007289281745678971657296876572478597963530162721397933700448987653275618131002411381684001278899362054072964205935268703710343848158874020809150434601762602271259740884 117739446000013870754321790326504090923907118915000150053522068774409301310743849626694170547053177388155266620930327460217956546684540672452793461470639498166643550869390194532089775633439023746243490179863024270426971810175462352071320014578563491357943314593753144957195927060325442795867400897975306551236262004822763368002557798724108145928411870537407420687696317748041618300869203525204542519481768 2 72635816459964294491804879790908200681767362242254802948877948153513018847482902398039156728753337382213436381845174254559792538894340693953823080645661903152258279110924878542695611970461873938888884565404650629918124237098132203154370505374281418507243098457139332269533878439689504330808054992408663219057640702162413292970274547880229354527494624098032026583062430760044906712453157852691551127863155 8765 1566 106013618575328002751730967629459140640532787752387848653640911343192200713906953506948911827986563589974454675748573700334293843431525045768489250193516096305971751017389587972140227139947825043991192040346165268335266680548896898351744249009563975916913392308847895659488100826633322211869499266288523228117096753878278434957781926985905371167753075437905022804574927819039853442026573122111947619530810,
  .ecpp 5944859168336277078007115399868864968580762691988401357723206114189888898438348078028049347155886140696930187046851587414978304491156285490596327093229517480773912839682161988469906621226986314874115841806008154944342300403014728819670374856183692488054463044054224608043425513874281219902463104327112050642489494969576040643707005821580048580811632974930024587770229728901671076626271000508394967999441093083841 4040417619138378506795308967481290913898669157692314514077418761521639531173830178524069599799023837712940925455835191842272834301572640879811462583343780240879240155179529373057388391358066246647534251979033794296738135156526040272180261208045799282259372542854174802378786500520029196258750484057668700660779391752317715579752279316360560145110553012607591419941632826992214416919777941100212455496726762488776 4675231468871011363865911111610482265459367002457676795292681212411055986928669478358729515584644605374270679319507323699841324364767189083406417419972359320844131050013740244861561134647706269389728115254691914512606190238688936454676965757425097017524402709920858070933666171638113204139988024147483150654682759491403823934403854818100389623677579666715069142551165127628699970155275627569606626330964872687131 1 685806173341986651368991057555278709152116759233603826903412103214802465390928788646512387188706212513515601318708122454970604018723138185516499939595906773016594446963145645053437559887111758403960611367550592315668302547517438503637169648906767856819683720882966758935637360638807251123629984737973546381472005016993858489169161095082843064995076082861304486103985763893482161542749957970965969001526452133889 45348404 1567 2445722037283539704496037041042396049884455271556570582902033453392654199094180204639443562843469609827202459531933914517299962219861520843268989100148509440200379394356126291033043062801879764437974345281184861053920265612031726421153848359460563534173171365769830106176577411162304594459761946285833001243184493111888351844566105195276002306346661374254971111672177099174208075583946890854549413124273447287987,
  .small 4079,
  .pock 32633 32632 1 27962 [(0, 3, 3), (1569, 1, 2)],
  .small 5179,
  .pock 3418141 3418140 1 2348694 [(0, 2, 2), (2, 1, 3), (21, 1, 3), (23, 1, 2), (1571, 1, 2)],
  .small 5903,
  .pock 11807 11806 1 9839 [(0, 1, 5), (1573, 1, 2)],
  .pock 283369 283368 1 165798 [(0, 3, 13), (2, 1, 2), (1574, 1, 2)],
  .pock 1133477 1133476 1 868999 [(0, 2, 2), (1575, 1, 2)],
  .pock 15868679 15868678 1 4033306 [(0, 1, 7), (5, 1, 2), (1576, 1, 2)],
  .pock 9376171699007940325237695496712646361 70306744623267940859640 133360913654149 7590962561849867266733878286097544305 [(0, 3, 7), (2, 1, 5), (21, 1, 3), (1164, 1, 2), (1570, 1, 2), (1572, 1, 2), (1577, 1, 2)],
  .ecpp 3634323132736453983661845732555976422468430604290889863366092113209 2213942151471525388980769263162884053067262941216268087165061749786 3063083774727543847919898429648172736043699183760804680038103939250 5 835543461056768065477926084934507231825651977561839408356033009281 387612689848777929555936606158 1578 302298700664740999740239426704572833006212073986285123480562276825,
  .ecpp 2654566503004107433312315659354404094458851857456516249220515682495764496458293 2016595210247417564309571997542033419987250174294127159712594284548528227380465 459541305830242565102276111909887581838549497043912690068224295533763986100879 2 922221983252613029960346403304581302508530816214613313033168331710243616765267 730415652668 1579 1319406880702835797423556648477709784434865162866597114458239285903737145763999,
  .ecpp 2713880659081097288070763209253495751821735445466191467769428628537718371088154031063973555011 2582982696648364684720802776598696962271090645463104949482911490953224751696475839251421529474 2626615350792608885837456254150296558787972245464133788911750536814722624827035236522272204653 1 767972950189080946884421299678788628412001639915066787064373889686311364119912034916769357913 1022344196692705 1580 1009479418401771898445864209890412198460625282877854922102950396787014671047002061690686776488,
  .ecpp 15026954501557266244436509327846038629055720400582336188655861557853836551992053207520630745387912713571947 14566945690285105032872126389238506834288708551584917733901090285674637473869847497086325722569915385605455 14720281960709158770060254035441017432544379167917390552152680709734370499910582733897760730175914494927619 2 12596618316676585158990641321598546589793910332768053878811928107310600304474447900247210492295312280859220 5537072697458 1581 10070828588048735715926192396260875604907197431927938871661820520870380724608058313172079561110934791363226,
  .ecpp 269230219949787738866719297261222961252936007776947818172280853723144044593965782421359008983694632877710933737287 52475477615820835858670356684438151345682539362431380546735318369307521734623164167243894197649968948993881829317 214470465043739049816926435963774075065745698092919465812677448061634377552392631059068602120896401217803210377736 1 18017044513671536267736195317751184632018121791136117789027646355856680538686218084721688093730426428024908447524 17916486 1582 106509497391413968487455058813832994680546029526081173530432738101869266202231349141767964611275283264399308288364,
  .ecpp 13119737148742587331405099271526699476035103795560558606106897226556011959211684538832229951339341383039260631994064698475906337 8373581830639752356103214908783645268072566944336262736550482999513653305290422613987444431696125297229823221641095579139828036 6045710854228195634668884243400985100183383488519944778323447954118824418948601148571098186754848685700643018813544099672916225 1 2484585760441190252725438281257522043027017757372862879443792951913629239225966222272189824655729323428452851902128178947963242 48730551686172 1583 916004930527975770473451395520611547174322145301852543748111495079165516775661178956225661593523519780961979360471908803518721,
  .ecpp 15665060901654544651567088416894498504788139979356124982838661722996933275915695625762969218048703971483055227680034078716249824600691979122003 2656647755251355525704360023917780448180444791820629383054509882847433128664065340041673142242177866508822231594859580601001432242222616342325 6992785470719085234325269488243353133716343187665794582982560496230599844414608768615438500844353234833566563623251079972750896361712403935551 6 14612135685306544157528728670298529981375313976244760649676125173712582186574825717409084007460635985964344562197469294771006068306712027309351 1194007221642844 1584 13877908381670150527073957017131466051221197549578333820640319884802832791700836877658588047982501586512730869395639297879545929697777481661859,
  .ecpp 592671961414686782639150436942692210200856476924777950318147000852108391842724485625623436515552020976202070049239170143137967353010038837032626263202289 530357804379430462511462750545326077506147289446646625294506281193065249261294055596913612012252491377416631784474851685940484474304296411809279541143677 135701476489473768369440736695340570439655768751814900144781723352458679578901332081751390158022137251775522774300834790356426242501261052061416968105801 2 328772503882954354060376410087295878432308610816041503908014471859504965897569178533923312911027433044620957269198936612582534188393850740843438426792695 37834003017 1585 180332728748935381835609621748351838750151102967363556707044718773538453570779203210887679110551405510902413200188972541040249183066430021989148468532619,
  .ecpp 2871728562673740642861624652745417873986298365040662932826641649834187325035429099251440261851015553553354949956333764308470016611406681957499092010406660245179478343 81839689116952916323140504862302970872395455207287733592748773710598615128679650992463591675737984621518339289805809878624442267841865590015575114437229269300829689 163679378233905832646281009724605941744790910414575467185497547421197230257359301984927183351475969243036678579611619757248884535683731180031150228874458538601659378 2 842046597293277505172211800769339646472160675156142917777480044690515050707089296577479675273389803920858319101378443465963895275436587681608503406978328288983776586 4845392982349 1586 1148013379395119863648892815808678804888101125516634256060713396941118015515942084743965790975599426768056575804705830764209748991017634249394910169159134326157054603,
  .ecpp 6496447328309037472206710182437906277874796051781908011943891353388097240193747991759544546579391118709630678030717910390283444507929499348608073795860381466967179050039537 57020761353999247578216354039991794266463517540277995385264855460859701226931932667251678501526798646688681701668642048357496939549927793217409973560670371612368704129604 2203496283672345322454380963505963288802574362287488000904807021436605547549203952364682634527481572001002680478018398162332812795676451645014297914327240736730638819432915 1 767233192190199817564201707189002206387297198654624162389506208029464458118032556833287039335678870197806241399742121163185378943499950986981087330735887106414038285024714 2262208 1587 3500747445493183337333851133393524762450333679318263331674568470553683300676078567315442885888373541328913545538261120250673497433101814189129732778013346391115312534677446,
  .ecpp 38976851971707641684673098802355990177678415618204845573603979942966927997740753313623590772181365210505428691196579239301405304784837585285714271046666052968761907087201952106331 9545351503275340820736269094454528206778387498335880548637709373787819101487531423744552842166864949511533557027733691257487013416694918845481045970612094604594752756049457658678 12727135337700454427648358792606037609037849997781174064850279165050425468650041898326070456222486599348711409370311588343316017888926558460641394627482792806126337008065943544904 2 36934657021406523164466016562253568073063391896629540974891585111871284642177867240236367436496946711163232512822895347976152959648692688315880238414016351473340762585917512208114 5999718 1588 20552660491387338909428026667386845292869744592892505110478184421627562870673388921998247171538128177260509857272433701673452574600332598641316072383406913313441362069721446091588,
  .ecpp 137364399563322460992790752274286066570716713826491726139218347159488981743645908275904625479296573796147806400886078366589810060362970913373006392184767845833392115496937601716338610474813232053147 74196185229164705370582448392142402940347447282177339826825962904470116438137270483456354901336752312840778967125967832422293170987533060280081353362155638074262786131208420426775721012668651582940 98928246972219607160776597856189870587129929709569786435767950539293488584183027311275139868449003083787705289501290443229724227983377413706775137816207517432350381508277893902367628016891535443920 3 63869513556508463458682308016874122905551289786084468346698338582024198281515897121126908818734207701002956411307829777791463681140949316827537272879235853418840354140549805422956539994635525627025 3524255875334210444 1589 21707966204475494464243787535217685901360335523365035828361970637896408630638580440674024835073966580041521717940431637920269125599563760165388994527305872956239733648124714585680752223210234531388,
  .ecpp 12172095849437651746526557151909152405151776215629927245456823336577780152842044746936051695580919273486919546599508691784148472173729916392362640883291096404505625177908931410189448710923375317329917842577 317068867293112699756622640989474468372848284443250582534292463289148759484105941238364566784847725831597810111456243052327148916690645902151701313625826600790473407305890819311144273384922264222794340183 8326109811153842964188786528599084582349749666715451885327410533244619274884100458782944174910511332879011571140643289890983747393613708196342894797944615336864065723476548153000395322872198387701808121840 2 6999876783174364346752253043936195177441579730442374927960746554758925104884605974172233495629394653350050734221056391882633410439835464057726914732365800455744283623198432147576005998906045546425172972307 88611721 1590 4740047894125400266537402485043556172515803385266715931520284116223557503301716773565966413252327946816443732846809994322247272809399243306976164286489318478453149877897968244481310494957580293181263762472,
  .pock 472193 896 527 281074 [(0, 7, 3), (5, 1, 2)],
  .pock 944387 944386 1 786989 [(0, 1, 2), (1592, 1, 2)],
  .pock 3769356757 217668 17317 61923987 [(0, 2, 2), (2, 1, 3), (23, 1, 2), (25, 1, 2), (130, 1, 2)],
  .pock 2292467098669385597 2292467098669385596 1 2007683649215939968 [(0, 2, 2), (5, 1, 2), (75, 1, 2), (1593, 1, 2), (1594, 1, 2)],
  .ecpp 5534495141965344056857078613 5298792066097308908309196534 1530560946164401154221850099 1 4874109516971068391095640430 2414209192 1595 4234471301299036497548778500,
  .ecpp 659766859633468974651538332165294214231 587835660531123722134407464765037401580 391890440354082481422938309843358267720 1 468124794226634979148956240853866011859 119209944667 1596 204865572773188837895863091750223372202,
  .ecpp 795134857581263226794031666121531864492279716509 58665950788188231040998503601616717481159868282 39110633858792154027332335734411144987439912188 1 331496702521561839692482263557094187176491422269 1205175504 1597 594272781027150078749577315429944259125089407344,
  .ecpp 1949379912235615976412297418246962704122149793071088527317 788280290201824249767008507592322366062314564378200978951 1825106801624960150786203950559523380122976238299526337512 1 571354083724461711552731839773730575083939576413928084479 2451634328 1598 238516469485776554352916319031795620803739556601814935401
]

private def certC32 : List Cert := [
  .ecpp 13088025537030034223296897684698825772146514543133146573021620763238999741 7675421797563237388054612775571442487749993853987983857769896683777776401 10233895730084316517406150367428589983666658471983978477026528911703701868 1 11244037718437456842154218545457272115149605859988774422274074158015963633 6713942959441003 1599 11254302764732521479644107360085873469122625963335621235824207252766567148,
  .ecpp 763399092735570167632794379961894341427443257969632353456822186192967353836442798097 410001326885639966341391024316478080398601677857407339182333704783088588061018877076 56603561035709765049987668671061819369760097745182324907845223373209822285594956055 1 753250641549130525184625287608753798984728190293985253997301239166358547366251476896 58328056480 1600 89331721082088355877668054256561028214596373303694014309389235111443353587358932062,
  .ecpp 45636700377935760214217053234882295538998943586365298122468089796403835788550662790473438236029 16877933091991050603368568481275627617144581972160317756684016343836929893812635361308056970391 7291677330009480733085740230073404976526461434091990968089325192981294595566626218252929881845 1 30330736752605353559858336127186670774948897966195385813585421263605746317726138010864282396047 59780920376 1601 23379057019135567443548167932879050927283095598725353142366911361581083681080939891173745204301,
  .ecpp 246321019807070137860353572097718494056020638619483285186014122619599051512416266200576831665602399380661 166283828837460269596249273542403905998714184972579786139445191821975994218876781229761711654864212600369 110855885891640179730832849028269270665809456648386524092963461214650662812584520819841141103242808400246 1 204577975265016419316730197344126319544219074875960704947850454026767323325932624703861486936363887406060 5397432719 1602 169249359766767465934997733573810041067941371232758432091256818392465680021226390815305612657797332040732,
  .ecpp 12527104002164203830091162473541203020811225616312931902373738160962543163491250152719907721808497136621018612079279333 4371857051156527335015989536160150824097866197710245929376597890931529859146633775650049598850202743958687983398416460 11265974035547154110071434673134235896606061209348785221166890701262715348425255952246638213772466587053137730318463862 1 6317559657563081772343401256830276593092438231293806954691811059697101740235554572401659323013949072416267380046243667 50856820956555 1603 8028083932460011675344095168490888000965452165392559989813780620657634649755821050635735955994453238115282122372936571,
  .ecpp 17811268690415879797778434536676742817711561958177528211731883163079596387880843155914107996011093482780529898251620128255241083120609 1245648706304277155580875692037085630345632472573514742974350106457070476183370157952735243572928683188865440677611618046554372051197 10795622121303735348367589330988075462995481428970461105777700922627944126922541368923705444298715254303500485872634023070137891110374 2 7929670892297038511677152220169252233229135189599666518436225039457490159573420636394345619413042687539941334392161664012747924471706 1421818537416052 1604 4997136809346260333756355486747736629592256441217533262247606992346780939597907585520434123185107866634359534450594366471823606062560,
  .ecpp 12761819912582026651843152463021215992154459394009937175978814994945746602278901851117729809857828389754249241954336943913841981426219324361160143 3358691847109358545889311730681100858450799239571833309988446448981112057805082855682051592011874235566010159899666381411024243837873912414638411 6493067868933581247873925308127805903018685957717867931985235964302656905963022520827277664627192286962089853917889902245296823033989049730145655 1 2903456236444532079064018013974850078565335420476856682794772967805503068968484130358469189849348875097019345338989444269528612109140934879149944 716502576790 1605 3701334445690563132253062423414857704005488714655339494394480466749007334322827896334818316549744360859231982569950276816326304854358124034054489,
  .small 1439,
  .pock 21401 200 107 11888 [(0, 3, 3), (21, 2, 3)],
  .pock 494435088737741368707275251 34160506260750 14473880596607 492906913614434361065961119 [(0, 1, 2), (2, 2, 7), (21, 3, 2), (25, 1, 3), (228, 1, 2), (1607, 1, 2), (1608, 1, 2)],
  .pock 20401380631496684355599591406763 20401380631496684355599591406762 1 379110629358694440313069080914 [(0, 1, 2), (2, 1, 3), (18, 1, 2), (75, 2, 2), (1609, 1, 2)],
  .ecpp 2475470826084903904189722615036991965732179 2320278678375504288306502212663634138185180 1546852452250336192204334808442422758790120 1 500587327819170762671936605855234378502555 121338397180 1610 573264260289297776052751828712143094588244,
  .ecpp 2820200055856942648985285074369455343534517507470514281 1989684951563958536504553519206856304317311577003883854 322735911745984755794420053576022576209595289210574382 1 763603240568703853537754050796134279526338555695575231 1139258045839 1611 394947278299625166123225602380348682132672914651961943,
  .ecpp 529781653515017807442722542541262492283640586560673038164719802271767 524063111384433948186880675784306213175721840167486334549790117466934 518344569253850088931038809027349934067803093774299630934860432662101 1 368793740874208960318925524034783246969545186913617569568412464434688 187852507986012 1612 133780102827695795675550125207335509966192686489166391606528116271168,
  .ecpp 1549185669503223438898884391005534461703094595671292361266847139977611540867880283 1382316965372292333935008556039883152421389029361803261293318953436233153720210221 1326694063995315298947049944384666049327487173925306894635476224589107024670986867 2 1168276066431042241013416640745684821968968416282721452616293093618764338209490899 2924196523652 1613 1161784417448863579912616052324601814974023349626220566928398076873161816344095176,
  .ecpp 11441289803313201132731843960789570038533466879367895773256450436149002890191592519363251731 3999516649060465977519233945353284038688300083859262246832751515497011311231255364023978693 1518925597642887592448363940207855372073244485356384404691518541946347451577809645577554347 1 8925952099472949973203172640154086984451630278394929972674855533956004450329494416793715798 7385357371 1614 1602694338880017110488138753388514267507791917329440249613526024466382830171705566904321643,
  .ecpp 157011479979216011037236845765781401527512164708346580989205465389699295454498501972926926117623929089 139787642195772985116166620756186017406148892023086642057722703946353439769908850915602993136605756885 40854601470776653065032131915530211094928539779275567708746647501002528028439733286093020051862528227 1 9681649257415649661893172166781178972382750589318795798230068143018957589177564504158240483273607911 13723232492 1615 59168546303672533575016459933008216742743558554275407552118863577474676925214673325622139831857172747,
  .ecpp 14453766714265895618058792729131148428139471440339258182791891163201404409889258028478544894481170896969874346317 9673672854664861711721856012924240676648972726476240616836716743567459577145767574487774129083490667639230004236 1631192998354609268461639765572444308386158004204407683627180774644504914800759040165667787895270146102861887385 1 3569278454402453366099642633757162658997718702024784708135980155801692537153071584023574618470826287989430032821 92055477193 1616 4811689263326893025468666956123697250145995350727698997632842462090456182096211279419529445197437279068645583325,
  .ecpp 27336375595742915443792873110030444268105028005404957851668666884682439885306779461009909913454949223607251155437593609962970678339 611643615980857163538402390938677153659909495772582852240343546532026829949980849001831722104991596180446347276905142104043911745 407762410653904775692268260625784769106606330515055234826895697688017886633320566001221148069994397453630898184603428069362607830 2 20250954157366840002303279103212354650494804202929892054136681297430743549113146155184956069193279887190739326750421913070184497802 1891297689809941378 1617 6728732859878823932444998981006234359641912326660013529702079024135438665123487112636954325341906508026516975104327826564490734059,
  .ecpp 1007846561695966506778484413801256254234024840963621129793941251739611844801887686416753609485896190048223931692749606715399997921463899634713881 290122395823583574093744369037706826228796960239186914814614390747793077174166551512760267606324974849559699748454516677440914943366748949936704 193414930549055716062496246025137884152531306826124609876409593831862051449444367675173511737549983233039799832303011118293943295577832633291136 1 190789562814040423744141557475214747974560664804081525889366649523281352208698477442502864645314650563325501203643088466198517720466987698610693 36868331654505 1618 606629584890901766991883955248791409919350873935094279451708768538997182887997771117910647842402827936903168616425943432239297439657279469833999,
  .ecpp 5051055402371521375521284113360848762408090467426664848327201351929815871712583563480914591158675221127607899790546855618478053766849192330406494021615309089 3172779618696750112254540008452277398499531952404253780213558202231040577695041982270702300916430260865995572024432967832877896930072580454526398822282457537 1379143793499574862607728904086356285228175625448980045481554291331762125675779094901186978366229288130999962420138723094366344497519089901432117269738349219 4 2294820727517541183432600614102337815944568491827089460285514387632913651689577152657246234817120194213919175795171458872745048510064050269711139160861980046 5011730549412 1619 2996033573155700410628424997804287575886300187878464848523251002441939306957366640682126074947679861472646831050714628467386064034701330817459329235277364941,
  .ecpp 189426646565698741439374663279243036617427847897985956216066595783049953873330340906967669799703251286745980069381932919951109379324778368854436328006296659143043237982929 49977980442520460720697597690307732838113976700467274754480353237294296997366609414155279831444240603753469274514765779504616008790641449998917586176239684313184938059898 99955960885040921441395195380615465676227953400934549508960706474588593994733218828310559662888481207506938549029531559009232017581282899997835172352479368626369876119796 1 105001739984757054046713786097334843237227035111629417625766097579076357282439211316543045013532515549186066731486464590518913554427544796329057988037881199773106688964899 37502389397028 1620 59970169881907529959425078050449409832248608984866526796931739371544851921091405972529764353671794003490920315571370035769936578794998884000726351953418144659454084008058,
  .ecpp 2517295075427790016600247637834305785771856301602399333656044452783974782627802161211299165020363245318284232999740804602174087226502441601933203525534952729431661459693409352499073593113 762904845101316416345541351020843123529946305204309586855109190295669118835169688409685232598547609609262140855418890812875969981583425726828474748248386367642582021293295211057262554010 1347701588543474283097110113291997344277249637337006169122087611125104340099380512676889876739152821512269504903526195409308675729889764351863384340677241821572275167426666591537866233711 2 287975724025143142977322857593579768730375033348053900278767701682330717007711879674593212134602306280603059206811342402350772829366680047556663282509255991564664603720798991700809120454 13289023065478372 1621 1472059515553169994410528779530853041242376777153291276161899448063962792644572702287807266376749131176976019213442905723917942944232257271513988127371667001975939528923214710888826495181,
  .ecpp 115549925908144680130010033837303492071102199337773604114156110740169213583865334057799456490740509378026497764270537966306544713741499802118394788016704203512885296204493523688702210694380884638719 78363864572964824109415734578536268848323427854123909277836791612775370206382761144832637807735726402711230922285346353844137500765122172444609610514096971788203517893417971150029797306063096806249 90759218351358109449613834331458676589249685015340474223276564655239984665543618782488244035403987394482986536280410224664939905090581382335871336348299382363097443997109821996253935102169026083739 5 79147674077792890189721439784141461783735136870402496111893959826395855946396673966887256690106453790450052956830430334175190016692111525534590699633387557402751033576832054513427846688290551899771 45902416064 1622 16553711359058815876687679554237300565442248244809313210547789645599028560691745559001741028354310150939034244067739637344770533190356484005451334377241189700625451522326357915481143101457332199986,
  .ecpp 910507445071174818468676297168618980689199701591854850103741365526434418432531212168258384283347548562666717578058548748215987141541793699813540357296921033574003661942960265823970127555640421918750020779617507 660393585554570808800944710463162410344312162960865529563506541568601466448594572310103917402752686933057408889759656965431720848981272091302626385986300515190957169890115617879404526937645510509437721172276368 880524780739427745067926280617549880459082883947820706084675388758135288598126096413471889870336915910743211853012875953908961131975029455070168514648400686921276226520154157172539369250194014012583628229701824 2 451335045702837386915812724541914661005312835551080575172695687368070300274107170981424503353754309332862689551880954880870380565516124934001509120426497338870565438203255541682110823546631103083518300806028701 7879775239276 1623 736182219330480306885495402901034729233529938751203663511433617159222276766252588247509731554791150109576460467295137882214471708602148017321553600122818593780091923310100584786054740570745867711828944280528177,
  .ecpp 3181463570062758768303655765193395971840336951437895159065783171105763239801264130230593750991860742371783822329836478644718686296895842011400955506937180556257466660006678952320436118792867066416739538457298060739069616019 2530286815956346154908170667054396796317460967225460477385652112692302927561239308253571638215748894517909940566419655530302580914490260313160993853470506173397751261759697880208066152958069713641383492574225358248616770632 2747345733991817026039999033100729854825086295296272037945695798830123031641247582245912342474452843802534567820891929901774616041958787545907647737959397634350989727842024904245522808236335497899835507868582925745434385761 1 2469086203001406919026357123635273597372462030900264585201197750913417787164295141202343024726584754804541553244939460972656927179066137445798995483671515415021979994917512710821600823862677865183764956335032924981654522615 3494165355028 1624 640455593691975031296774726785804696731509056626847279212660678227808595132596026578149197921300095747946214022711106809592745010916211347707331112642675579642531318123806554266787749940423232557993176549309853128526146111,
  .ecpp 41507172060503192435746035522437975180895514590760917466848764343249037930224352747339203048788157145258778139292402326680119168748426867037700716249310539045992547998134828099698261484569428338019721128920137436661706926585135744363 36181338065607175782176841562924252862917486569996731383310832910397283070548739471818857223510618922180488090167623158500462146668894014991037543740727488388304026903294561591281356052824404940741496269848220538728294661749137184095 10285168023570386376202549201136843514979819516410848433257633825848509403624375398766170466077693566367399347014281330106935041529787054314791457077381479243538501936151431694288150207026460514487757136925434546931627465637712874609 1 26303233162726711571596259670736153341569691435989437112443144042829472399059621602617934821070951334508753094759093316739633262716744202781520165410550302712979047905700801526475721944311176836813659623553767103459504321596565045234 13046565251 1625 33800820724855726800384135877833578156403267639411980054071237054108668788273914824440702840175281639545838605064860941893420053725060493088770283961240803733157079408447292535585508174701328666032985932848095531281874616434156369820,
  .ecpp 816823546837384648258110866099555315597768137763387300379735419855111969982557130407474986035729984817754563971838221627167667465632607918231408107524505267321616007499241669556249859926733679085793724518282707059147090766036052076070443762083 102559586407127482090945591089681359681860778177178288468384809691279987650761774627398761218573835252557676188957799903402805363803533922578485228546128711312212668955187799278328389929383737680428634344728268237735747945488182722158180992327 409020630821964858873964410152760251441737083490700151417758219540077306861868076305690010303341775275995089575889807080259629640282247869515116340569673370856822227773330955556521139881422876602502753965731926670030027515996260988234389243797 2 68023780616106036179932551312806727440467660397951050854695487650000684619455468260561296573368102705996054355790682743356814599346725580910037707558024824414331355800835225530355436198573929195244396748276432421073758409177937904886775715407 19679094149 1626 639642065212235067384597609063702078796061948542834575364368087420531557643997513030936742478340905902533665526860933340224225713067913805593051431440255291590392857187972039722594947684549698064048100648497269519778172541595542745615803677909,
  .small 467,
  .small 2957,
  .pock 269189 692 389 266699 [(0, 2, 2), (473, 1, 2)],
  .pock 9742488289 9742488288 1 5993511828 [(0, 5, 11), (2, 1, 3), (18, 1, 2), (228, 1, 2), (1630, 1, 2)],
  .pock 215257394968921457 215257394968921456 1 4868883085833408 [(0, 4, 3), (1628, 1, 2), (1629, 1, 2), (1631, 1, 2)],
  .ecpp 15386170033847674992312144809 1031569240131168617244661542 2063138480262337234489323084 2 14307885669446974416680807020 71478009088 1632 4521788742100717579526411669,
  .ecpp 296260491379755464704521695127968318312771963 244623497011055445140759203963429810355219909 227411165554822105286171706908583641036035891 1 257088325120908858903205572604076066511333825 19254986180967645 1633 53745894232591255757829602882719382202975569,
  .ecpp 70018557904439049919741380395414258302974668273211921172146784249 1396089720430542338439377844012451443591253540466448907975213973 47609765083246394838787172159617806497710614542452246720081332148 2 45959054457164904289846032221664537624927042619697220838619251099 236341192773784981100 1634 31135688768596211018728317300909816529456409197015582513724062072,
  .ecpp 21700771207718589109439025385518228590769091532816176364521061960457306360315253711 0 5 3 5766636582860514874635525634061309027745651066246580339574108326368884350279503269 309928851110239725 1635 13820839695834203852050007242360064061728740750582519334654492150709245781800274107,
  .ecpp 8617745159695582951373097444020842383280449501810114719290625439063756825765857409159623 6667368833170742440448011861458502253812538672817833192384208773913798782775244884549909 4444912555447161626965341240972334835875025781878555461589472515942532521850163256366606 1 5809920329146392129447004875545560320864465880324426963091342517648949738150124420192064 397117 1636 3089859431418129334874211849769918254860782945018382183269331063616893636214048113407429,
  .ecpp 784149575516096560944965989133448407786125569072053367744430251796803636165620626322774470001563472749 51801278732505660748075151882842771532646734528915219248275725745504169388703394053963085775155948322 330451563482039734645755532221606497972237502395904748245844384926273437906811400846208937700729088679 1 200944608714187636033188927707473565837068670868674949466450536599827172718726722876284913030018222255 90992430268592 1637 95880246835649998908458016205634823961269564820506507074167664506053952431591850527141059546278664645,
  .ecpp 556809497564957021211484227065317352297177087475920875191120598510089662631645565252657173333578370526813948865669 397083647745125613053636472789885182696250969241869651958837969799576852542434708580711514822429590707863255741372 343841697805181810334353888031407792829275596497185910881410426896072582512697756356729628652046664101546358033273 4 515618794168747822378188847923340949316793655845952773928257988154513831164089683103027415643031975262273895914662 710080723054 1638 125012957189343544944657876492389668301538951440173434399265784115593855087830672167265432167202111037488340463263,
  .ecpp 1187150773510036578167626437681912852052108086610994713316532355216523644907884381698560556506335045796647564188880191129569438534636579 924273074411051715666404425881472410604769189973759909941584641048538941454350303683827575034738890514491712701353025940559195826362218 220465125104022284388394138027010656385810097778841702188878975626851412666938741889698197854380911744111953737941953583849651039362619 1 566067853185038222128936768673483037860496808598643069745135407208127226541869972074366570809811746837451197973563375087126426039694753 2132059130998469306769 1639 979612667659610634101882716217820334248904807948702425077297922555119683702814960645517378824707937996655172654945697339352435632414716,
  .pock 480787 1362 353 96483 [(0, 1, 2), (2, 1, 3), (504, 1, 2)],
  .small 1097,
  .pock 1015823 1015822 1 723530 [(0, 1, 5), (1232, 1, 2), (1642, 1, 2)],
  .pock 152927075827474304317006287121277 28754714152264076 5318330588079701 96380184811250926312808987731080 [(0, 2, 2), (97, 1, 2), (591, 1, 2), (1641, 1, 2), (1643, 1, 2)],
  .ecpp 157641773734993817045644612592863514214622660451783 84794156314786257461848935371912921965851422870767 3982179631526232626017752716987443239026728429917 2 93509030829050561831043348910929833323281291263466 1030829713325836626 1644 61564271984982486046975707078167677913525268183175,
  .ecpp 17343346374606632297944814564615971253105173469909519014998931003 1970078932053351590778844076064359654809926902648042386125239902 7094501412904445159834167572248230187575009091735201262416470269 2 2108788605453271245115237364504029229729261965809438099687112832 110017452631318 1645 11369287162412145523465823219564363316992387142604459344136743968,
  .ecpp 6288352584090315096090710714151715498783715597860509535613811906112713058787 4977850389351993852448141513126456333514105520942425644653518784832066839321 348781268379010040506811303350226279235091763396057990590879806996709393641 1 5196499123515550664392904013464729531222917582185883555440175912327468264770 362580118523 1646 4196398640622390010448223946352535844291875374026785105563086676047811867216,
  .ecpp 40410085519761275063140980356038644548729038982600374283351546993888573993529586581163337 9020735664316760067240928257471179562523641502770542192692383677190115663904042048775153 6013823776211173378160618838314119708349094335180361461794922451460077109269361365850102 4 18594982434653760129043968595161367411987579354585232613824834151249921423792062255429624 6426179985836 1647 31338988012901021108186906879327156864411993342861351733081609499109990895400411898328952,
  .ecpp 3248623913414529424268995148761905594756999635333265651647455490592599567131702193821644175693532398049 3 0 1 3248623913414529424268995148761905594756999635333265651647455490592599567131702193821644175693532398047 80391413965850 1648 1908770630758611075584379586619118518390587947559671100007643157777480122751273455379389231189934412547
]

private def certC33 : List Cert := [
  .ecpp 54365905335954323041279959254584543601478741141527202915147030227855193224644284751162749346754489013537572386726229 46349399068924110024520064179491075113850550145857010616220139438715437866152773949278286367332816185313056266696240 25555261867929264671840112736265071084148239433457878878195499099717121671774175431595882258607428904725693431110834 1 14183854560369724613409747134059454918986027083208384418124595495801034970970479831763949642705372497894499823583819 16735056683989 1649 42714435293904980083716012169470007355830917448320728148619574396355838819568014722251533391832799435672379620720762,
  .ecpp 10175151529179228566496518910594681853114194904623826775319984510081509541722445099772521307024938688890998603617219311123269866513 1077487934540143403406922546752952163082683351593469069908667231797392267284547505675366962541986623418932423815883168055879127499 6983343624860220866855248126041401161313676140186172491468885609351810738189306718842063644148268307693440947258683663894020380501 2 5254375603931045547348568567562499015945657037130152881408193329807848870672686530794190696908844015748788571463696725613934161785 187160527656108 1650 1107045076429682596740375585482193417875739516625273324515996433038522816954951764173879755771715458059667333977621976446119824476,
  .ecpp 148626822938963613059770520473728196174369317149800400009864856836739839383674930948403317928928613348664330234150326429259413786798221153453 1 0 2 23614361940587475248750680750260586857673727481388266838356978406981691129051176226646776342355011261010317675830572966988175912992810728227 14606841236 1651 8634943260904652395387899315073792622486032237523647760438256485957904560008583984417567657414402978633937719954068236318504071819563398983,
  .ecpp 10874854945416696277558815286342221012912292304309073535807515511918825259787647233269103496753188876061820515350431626179313257477639857974365316054653 7650126913180539520747618487832801376887370738121857533298848077516228924542208740875830106093685968998729158258230768733628471699320687119034877745581 1475132960314794254645473896441127246954149723978213843596726881037877529765590082827518905144727687311879267055343303762647895307000505421234813145503 3 1903282082043000504793493331019788692215133019563460926876562252964697084509030523814863608307799403078372661751154538397800836178403494690670428166025 73168858288 1652 9230139882016647955670872080782638113442986899085116452412019289917048663361638133046101688994586837760675090104134977352984037692141804099564886577132,
  .ecpp 675390602191419634593853872266419944973151006692421097592167300472263015191622729289429842455164639135179626217603418749518599560681843981449380202021486760038069 1 0 3 209224697202897781210883375115798539897381366869336726942921570370510957019647483697914755240388974983079232587525413640451165314212486184689306610281738677471760 62105711348 1653 581147252750002529136747272485595605251185921092101945864322210597681034725666693100591136398751664669698163413442923589670769875918012015695638374103237767963770,
  .ecpp 243532739411938355899692068170448763142324696675911333932337461843310259138703757716491023994948177021249829599778032389110865504576155512077382061540131494388876993464445134331 232376210077180838610354631953216984935670282410714733493281884515529242593912548255073605290327615707689246642857625077637526259218128178430838969518940376758018214184621978053 154917473384787225740236421302144656623780188273809822328854589677019495062608365503382403526885077138459497761905083385091684172812085452287225979679293584505345476123081318702 2 212670704612003436278797170919828296471860495118605898402122331627902114554490134715431868016272517660901565826256231768302475754486439239697101665262073674097922568125839893887 360580586436582 1654 107066344821876759036436788209443234390854978120580272512897100007947456861846447949269804417768999620503180213872536538839780369789556986327026292818954286334855896135348951989,
  .ecpp 24865029499737512848104769434333098447470777365666049979866483276911706756150042490150655456803223572430843935141110165812858587788050851355161850833974893500784321005498137034778188939 12132738152064729523708105793995393710943421687474334407802116804658715783425178941353873510439787274920376950839836881450907425721398583507416827190249646950727689089500575685568003593 7888641036173801748909217913882825465434303128077095883780661313907718792516891091754946194985308509083554622739412453330257038365847827558168485975674564767375478450834721902497941811 1 24079432514617890196935723194332762903114307558545261822517751928102474983968413024207169645315604305817164695810303317370247699160378534128841341634168596323075357575885033975337903683 102101383 1655 19080696217968752373421598767254259649347804868878763077266445447323538908398766722490667219602227236668568034604647206407795999931265187336881505714680586059554530329616538054479121764,
  .pock 463523 463522 1 196892 [(0, 1, 2), (25, 1, 2), (1425, 1, 2)],
  .small 3067,
  .pock 76481 320 239 4662 [(0, 6, 3), (21, 1, 2)],
  .pock 417470598624838039 9851823534 42374957 130443974433077413 [(0, 1, 3), (2, 1, 5), (5, 1, 2), (1658, 1, 2), (1659, 1, 2)],
  .pock 3483130037154854442325147 3483130037154854442325146 1 3182118338238899737831592 [(0, 1, 2), (2, 2, 7), (1657, 1, 2), (1660, 1, 2)],
  .ecpp 3102271157319971873612284407686998370803 117868950902484323293919654045855152643 2146760072148304131270802707821902348964 1 911247330105263048075299861798204293407 890656140950172 1661 1839065008908637646529260136069674193239,
  .ecpp 5704633144962599621855597318102455600212704373667300780760299 0 6 2 5698428468186121065867337044367550012303021686854411720454202 1838857035917771997249 1662 1564262750356396538934546556317662194666031128277262377893041,
  .ecpp 6794650106047172622137903102031904603817976809612954598333699320795665853 2575761963896504868533540600365528631765133839685544875026051896146732374 3982058011280060786401661434254320622449414829661348116128601037696376867 2 2747125332631246532392669782230175342336576031961092426645165850232724676 1191075733248 1663 6232916864892621388457027340122598702396195135317888436774972732460891967,
  .ecpp 6367684118447221638774368882508105256647962650222193838947031182240849655606025531 6014095535867795701072996435579340703997369848146657220088723876973722039532026481 1886835651096123254457207996216858717115592348690373533743472190568864807819342477 1 4177625023433110712530639042756416224230889595174710632493841214588779634435746952 937161446 1664 2632283537356154867198240393436348890726233137052849642043488718669645546755661995,
  .ecpp 18906827508086939078158034887571806510527233119685461681309065195368302425691708160454410131 8577638588016181152005611941388198063243887852646652088832389494450424756095080725007291901 18322977397402080153442431219306669715847413981554742513427636459879151454524525923641134688 3 13690897541652673490655375468326662180895413344375482193429296953953285741085108931908917522 2969184268 1665 9694321344004609865686570055431963695221328373548856509829444595346049450992229269170877398,
  .ecpp 6454906437122410705151764952452730685014668706681943195051301032002400434081453864439695428817241362120417 3134021139892214995703618433870060454598155930803338157850484130657634021528505878861518005446145158658620 6268042279784429991407236867740120909196311861606676315700968261315268043057011757723036010892290317317240 1 3202065921373729828989245128744238783352594220442789248727436219791337205842808092538156099700825334663105 341406110272148 1666 6440472340722862585632233566578518444336106288643287650621708364640922705153633270223764217394414673622669,
  .ecpp 24354095440292912988846673840167735777235257240085798562770552325639795376694439830221674528941008417453556069461339131 12242528216729565826053925125325972061849953005005264355371672662166363273005752542099500501701826880511625888471340306 8205339142208450105123008887045384156721518259978419619572046107675219238442856779392109159288766368197649161474674031 1 17096885826345764938648193493834403963932864506212767834485477740998932893504991335294758942813104111129082286735755494 3772958706300 1667 21148496963651110838171577840031649229433949705035232368128220755959615267382428135043455044005148957077899408470888507,
  .ecpp 2208691639813237951345054815528123559888926654875983118185464351044729098274334257901507380795280765552825035054785108733612886260797937860123 1541375809772054906799134055641555443245998669815309628050281256786934209904269047750311421900921034740074722161232544608135506671448311417894 291353326576957287417737765251662442201023561584878712638366054176379773844734612533038487668853767975774803089226660160886042360699561658555 3 1917662711958927544232697898416884100413591672830885280995444618790055489311836641442533252539496344961893403198613753706346778931742647823615 90690768837139510166269 1668 1442155736517541653690843791994480340406306841026975061808321200170458801069840345029900481222979282414027568341190669782710485341796593580816,
  .small 4339,
  .pock 14657 14656 1 10580 [(0, 6, 3), (751, 1, 2)],
  .pock 1582957 1582956 1 1037260 [(0, 2, 2), (2, 3, 2), (1671, 1, 2)],
  .pock 2142956531977 2142956531976 1 2120176949830 [(0, 3, 5), (2, 1, 2), (18, 1, 2), (1670, 1, 2), (1672, 1, 2)],
  .ecpp 163670929073204263884601 19 0 1 93847910866723642078608 76376224450 1673 51324880811280122541045,
  .ecpp 2952564881833797203115373575992909 1708960413952772672761753853408021 2123495236579780849546293760936317 1 571327011397338772510384491872540 18039641484 1674 16626423749447274090623390076113,
  .ecpp 22033425514131495720807230567285013169207097762336309 11514297125851366959794539325406501317090412775425081 7676198083900911306529692883604334211393608516950054 1 1231860221706010111581857698137434252758676337806942 7462469546290491655 1675 8332750772874248838614966063893604530321942228825430,
  .ecpp 39093897695615714320637734817092385003166982664644344022059332641 6558226362838304411747843385191463217585091800862173104957401764 4542457896168277707731445919498571679952439960927245141761653138 2 19472318405879580170232090920584942160443095250229692603522629673 1774299582720 1676 11503361548483622525920240663143710976710923220014494926377730563,
  .ecpp 249279482840064356453997056053667606443097946591297746563544272723551848951911459 139799995649864279493992357628544130351786672647925481048323622954574817328733921 103306833253130920507324124820169638321349581333468059209916739698249140121008075 1 213271413926900837934640031397915060554827227733920845350646370257232770185682874 6376429507769967 1677 214985760387759022870284251135589579733307329100811563377915909219178033151925040,
  .ecpp 861483928995214239693088518074273925126763439522587518015573066259940799208208197277790024203 374485840657661796573196972383695655048462018999880965618430453719532726219512182767528828055 536818536770179277613160820947221745074562492507449816417477991233002083882410854270949226771 3 30109076058500818846833437371639654617317107115160946910530268297654724979646764193890108005 3455895845018 1678 625815774241395122099273191054284442111613563360922467095599585415447585450117055417878785323,
  .ecpp 25578724094175906051580702656570868723989651676318553414793117341840708320355876761011341502955510760658457 12350678924292364471353048680162136664122814941507309287558864620485441555224997805914620830047870540543686 24116447018190610870123027162826543064416282020811995348667470507057666303846074845707841764855894628039982 1 182989451693626912317838628456366496054260754383196421943879993540617974900834219220440542279332762190414 29691469838572 1679 6776312551303441025574293985727844827386288545708037224983689066007953500885377811300164456526297255373247,
  .ecpp 83224814249063844470840692788441333842029072734496380844007940457429618930179261825161966079994173427744546898090827953793 19455093794719537106114036042887227218712574035036735392879645903572018667776134326093521325018037708324315319197469872768 12970062529813024737409357361924818145808382690024490261919763935714679111850756217395680883345358472216210212798313248512 1 2988336886069961340259382249205397159746933113056049312682943239943361113150214159728750660703667185831704555492492599725 3253673402263780 1680 76514959459867441852108039906955094787868192290316496402851297308085299731970227041800714218217131569342444612947529186390,
  .ecpp 236248969359639118560137204624617865430123602735508361316294830562477440340676396673999176973574870375672987279950484314711352996717123857 0 4 2 111540444966950294264509581466402232341534451501838550853177072855404214146164954862481720460751885189708307072701409269716881667873814266 2838684249298839 1681 113233683216777248989895942395210759082210224654272672979867495086746343514769224133396279596789382038230744584154516696081020835851677470,
  .small 2741,
  .small 1297,
  .pock 464327 464326 1 290066 [(0, 1, 5), (19, 1, 2), (1684, 1, 2)],
  .small 311,
  .small 907,
  .small 131,
  .small 3709,
  .pock 66763 66762 1 35935 [(0, 1, 2), (2, 2, 3), (1689, 1, 2)],
  .pock 400579 400578 1 178568 [(0, 1, 2), (2, 1, 5), (1690, 1, 2)],
  .pock 1602317 1602316 1 1228443 [(0, 2, 2), (1691, 1, 2)],
  .pock 157027067 157027066 1 90221724 [(0, 1, 2), (5, 2, 3), (1692, 1, 2)],
  .pock 25672041129697 25672041129696 1 12668730156322 [(0, 5, 5), (2, 1, 2), (18, 1, 2), (1688, 1, 2), (1693, 1, 2)],
  .pock 55267069582699438385809 55267069582699438385808 1 47477004430533791484915 [(0, 4, 7), (2, 2, 2), (309, 1, 2), (1686, 1, 2), (1687, 1, 2), (1694, 1, 2)],
  .ecpp 27995312719627821043183084338046246287633203 7444146939595709401330358360418715919537842 23626306439482353629675628465643308138114030 1 6779094500344037033997358749326539826307716 506545994405162947699 1695 3960804427405313901295238686971070625623324,
  .pock 71260405998171450647642070711850220710788280851106643 71260405998171450647642070711850220710788280851106642 1 50586133487372243575423340988099132962031707156700203 [(0, 1, 2), (1683, 1, 2), (1685, 1, 2), (1696, 1, 2)],
  .ecpp 212936981855806231189138082797172924374343170515579044647240190423 85810023890118205713803212652078043448421759144701629528767400429 73096431111254454523539292709753887120396026633426387115317811007 1 154890864844080617891928858226541166757604557120375340739720873982 2988152802010 1697 56687746026783644583025844172865002001386498882647595033462935768,
  .ecpp 8265891671374894806313357686094996930021142045385386645112025468191952143722519 7376123750773636942309663526230772673047834107518289048808536958960040549632433 4917415833849091294873109017487181782031889405012192699205691305973360366421622 4 2845210936756421373703647724765048904799006480789010575525656966582900750381909 38818487983324 1698 1813310211729571194588830163066151594739488905455576489683692404708305645116059
]

private def certC34 : List Cert := [
  .ecpp 64412110990845186631786101644724273806713985974064671547083192435743273729368974280209613 41163198905586099253780524106683012071736191861648621510629033965297438493093705466001137 33413561543833070127778664927335924826743593824176604831810981141815493414335282527931645 1 57000909890825408333895338913758059683435266765300548665510785615818275952195480015479180 7792518164 1699 51374405402537589514527202952540334048783366983788682314201004661935808450839081051792325,
  .ecpp 433515679679868107499272984617314215319343986627677565381117446785029774356814933124142236684709575304209 313175087100405783914018920760474068420358998687174794973523279668651861184282980047477550277702198730131 64278164840314486776254952301211307173791336915557341521976370850757982670583675656937621290231607385351 2 78537169333247270765668400479352578271945372196295532966914911335750060212380119977781636916483876788157 6730344232026228 1700 344530254976773262788901670294351615742657554317078108663068708897858168298217924400815442029723913017227,
  .ecpp 81665376808992340744092935356936542823393574105379367371032259794199530880712077567942295437420638731629990423511 14667188114953206878650219293500895066011912959881722572825120222555644511739844077804673336388826795027072810835 29334376229906413757300438587001790132023825919763445145650240445111289023479688155609346672777653590054145621670 1 181098726758077249621389242396665700165797246809641936092403293464947527391225041588628359743948092405231934541 188379292 1701 81475143929930354340201910143929298591348835364128257280999152914749109683526850127497835613001283001252994582456,
  .ecpp 421469322044376231499700176280573628309072757889000771750477591344629237506310303078783333544034917762628182333695235865393 106683942006111098219838191143379464448866545572154910395393312190497524072013540267358008425982198717137838780029199473108 211612402018866142646458852855777519068935283011103530847088071908541428550112461204499783465333105065634619964584544937203 1 408263516761742989855643525566996787772596115948487925295412039562614359774801314610208619222011247373908292357343958166534 5160930354 1702 4141304701650932913952661149085620033794942323682263079408817978213052531058549341650765965839861617093871552188298476095,
  .ecpp 88563848873007848266116135479983359698691131574254324433607828389107311448947620017584424428722831659100777299249950683178418765677037 14217412651397598836486475760267322058524736403576117088439698580057748376443262192873467139470405025927470329091480492318631507967500 77999116117202030626059391333678669210493736254271039073658150366148538801222762935554239138442427807303811971621941111877121187741358 1 47099370419942678478834910491965805436777120382836958562690567959439448924959982429353904249779343591870828840386752732132365836345723 210131186876 1703 334266881971102509346158265584538676585691511029312556558213591622277937326237254747124902976366949673877836603231825660736678485891,
  .ecpp 39633363350150665433335490556348985189574179795039333969368895830540407820581547578204201061028307874718885735558275776690548029037838075114147 20976982203541766997882032851080307735535319678884465680549998880098623004079155802056467173691326914524327449119826179510747145936505365562402 14758188488005467519397546949324081917522366306832842917610366563284694731911691876673889211245666594459474686973676313784146851569394462378487 2 18571234471197748512427899445796164692776801754905612951332269011320024624005905589633262887129994288891686524842783832680402918904502431004030 447511754 1704 26067954672424648747418275714454026362856707608991209118700664509869921066793764684858518208396108564633101112606329904491651875071737539168926,
  .small 2141,
  .small 3037,
  .pock 3709033634443 39013302 95071 2293519473580 [(0, 1, 2), (2, 1, 2), (1706, 1, 2), (1707, 1, 2)],
  .pock 15445640034920018191 15445640034920018190 1 6328918132424003645 [(0, 1, 3), (2, 1, 3), (21, 1, 2), (604, 1, 2), (1278, 1, 2), (1708, 1, 2)],
  .ecpp 15654214612858431571137939519733 12691821495026223741349312746043 11704357122415487798086437154813 1 13116674147885699134354800540384 1013503783428 1709 3474737394820260232106605341700,
  .ecpp 929387521593470780307413082747125653006849 383556754943337147428456192879766142510523 334382812001883666988910527125949970392238 5 204702008806599666458479557586414927944846 59369795584 1710 338452012313726877119593111183430714619426,
  .ecpp 418996541676221125810220204924953214442176765243136407 147929261661236437382201283411099590277983331121455721 377950535558305042128280992224035203146773397576394752 1 230813650653906460936320989990102279217466566462120458 450830823463 1711 302069685552741744165005604707401386146792865524140979,
  .ecpp 199908831471284622944655777049319599367232545420931566034048805331129 136499631480067454316436308945921635172802396264981055149106551295890 24363477162950095229405613614174556992790749036343514754721432420217 1 3889749826856250404207993340185553196326762350025335058851081768239 477113320963312 1712 127230723842151580371272603801032751836028129552404353690094868059421,
  .ecpp 284577071675392855800607320204562821684310945569193853149934979819751642669219 48339906962804036894742636509801960028835290127618762172815799829883746152677 254171257067333953060061728816111161161321017216287584997044386319679423316382 3 80734947052120053061966744964619602759888692351348264186994088047193407206189 1423534266 1713 126763549859242857911809409865888458007355888750534469600205829857132928115037,
  .ecpp 117903454400041469497696465412588334909420262189720900003348955373845519509387900267232461 19237229142064665090289580874642649667107812904869631399847366645364975727853117430839596 52125970894723599892758542387291211414545295999820054267681229554858490321698045042970551 3 114970272873914531337186574765668758283450708616959460823128272877364400871706270531534815 414311152005 1714 61083689969261741752283108504725950255992185601446110403812777640618588322231223087811600,
  .ecpp 1321867166274256930716548387142918716081993553214919575088577946770401736195278159648611984154774180554297 271726521464149313764218935298591692146222973046237717719603051721463577050548275544929653388230772376019 621773403067518519414995419246700700124813166435798336842594683404442963432124903579490430310411908435445 1 326772402321603441203429632658108565917033975000952712040068995789547197831899426526405230346145997043578 11211437128798764 1715 334127617748192647822562685258768144515246274794747224756710124128892617287458869764025360060027750052272,
  .ecpp 370163850532304756278332297227438028129092540800004804278717471315798848624589324436546210177879435943911788747577 7 0 1 307799548294146010611897933803805816779087882923292424958741962932891611852361594611265636536598076724046038036092 280031050 1716 223907007040162283683989314403124205618664943251234377718917326042611058327090503297328359081453506081870986578716,
  .ecpp 24318628923794816260654214080487552715444455973419770355967104038285651442012537197121315190541672197442633976514903719553343 15160613376040868507968367832550781834611201122544484490294162350886193730875112260689234680653976389446784765804799971841407 18213285225292184425530316581863038794888952739502913112185142913352679634587587239499928183949874992112067836041501221078719 2 18204760341988593538024802137599392454624660027091148153892846849624494689710289001790695473088302626591368477126513512243357 65696930937 1717 10073183219750365144814782878686856085202447245300117591879915544107067026199525869702644627822584359996337102774566202289361,
  .ecpp 193332823810173668336318130634953503987845343166388205173090404902506586319327403656856050357813467551002969515793810097473940031221579820057 65296110208255299369714536345457381264403270359842197932630879574413485760840559378278363825412978798554218120881947270620837621949984039879 130592220416510598739429072690914762528806540719684395865261759148826971521681118756556727650825957597108436241763894541241675243899968079758 1 135204484179739911041503070265197665312286893851021786899091528687457648604597154933196944786616837665643049499957288607952835727675845573298 7949988645165976 1718 9186379036074974618556263558681259501514370763015086907688099521765227345126163803562187496295590980997694781154710565746019130989955126633,
  .ecpp 1970422383710927088727720553783734359742866754469073215619440041356099230422129435546975752862302993224436439729921212951777621759552772518944005216731283741 972615305753316580843694201550695747449570210077674531553757133688488227220840302874903512096472526619284014646427314090152190709262508995433953764918997795 1953627868908064470700832453328839116513715864926590447278156192036684046435163549015529933749397699900524166105210156437462128198867602833559940092135758307 3 548724561467907812358916014619826022300141569449166434197954748756115593130669384092907718055381122733930147274361113414684477175768385281286878940494540444 10191866776050464 1719 10544146523994500704077324570856860224563436067101017412929955551827983612484467483561245655150833412232497697240677645863816648243364654097310365490568567,
  .ecpp 108721166878140567968178943213267744165362509617416424839859362798239183323786923013703509969929308128912227855942034890869864732008172513793617022938752893602161892026166963 78817584429648304828758258312726421705652388451301654984878223558048883222354018194269900222089940347744341284614528249471592257847216324838049885687872726461623626261588506 16304667327052013896445857804061699748647422428395628376632361439286194373640371124945430158083524188858818237762340536024439927895420045294160916145664186440361786832336683 2 92167858733240142168965782133841215311517645281477994280316222761823583789960445128377470916869575867324023486120426564219742733549980224266750162528490256300266616361364823 55176579284175764 1720 48315511696582828867217630151948219612393502286378575743177854952462133303954121534374222567741142492143812235366305116681534043729617063894402216804368594265646434050962568,
  .ecpp 6002926205695637618016476533800224390915153494290799900705231094627273616118608678382508101359158291593323979703343679537106456637622512921379492131007686382575851700125846085365558527 4507079275512283075057527751731415604842084481337958214896010991946147979823949186503374982392918013997452974899713966729772153078950209959642740052535530760907976979209630460363941284 3004719517008188716705018501154277069894722987558638809930673994630765319882632791002249988261945342664968649933142644486514768719300139973095160035023687173938651319473086973575960856 2 631049661325547714478914184045672391929188954216010001849928390453640727624654130852086049411734833409576569398644992075035914545288209784689909109930053599845407142138878040375101136 55213960428 1721 2959761848535911717645539381537839625350577263626971120387495382879066635770044211997667876938393405125787033005560062466579270696953476667687280593716047493589299224718519235813098082,
  .ecpp 2113986410507046681009358456580187066818912860233788245049393356395941395405585802038328940985522300656954055734113318802210178310795203806471228908373792776400422721723255823375352540042860838346943 1772965108223644670246637855247691547660236912987871424390809465907677949997386366564302934032066398601420617271445471083754958976753645335387308740098030052260486120427385811489915953702235599297435 1431943805940242659483917253915196028501560965741954603732225575419414504589186931090276927078610496545887178808777623365299739642712086864303388571822267328120549519131515799604479367361610360247927 2 1467903234232335861505253608847778740826686871005338615416341885881033532093442315036219707169416316244211151285281235515530884001003527616989366606302693060591648093720379403342301431648299763903417 352159319983190 1722 1177015910864558343282530262166377682548545444191901858610947524445829552359955605213023608711420609708039621069906465011002229703305873823545951036227774514871863543626544986610602881670998153995103,
  .ecpp 1101702906417961985780769852381602735122226992401497040294490454192434699831412113222567634953355868553951745873595758276603617646075013205458973907653976782475417457093957483652034960155203391539352845453302161 1081610314832011080475006066024599190168379484565671405405041372283079233443998764131972420573945931548776021514779369087967964712921707981898055564911029795423191100077362071339440427377569705631311579746327924 721073543221340720316670710683066126778919656377114270270027581522052822295999176087981613715963954365850681009852912725311976475281138654598703709940686530282127400051574714226293618251713137087541053164218616 1 403226587975041254281090677162017214192259140407747234058014748622393224322508576578221380363727544428918875800536979408980994295062785886078695984163188032756910314724023828509314830340522674990316168124927974 521149474255 1723 405331330751478924823321061242231672755040964242685276605776934280594901968003007055991687550762061742476575671133379430163317056424335009714447772725435871914953553274575728348784219448460205482999246397938829,
  .ecpp 41211157144034385632502400317901237178512683092597479055450099337586028288524970177239565333252858283350722521743456142901827678178441226900242606392597520531121318974926555831905212711298333233540267131709548203827003 18119634353030383879893867758049382549962655827737391524507348054495016252848892289624406703505854299181521100356713482055337336042742593156281892784945125159708721925840109645640870101406380793463018155894712257207797 37896564852051973717359290450032922459454435467849015051159830518522031099973513111912397382425425160025602307723436690374392340783137199841790059177459340389985402226095664804822897705641285469130779918429465744219397 2 14622971690897259439602708016137439329941037494852129373216672264950163493591967693436715774458293109786745739034873655862060109202793636099808048358286856795600878172419939422523196434140651060769854922313568703599954 37406779 1724 26130762592854906208641967424291384378828325474695226991959499298675113304270231669846357655539648665646724808755454664171631427108630545859509133360787966332824871559911433358473585729798132476789508594904278593311172,
  .ecpp 48695087950840572482573380924739183590870355935495070805657628749854697443718581430137364464653273377543932325223704148603660994799885164550887696945066934527797123383389243591614517246297569472608856244815803855344333407963497 14450128438262153050370084946671850996120969886774638950264645117650872372616048864526731947270276812331331367689923989365996269815625904319426284666233930559650199312894185152657506171034744826423248616349202379208918419054451 25865114942454959527771183606027628527704098569681449568728972995052147396316893053063609453064609000735531686867850709111884511477045657729913422092511598549032507336392537965643176529455686375151784492504736204587390082024133 1 47066166131402593760807103742840535056746024205651141978102314314177533642543950700491573470380173771122215494226580277787203105125900313684856822615933032114638085451093459912580249620380691391092065979627866092383684000868042 1181599628 1725 32410995329954888660759255441346000903742223147399678690369999271461384314920307366657396731850523029488843833542034995210102334143976603654646765825841914741514857531769796899866053101960781392793902565636617117005528004459835,
  .ecpp 253385978167709016757227778986080262783089957503471663042172445571229347806485233557875585644190862259971824385132804907037470015921836708614300348040711204766845950434501073505815518564256113624894790295438526464859054988783055613206038521711 173369353483169327254945322464160179798956286712901664186749568022420080078121475592230663861814800493664932474038234936394058431946519853262416027606802403261526176613079681872400091649227867217033277570563202318061458676535774893246236883249 93352728798629637752662865942240096814822615922331665331326690473610812349757717626585742079438738727358040562943664965750646847971202997910531707172893601756206402791658290238984664734199620809171764845687878171263862364288494173286435244787 1 222127141374720096750527491873075625580832437468979848544604724689816674379685302962917917664536918880707710378448313978834864051509023464122234407384890536557919516359311328025905155557339338028678255692050076953656403971131280227679502143037 5203522343434541 1726 42132249178821674305611236401888660175497595845070786943106836414789947294153515282609975526886690429666314086564110911136700264350302252586019107344232433572269266312541390735761577301566869248165045239636362345084873197722853766791600869108,
  .ecpp 263014645338081959394002434587551312768847375888603586237774998502936063023131672433074857898670115025850753711767851493503868182178181196725278132689003439253260857439008311851836462714716266596316091188783804574019664898113271184495146537818303 210752234996336448498297493242468369781307513006997811521890668219634156441769298197642337060803578404719064751642127537083610927147786335065358565334575509957407928697301512289020876248716330978941181284955274305741607957967075979097013818349046 52829941551530312534197517299128475597922550041797345602002112645444083286802307987403272074312347261195791930505467860221117890705797157801812999326715860220518333318531570908735096594238798453855423793708914679154517005940293591232960366293263 1 101748266702879807507900228934723869964223005483989513846993918347609247856626021266578771873578275314328919096838334231136762012591872280066483918154907806207635769831182393699278278350574883888009811836055572681613548281298164643028025369677668 1038 1727 189121562605992646098204706186770835937619470253757197471155196655078043704222424842748789821615952821014266025987427714093302376594962338664088160433167393462394221975894059876074503290917435380811520472966947999061873310980126984084319338242527,
  .small 7487,
  .pock 3923189 3923188 1 396121 [(0, 2, 2), (1688, 1, 2), (1729, 1, 2)],
  .small 1543,
  .pock 2458481 6320 389 436007 [(0, 4, 3), (21, 1, 2), (674, 1, 2)],
  .pock 8678437931 8678437930 1 6196668811 [(0, 1, 2), (21, 1, 5), (296, 1, 2), (1732, 1, 2)],
  .pock 21050384331681877 21050384331681876 1 19412453691742154 [(0, 2, 2), (2, 1, 2), (1688, 1, 2), (1731, 1, 2), (1733, 1, 2)],
  .pock 991015635069920296149037 991015635069920296149036 1 990114902572200783441962 [(0, 2, 2), (2, 1, 3), (1730, 1, 2), (1734, 1, 2)],
  .ecpp 991708830980670647293191537741506563 769266262946012201026305348517563954 512844175297341467350870232345042636 4 518894481287939236706808098970829488 1000699480297 1735 760180505327258827438901164596422192,
  .ecpp 2536716410463973437668746187552264980670713014151 0 5 3 1744161092528558056762557679063354448852616178008 2557924595625 1736 155630662635900927349300117622293662116202667697,
  .ecpp 11876750214571527894757169896493571465296324070926174117928521 7722024404899466935718893562494444939290255685007511591920580 3567298595227405976680617228495318413284187299088849065912639 1 565157745007487007487649492069600694348964397737989783267651 4681938495600 1737 9229430623775087176367653882065506403151906891389006810831300,
  .ecpp 41986244721235681123242843189167188103953371969227519245564662753683502149101 32844359998417480084559996462290030120513989545617636886308007759177071454412 1806235276654292322837152093886185390065280758262663269512680925219259790115 2 41717653521675998878486289927388554214447517141182503933317647546101560948443 3535162730771500 1738 3941439581323064741896981586465644561774704827085930879743704544735809842522,
  .ecpp 2987450346940246899179218240318690562251299358587035668657278231663492172435425046747417 1693273189619546006213515136573351090460464858267116906752994827603698700459090327030655 2124665575393112970535416171155130914390743025040423160721089295623629857784535233602909 1 347957672925693196735259606630838273521864921382092014585479870211706807871581608326905 71153073269 1739 1394487898211930369679775224811779491396070124129945919906492947201881289539970555221752,
  .ecpp 24883897624817654479785689006163812636357173583974378492770585358928237663963796752882771938746040224653 15256084189715420126464933524968298088302170298893520152848920510064351706277575228636781397111562622523 1876090251537728591048059347924261180082389004604220604309085220400155249530451234796930285159028340131 1 7174916299261605668838404300644528012297396634494550307304507160345110088497465018365685825626977836597 8329476555251804 1740 4523117938036796006006224899421847286298431464545211168096051114956694442894715948617124404512705975526,
  .ecpp 1979383990197638911114805481836771764501403844382247185791229529646766483467657293901327552993155392680621163277528297 408444315437608029277658274029810046643146825031257355798190220403301020398088013027258066490651112775366271787426472 932090873690951656556707343298797285929232498148253965795869990151122841421277773318614561991485872743784568950793747 5 1678014015632589399760216329540370252484895704577169977386257313439240687653923631797573576571478415839106064981794751 79544773091476 1741 476217726022731293836587349442951068937586352295559751537097627343399918703384898429838795096987632833334148027088844,
  .ecpp 1722772961959671929250977218310770377980539614485559672792549876655857055733605660110544953236405417093749827773133445149304692289 1371268382241770507212875171339204325674482160528010662083252202504695145051763241151023035323424797970587759735395349301544266976 656675910596022602823493405213718926545784700845517513746677356169053824462876258336290987387964333550243452854733479576190938258 1 320878330667566992565142518326160106309592731082858768337265927496373147836244724241215328846527981893356585831948336070486201451 870358136921 1742 1618299160338644543434007860603122346121223514940942001288448514075740615434783633124359502362215964822053417199517600364166147193,
  .ecpp 39633363350150665433335490556348985189574179795039333969368895830540407820581547578204201061028307874718885735558275776690548029037838231466823 30368950129175203043691940617549572498754981940683925009981318071375051551954360994845133471731850861247054724070030005861301453490396371199754 7034845636066580218016130226250053269311928028776172016864580104069898427775724803828688627478464615925074570860594745010684959314318170310895 1 25297135591226638964406074296644489024395402712108414471238068253010701375327476769730408933594845438704731544643539132237405335366231924451693 23005563835334 1743 8499650396457204552492687245139307717210798695889907999940587855994658472270430146333661616098376201093828833627548246594155173222791647791423,
  .pock 18379 18378 1 9792 [(0, 1, 2), (2, 2, 3), (1127, 1, 2)],
  .small 1277,
  .pock 33203 33202 1 18403 [(0, 1, 2), (18, 1, 2), (1746, 1, 2)],
  .pock 464843 464842 1 258327 [(0, 1, 2), (5, 1, 2), (1747, 1, 2)],
  .pock 101201659925000895137612143 3621064510905462 27948041141 14306487747797902224300772 [(0, 1, 3), (2, 3, 3), (146, 1, 2), (1181, 1, 2), (1745, 1, 2), (1748, 1, 2)]
]

private def certC35 : List Cert := [
  .pock 404806639700003580550448573 404806639700003580550448572 1 229390429163335362311920858 [(0, 2, 2), (1749, 1, 2)],
  .ecpp 402412182210765131142222457772863576464730357993 318335206987756634328270935160662539651749742699 122155598134070141762384049065526787088128307013 3 153500726894076265846815738732926272836133089181 994084935239666652560 1750 198190352048619473753300111279496452489474102229,
  .ecpp 4293575451264419201476682358791193596555570517773607879720769124927 3543903547075393626615674327891143920966502649590914440404444357033 363477286879527551447761469527296812406820784573427122092763523638 1 3933040061702641005359167880468898984302213260333737732518051227211 10669596103369555496 1751 3904639382224590515205963406287385126522427747588973169098809266145,
  .ecpp 764363858345390928304761629298763089002870212325012414322847685889209649984642833 372850587443699102822287880135714737819783233876831979775686394266476257045717750 745701174887398205644575760271429475639566467753663959551372788532952514091435500 1 140289835422169291366082574738729326105284938827298496245334197451122069703395348 178025020643411 1752 251369933056148026775048412932078937449616941001692509404211950161705830450414718,
  .ecpp 161347172838072529734680966588821932198066552615693451989938791960326798317814225338771805684253247 52122327193982132355261748096352913595276879290952702516912427137280148488927568153227195387373777 34748218129321421570174498730901942396851252860635135011274951424853432325951712102151463591582518 4 68903992802226615539348034462522257275766521539174827638621209052709532819243037054305827270512855 211086867957544168 1753 19435617586118353238259282400144935297102006950611336744307962590460265025737845562221722525722478,
  .ecpp 13828242022592339649077620895950592106266616500740324583106953145896241546111501355593547759026141277499369 7082097849196889825220907538146773002701492490287971538789220964112213233310014857978169694959031502559771 4721398566131259883480605025431182001800994993525314359192813976074808822206676571985446463306021001706514 3 13129361628990493146391878705621198498906688851129010777867145766989031032196884946469092128366182068418268 85704892 1754 13108347280816426069470447054138518672733262483275460668956798053693690029227548968778270626346468887171529,
  .ecpp 23160223850226992132502318644599016127268010537491420237132244874616423509320186832089080532299315514776673120422877 7772685194223841879957084590453126621096491144366021033128125768945392305992186954059769985199626254925970051254001 2643505642222791795775339905737830119039318013324221298460086067055048571549520328049999802833063168309069028197709 2 5897310400324613600473430164889235797101415251472423314476960270139709650531506022669293812457008711294728949706260 1674849472 1755 11298396476735650055873201209419595115498064234584915807815532492458661973219532745420955039476764034803411040710375,
  .ecpp 18365872231439202945137278666617862996794514212146396316683977761455141742437407835541503763371948100493447620465919900151 7822803736219518952227240578342703708422313096825538650909981932372092694453643183876616864175237237779722515817823138670 14513525525584998777679447352404813535909762881712358701077252727333349026972765065498348222750527509233254001576889916561 1 1324488461920875651212185259145829392766455409350147042838576396465430680268376445700672608827682519931920721944684692517 792992 1756 763406586828129545412565677025564829482471302789159394546064499477022826156050511719655875694741400131157748846648610822,
  .ecpp 303833441251226334326684054926228316456005500496905523010095860117203546954792618569092376047595416128824738587638313992234257197722209 48102384665049838853642583842361185506509412009995608922701369523805465999172739095988641115502902446014035464543774098535045409062141 150195193376214595375589578226496482743732021075364116759746136429771052690738340991188450815291007184886434348228800727767494867974228 2 184488069984300863300788171957426929872630010026506672070297081935463800580872814237599180923224295068142360460378803887804082760162699 16543371173579 1757 128135795833970838884735725716954672545077640078352038753166991447948797847178074787501756900749654591503005923246733684144608260176977,
  .ecpp 1395152804294553482700956152542090981810124830769917999331596775742116937439887191777508535337108076100702387503976119620534541265005320086317737802329 1202956429880975678787064265921508181743406545067458293425001154902400663064342870402328161927141999863876285310631469079604371063423872388356110566667 963287325129374892003112732493401575435481107748412038211349470404146636167309422619169637869635745695748039769693123636371927412627004191269389970016 1 361892104786866836367571645350670513956112353951975573368446061959904673723654687296061560255789076417966188464508959393157126848898579151748498004703 4591834258102497 1758 1305757652974547543898937057825832432700867232034601558361985209109559757396880745428086275441869009784879244271815998137917484180254555517986396924927,
  .ecpp 1081213530912648191985419587942084110095342850438593857649766278346130479286685742885693301250359913460718567974798268702550329302771992814665439570088539178918639 1052770927611949062845255597871245463300679512508405235105261386870308300060701212681694423700956532528079711732983344861748871003237786708164406392148925987662120 1024328324311249933705091607800406816506016174578216612560756495394486120834716682477695546151553151595440855491168421020947412703703580601663373214209312796405601 2 539649226916178234219970300729894830196755044003704265407932842788879591118491987017218121381438086964379947960370105976694491033831596009164719963113528448276425 774978574092 1759 372424748474717088785815919715527833613185958389201310751201688598265125406393642165290613147745134426369462791219509327922607241420013608614110125988915790115030,
  .small 5737,
  .pock 100914983633 678224 148793 6504009299 [(0, 4, 3), (6, 1, 2), (75, 1, 2), (130, 1, 2)],
  .pock 2196111873821347 2196111873821346 1 2162142903683576 [(0, 1, 2), (2, 3, 3), (18, 1, 2), (61, 1, 2), (1762, 1, 2)],
  .pock 18320695098453374965176593 18320695098453374965176592 1 17002802208241837063471983 [(0, 4, 3), (18, 1, 2), (1761, 1, 2), (835, 1, 2), (1763, 1, 2)],
  .pock 555117061483137261444850767901 555117061483137261444850767900 1 507368282293017548871956221148 [(0, 2, 2), (2, 1, 2), (21, 2, 2), (295, 1, 2), (1764, 1, 2)],
  .ecpp 1488923109157350518330719734264615010839179627 1040664582483195524780205411086181879580802264 891245073591810526930033970026704169161343143 1 958071518988935094284384131418065834657491673 2682178611443344 1765 1363601162501087290950321046570308902583130052,
  .ecpp 371633283442818869055864744116483624493947046459221136667 355848904625011005931908238074668943868768308115635083702 113354841935734380935983910677618087747863189924016343579 2 278870464477261464942963157477898895053217796705357127416 249598707386 1766 354442243269329618242858273415409449598050280775740838569,
  .ecpp 4658335822028537689513731265569626615081015516696909747621947681916389 3895567383333806371932535502786295941266580227413205227543500108269249 3641311237102229266072136915191852383328435130985303720850684250386869 1 1362012261498186367253438056457036952660671786869541311245224556338480 12534764859793 1767 446058958441023960129728411890613031803956708607339187049626231897995,
  .ecpp 2311540729096425266523800780244445359519710827194631895391845310014658968855550013 4 0 5 755194250617477586999701826516346589103891259687539959010990840878116280000315879 496215991592 1768 1606321309358542014965663263611469634853270547140414788336704085178773799583382814,
  .ecpp 6396306746767014656721280573153470186746974954369695078509706043522410725365318029244850324917 1079328858061623144490921810532346158226030348569983885814214566501374938924909695985208126333 5703309641926840630468749462812108335466023767673108566758756784350107068810091614143511051722 1 5913997501187274504692367024754478800917381802239989993064766375948529643339721582201976069253 2767118340704 1769 4064221217824597824770106444988439285804816561911279161568368716463964105160479144979848781757,
  .ecpp 1328030319101307137553998562910101437534376423006156867693799122460580462119283914608698422370904583833668159533 790237182151820475459866454200489710012383415453239518461306521446304919450191244125404780454114039347553458124 1053649576202427300613155272267319613349844553937652691281742028595073225933588325500539707272152052463404610832 1 450058503205703443586223009040744737957698282088203994821562322578113269827663369544745962301450596589014761511 207624551429237547 1770 1049658293760268998018050725011730952692731022374960017608050324091760990781165149457552626542420980906894047617,
  .ecpp 1721976430829206149648505613996621930263305574363343745207737163945231228607189832951472054221487844186121063766287672411 1081963647382872025361913980480720477011887457244459127948947696500485516682003253197932273298742506038399545022393683800 147316954645512633691774115654939674586823113375191503563386076351913268252272224481464164125332389296892675426166565063 2 536881980373391945980027426441159176428528795205639217346366293022910227945660050612438660088896103142941555077961899845 1296639396 1771 1449911734571755462435322973825583685928675245966703414938458122038226428752900306151491084974068305646880963876337062875,
  .ecpp 11492226889014499836097583903875184510255753625592682680009549887941516442881266174001849001969772691727153424867379148084315902172649 6978941313919241177913000905303328680775752073875886927507994586591180436136807058364807160747809296367372440209548189235969478907761 2479822297654734442363450900936494980420165999975500645026939395089935323675372168122154475343354080649198156592351824112214746470298 3 3843635928932156117553781503302880807285744752929996439264047665463096570966135280295802894926580207779348947822714669963223889530529 6673858412499 1772 7032891213338815759093122578907553750014656500611080715332930432667720067280819674390440926058489672607027501966909150727674091417866,
  .ecpp 4109266378488062431228061757602275200488546350691404731331209059476699865525985814512330794573159713192993537023560937664480427471312780362553362123 79874125091306087447530732512617872733088336625158387478090982283599905863766115904877289120900045886019140495476400340385121269636122748310496405 1423004876223558202041041074209170315318241007980573835429130341347966559084506015440695124271653268321677272671504579448416890003528341953058118311 3 465811562514987528337476862023351724407968518730800044488887563953931997389162292552015733083386538914134475359820712226803532452881406238286906636 357569200310180 1773 2344006386867796067428026346769598054151905677920816466435988805545588031319416593362449556552723452202282904720445547012866108485303521820741927417,
  .small 1433,
  .small 571,
  .pock 135899 135898 1 83717 [(0, 1, 2), (5, 1, 2), (25, 1, 2), (1776, 1, 2)],
  .small 347,
  .small 277,
  .pock 3797671 8310 457 818298 [(0, 1, 3), (2, 1, 5), (21, 1, 3), (1779, 1, 2)],
  .pock 47440506133 47440506132 1 26477932672 [(0, 2, 2), (2, 2, 5), (1778, 1, 2), (1780, 1, 2)],
  .pock 189762024533 189762024532 1 107531813902 [(0, 2, 2), (1781, 1, 2)],
  .pock 25237294565556645587 25237294565556645586 1 20378750860628156282 [(0, 1, 2), (5, 1, 2), (3, 1, 3), (473, 1, 2), (1746, 1, 2), (1782, 1, 2)],
  .pock 754539080716208167298096861 754539080716208167298096860 1 168906333186851953841313975 [(0, 2, 2), (21, 1, 2), (23, 1, 2), (1777, 1, 2), (1783, 1, 2)],
  .pock 119217174753160890433099304039 119217174753160890433099304038 1 16828510598884162511184242952 [(0, 1, 11), (674, 1, 2), (1784, 1, 2)],
  .pock 31775907324357997414257422299946983 31775907324357997414257422299946982 1 20386612776974306365207003291814632 [(0, 1, 3), (2, 1, 5), (61, 1, 2), (1775, 1, 2), (1785, 1, 2)],
  .ecpp 1388820215254599787194685341842649190513027943 1174088531526033151703858188622138186457123293 1245665759435555363534133906362308521142424843 3 171069465180031176866747322209636761312487094 43706705243 1786 31965476323954502578494662186546033193020102,
  .ecpp 2363435830782191316586535563103562104366702405540257734079 1076615879260763796098615584447012579346910111453191732469 717743919507175864065743722964675052897940074302127821646 1 1095649784655375970632788725743685794923418052445579611804 1701757941613 1787 1330748975636925765418984887173815562892248204109894723648,
  .ecpp 9814972427190342857330453877925140050988123064594537486071670767271 6963257649842259297229359962839335514077337733381709453330457897833 4642171766561506198152906641892890342718225155587806302220305265222 1 4483029164857275337166509859194034089225977004983688839588029537767 4152840665 1788 1712715096127732285047727079591804538336244073479399471300489165528,
  .ecpp 201792432321312383585732133942594833102774029167407796575027471306017516602397845523129 134229622547650260481392135319149559966210787214970112660105375146064314180913637450673 156750559138870968182838801526964651011731867865782673965079407199382048321408373474825 2 165513762556340938000152916127297144852149770154936773003308300675834404145819369102413 20559653510822746236 1789 107118369685899896231563821689393289153884494942437867516733417098435920679729502938483,
  .ecpp 216297497368448656514388875138376216539651594961759922873447962556712276165345080105410041719952473 100438403177859510523116359094670028290425447348473633731027213134464383162679053854984404921824438 139058101241389225853540531109238757706834163219569063445167462941880347496901062605126283854533783 1 25516623371273968738649370446472102386382049549482976540390268698856558240643870561313208263714595 1071881115066 1790 94881456511603714077529670269685425619796717455449636175887137549868706825511609256735743277580319,
  .ecpp 128630088967421216215512732928344832129558613702956141015277767301889158648322825220776582368759385000509057681743 0 1 1 90369999680907321736691400649440624982441690013512927189936076503129428258137808891216722829239165994091782008796 594690602213988 1791 68264845542669692818175107017885574844737282779312294925937575887163117648572957742194579321614570309136896173550,
  .ecpp 813756308769870397016550450728330801152820006049061320569366567745713822848574926801535562293318650204295125965085788388759628398892501 344362985486746529609799693247462653156832575625715371590155782201439318069075940018677031987793125399412435751471035253015215809902721 229575323657831019739866462164975102104555050417143581060103854800959545379383960012451354658528750266274957167647356835343477206601814 2 592512072983554257795748667164011233037408773935239875060447581010361517544276276048045851629187895586454853087346470261147404460102947 6326329362766549228428 1792 648522492392504237904115308299365743060804144614805320702565251765161840744075156301312215326239425109131987054083454243921822681925419,
  .ecpp 37302465699806808851170209958761840498363684936183789460157377376930089240180910364692491711974896201709994116813149180616705476504289104875400923873 3726022213527850043024577366679828924235687893281741614323225314287976679961544174813285088288126370492102216163074509500934048945661515861753962987 12420074045092833476748591222266096414118959644272472047744084380959922266538480582710950294293754568307007387210248365003113496485538386205846543290 2 23449037620011756310571272792061582772361994253977016442815831323183702700360155235729827925602487435714064826844680536712269342686451862244490329778 45839848241786 1793 6963164741644602379811279929337588125560294997831605317572054478449955146544048963201344039891314108976299499180637243218757225343716490976321975790,
  .ecpp 43006362863552794011028820996217408807960250502836786825847102875164137127752282202678949740098538853888418482025637787471053244434386269045285799690130405167 10840719058812329869707211529824064098186640154961435524068629283895354024321705655592561025572219117190293902027085985247440091916939195159462659544945825626 35898054614910082587157355017360981937431260438532148233277154772706327434715991905514340510447171980719141589368482515145662224234216976136498972823384153862 1 21827191813579415057406100940982993539462128971498824038578822587782850290820143659775706799022405961077470304073171100735455447236392049524365825397565384155 1152909387 1794 20499670995410415379210360629381596973243182155796580318907656589649783640101380238033445961143362576629043581728403106628180679554770346874764288046871227449,
  .ecpp 5869185703639234005771086235576548313079999057209631965879240223258608899520072750587176632183266593768189803008080528349807304717530983313304077478223796821056457420251473 5375183145496376022783389484108881110378702336266482604403744695170431896087572042514285551624522254217618380863222631235622375064683424250711141056668368928245885244711809 4881180587353518039795692732641213907677405615323333242928249167082254892655071334441394471065777914667046958718364734121437445411835865188118204635112941035435313069172145 2 2356624896319624093581974010684226772295675724367219391793843802552955207494135097856025426833565970238504341753618892117745543706487735808074683429049558951180082779117531 136472496459664 1795 684525330816651074302867406881210185027276844792917787104607042516578665418080545197296192957680845554877038798252459344429873564028209032746015137914266660309732083797291,
  .ecpp 33915918467125937481103842962253932601438570727242174159971572162118549058705665656818324455395168664877858678207096253313382412388644498910161688266169953723989184707477030340336965806921 22458538453432102716536932368652472746351079091644911297788377911527046667896750788945895985462910987159755973617307555236380954973198571945772095171186171282389066861608620684726627715887 14972358968954735144357954912434981830900719394429940865192251941018031111931167192630597323641940658106503982411538370157587303315465714630514730114124114188259377907739080456484418477258 3 30095242196655196772896687849787157496306271446016032672766953491179185967892036904925175535191619555938126539622146793680594054732286357643800011461779365716335769332807281647431974724040 5778641225493361 1796 30415460952528320931421298303250509905341163947628207269850800146922497914078597234452329793256643342387555782867366337522583503203836028077041315946400562814117510942238246051013268064047
]

private def certChunks : List (List Cert) := [certC0, certC1, certC2, certC3, certC4, certC5, certC6, certC7, certC8, certC9, certC10, certC11, certC12, certC13, certC14, certC15, certC16, certC17, certC18, certC19, certC20, certC21, certC22, certC23, certC24, certC25, certC26, certC27, certC28, certC29, certC30, certC31, certC32, certC33, certC34, certC35]

private def targetList : List (ℕ × ℕ × ℕ) := [
  (331, 276, 17),
  (335, 592, 41),
  (337, 266, 58),
  (341, 195, 72),
  (343, 12, 87),
  (347, 37, 96),
  (349, 521, 117),
  (353, 262, 129),
  (355, 324, 141),
  (359, 25, 154),
  (361, 263, 169),
  (365, 13, 177),
  (367, 24, 187),
  (371, 577, 208),
  (373, 92, 222),
  (377, 136, 239),
  (379, 36, 253),
  (383, 51, 267),
  (385, 122, 275),
  (389, 133, 292),
  (391, 32, 306),
  (395, 73, 319),
  (397, 116, 333),
  (401, 64, 350),
  (403, 5, 365),
  (407, 960, 395),
  (409, 11, 403),
  (413, 4, 414),
  (415, 107, 430),
  (419, 238, 452),
  (421, 45, 460),
  (425, 24, 472),
  (427, 204, 489),
  (431, 109, 500),
  (433, 12, 520),
  (437, 31, 528),
  (439, 195, 545),
  (443, 618, 573),
  (445, 221, 589),
  (449, 76, 603),
  (451, 150, 615),
  (455, 16, 626),
  (457, 179, 643),
  (461, 343, 660),
  (463, 72, 673),
  (467, 313, 691),
  (469, 48, 710),
  (473, 120, 727),
  (475, 449, 750),
  (479, 88, 761),
  (481, 63, 779),
  (485, 76, 790),
  (487, 213, 812),
  (491, 564, 834),
  (493, 336, 853),
  (497, 48, 869),
  (499, 18, 886),
  (503, 33, 898),
  (505, 3, 908),
  (509, 48, 921),
  (511, 225, 937),
  (515, 289, 955),
  (517, 491, 971),
  (521, 39, 987),
  (523, 33, 1002),
  (527, 9, 1014),
  (529, 596, 1037),
  (533, 4, 1048),
  (535, 257, 1062),
  (539, 180, 1077),
  (541, 209, 1094),
  (545, 87, 1106),
  (547, 240, 1126),
  (551, 352, 1144),
  (553, 50, 1162),
  (557, 13, 1180),
  (559, 384, 1197),
  (563, 16, 1209),
  (565, 419, 1227),
  (569, 220, 1246),
  (571, 356, 1263),
  (575, 13, 1277),
  (577, 59, 1295),
  (581, 27, 1310),
  (583, 3, 1326),
  (587, 18, 1338),
  (589, 123, 1356),
  (593, 162, 1371),
  (595, 173, 1387),
  (599, 28, 1405),
  (601, 147, 1423),
  (605, 636, 1449),
  (607, 408, 1471),
  (611, 256, 1491),
  (613, 45, 1506),
  (617, 66, 1529),
  (619, 1353, 1568),
  (623, 360, 1591),
  (625, 71, 1606),
  (629, 535, 1627),
  (631, 17, 1640),
  (635, 249, 1656),
  (637, 41, 1669),
  (641, 18, 1682),
  (643, 41, 1705),
  (647, 529, 1728),
  (649, 35, 1744),
  (653, 124, 1760),
  (655, 53, 1774),
  (659, 240, 1797)
]

set_option maxRecDepth 100000 in
private lemma chunk_0 : checkRange certChunks 0 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_1 : checkRange certChunks 12 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_2 : checkRange certChunks 24 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_3 : checkRange certChunks 36 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_4 : checkRange certChunks 48 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_5 : checkRange certChunks 60 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_6 : checkRange certChunks 72 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_7 : checkRange certChunks 84 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_8 : checkRange certChunks 96 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_9 : checkRange certChunks 108 8 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_10 : checkRange certChunks 116 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_11 : checkRange certChunks 128 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_12 : checkRange certChunks 140 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_13 : checkRange certChunks 152 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_14 : checkRange certChunks 164 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_15 : checkRange certChunks 176 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_16 : checkRange certChunks 188 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_17 : checkRange certChunks 200 6 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_18 : checkRange certChunks 206 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_19 : checkRange certChunks 218 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_20 : checkRange certChunks 230 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_21 : checkRange certChunks 242 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_22 : checkRange certChunks 254 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_23 : checkRange certChunks 266 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_24 : checkRange certChunks 278 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_25 : checkRange certChunks 290 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_26 : checkRange certChunks 302 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_27 : checkRange certChunks 314 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_28 : checkRange certChunks 326 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_29 : checkRange certChunks 338 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_30 : checkRange certChunks 350 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_31 : checkRange certChunks 362 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_32 : checkRange certChunks 374 9 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_33 : checkRange certChunks 383 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_34 : checkRange certChunks 387 3 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_35 : checkRange certChunks 390 3 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_36 : checkRange certChunks 393 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_37 : checkRange certChunks 400 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_38 : checkRange certChunks 412 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_39 : checkRange certChunks 424 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_40 : checkRange certChunks 436 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_41 : checkRange certChunks 448 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_42 : checkRange certChunks 460 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_43 : checkRange certChunks 472 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_44 : checkRange certChunks 484 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_45 : checkRange certChunks 496 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_46 : checkRange certChunks 508 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_47 : checkRange certChunks 520 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_48 : checkRange certChunks 532 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_49 : checkRange certChunks 544 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_50 : checkRange certChunks 556 11 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_51 : checkRange certChunks 567 5 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_52 : checkRange certChunks 572 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_53 : checkRange certChunks 584 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_54 : checkRange certChunks 596 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_55 : checkRange certChunks 608 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_56 : checkRange certChunks 620 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_57 : checkRange certChunks 632 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_58 : checkRange certChunks 644 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_59 : checkRange certChunks 656 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_60 : checkRange certChunks 668 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_61 : checkRange certChunks 680 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_62 : checkRange certChunks 692 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_63 : checkRange certChunks 704 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_64 : checkRange certChunks 716 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_65 : checkRange certChunks 728 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_66 : checkRange certChunks 740 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_67 : checkRange certChunks 747 10 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_68 : checkRange certChunks 757 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_69 : checkRange certChunks 769 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_70 : checkRange certChunks 781 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_71 : checkRange certChunks 793 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_72 : checkRange certChunks 805 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_73 : checkRange certChunks 817 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_74 : checkRange certChunks 829 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_75 : checkRange certChunks 833 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_76 : checkRange certChunks 845 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_77 : checkRange certChunks 852 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_78 : checkRange certChunks 864 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_79 : checkRange certChunks 876 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_80 : checkRange certChunks 888 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_81 : checkRange certChunks 900 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_82 : checkRange certChunks 912 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_83 : checkRange certChunks 924 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_84 : checkRange certChunks 936 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_85 : checkRange certChunks 948 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_86 : checkRange certChunks 955 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_87 : checkRange certChunks 967 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_88 : checkRange certChunks 979 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_89 : checkRange certChunks 991 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_90 : checkRange certChunks 1003 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_91 : checkRange certChunks 1015 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_92 : checkRange certChunks 1027 5 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_93 : checkRange certChunks 1032 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_94 : checkRange certChunks 1036 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_95 : checkRange certChunks 1048 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_96 : checkRange certChunks 1060 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_97 : checkRange certChunks 1072 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_98 : checkRange certChunks 1084 10 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_99 : checkRange certChunks 1094 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_100 : checkRange certChunks 1106 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_101 : checkRange certChunks 1118 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_102 : checkRange certChunks 1130 10 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_103 : checkRange certChunks 1140 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_104 : checkRange certChunks 1152 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_105 : checkRange certChunks 1164 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_106 : checkRange certChunks 1176 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_107 : checkRange certChunks 1188 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_108 : checkRange certChunks 1195 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_109 : checkRange certChunks 1207 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_110 : checkRange certChunks 1219 6 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_111 : checkRange certChunks 1225 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_112 : checkRange certChunks 1237 9 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_113 : checkRange certChunks 1246 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_114 : checkRange certChunks 1258 5 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_115 : checkRange certChunks 1263 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_116 : checkRange certChunks 1275 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_117 : checkRange certChunks 1287 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_118 : checkRange certChunks 1299 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_119 : checkRange certChunks 1311 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_120 : checkRange certChunks 1323 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_121 : checkRange certChunks 1335 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_122 : checkRange certChunks 1347 9 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_123 : checkRange certChunks 1356 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_124 : checkRange certChunks 1368 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_125 : checkRange certChunks 1380 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_126 : checkRange certChunks 1387 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_127 : checkRange certChunks 1399 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_128 : checkRange certChunks 1411 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_129 : checkRange certChunks 1423 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_130 : checkRange certChunks 1435 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_131 : checkRange certChunks 1442 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_132 : checkRange certChunks 1446 3 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_133 : checkRange certChunks 1449 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_134 : checkRange certChunks 1461 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_135 : checkRange certChunks 1468 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_136 : checkRange certChunks 1480 8 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_137 : checkRange certChunks 1488 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_138 : checkRange certChunks 1500 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_139 : checkRange certChunks 1512 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_140 : checkRange certChunks 1524 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_141 : checkRange certChunks 1536 8 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_142 : checkRange certChunks 1544 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_143 : checkRange certChunks 1548 3 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_144 : checkRange certChunks 1551 3 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_145 : checkRange certChunks 1554 3 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_146 : checkRange certChunks 1557 2 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_147 : checkRange certChunks 1559 2 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_148 : checkRange certChunks 1561 2 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_149 : checkRange certChunks 1563 2 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_150 : checkRange certChunks 1565 2 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_151 : checkRange certChunks 1567 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_152 : checkRange certChunks 1579 8 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_153 : checkRange certChunks 1587 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_154 : checkRange certChunks 1591 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_155 : checkRange certChunks 1603 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_156 : checkRange certChunks 1615 6 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_157 : checkRange certChunks 1621 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_158 : checkRange certChunks 1625 11 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_159 : checkRange certChunks 1636 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_160 : checkRange certChunks 1648 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_161 : checkRange certChunks 1655 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_162 : checkRange certChunks 1667 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_163 : checkRange certChunks 1679 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_164 : checkRange certChunks 1691 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_165 : checkRange certChunks 1703 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_166 : checkRange certChunks 1715 7 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_167 : checkRange certChunks 1722 4 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_168 : checkRange certChunks 1726 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_169 : checkRange certChunks 1738 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_170 : checkRange certChunks 1750 9 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_171 : checkRange certChunks 1759 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_172 : checkRange certChunks 1771 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_173 : checkRange certChunks 1783 12 = true := rfl
set_option maxRecDepth 100000 in
private lemma chunk_174 : checkRange certChunks 1795 3 = true := rfl

private lemma all_checks : ∀ j < 1798, checkCert certChunks j (getCert certChunks j) = true := by
  intro j hj
  by_cases h_0_175 : j < 967
  ·
    by_cases h_0_87 : j < 472
    ·
      by_cases h_0_43 : j < 242
      ·
        by_cases h_0_21 : j < 116
        ·
          by_cases h_0_10 : j < 60
          ·
            by_cases h_0_5 : j < 24
            ·
              by_cases h_0_2 : j < 12
              ·
                exact checkRange_sound certChunks 12 0 chunk_0 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 12 chunk_1 j (by omega) (by omega)
            ·
              by_cases h_2_5 : j < 36
              ·
                exact checkRange_sound certChunks 12 24 chunk_2 j (by omega) (by omega)
              ·
                by_cases h_3_5 : j < 48
                ·
                  exact checkRange_sound certChunks 12 36 chunk_3 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 48 chunk_4 j (by omega) (by omega)
          ·
            by_cases h_5_10 : j < 84
            ·
              by_cases h_5_7 : j < 72
              ·
                exact checkRange_sound certChunks 12 60 chunk_5 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 72 chunk_6 j (by omega) (by omega)
            ·
              by_cases h_7_10 : j < 96
              ·
                exact checkRange_sound certChunks 12 84 chunk_7 j (by omega) (by omega)
              ·
                by_cases h_8_10 : j < 108
                ·
                  exact checkRange_sound certChunks 12 96 chunk_8 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 8 108 chunk_9 j (by omega) (by omega)
        ·
          by_cases h_10_21 : j < 176
          ·
            by_cases h_10_15 : j < 140
            ·
              by_cases h_10_12 : j < 128
              ·
                exact checkRange_sound certChunks 12 116 chunk_10 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 128 chunk_11 j (by omega) (by omega)
            ·
              by_cases h_12_15 : j < 152
              ·
                exact checkRange_sound certChunks 12 140 chunk_12 j (by omega) (by omega)
              ·
                by_cases h_13_15 : j < 164
                ·
                  exact checkRange_sound certChunks 12 152 chunk_13 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 164 chunk_14 j (by omega) (by omega)
          ·
            by_cases h_15_21 : j < 206
            ·
              by_cases h_15_18 : j < 188
              ·
                exact checkRange_sound certChunks 12 176 chunk_15 j (by omega) (by omega)
              ·
                by_cases h_16_18 : j < 200
                ·
                  exact checkRange_sound certChunks 12 188 chunk_16 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 6 200 chunk_17 j (by omega) (by omega)
            ·
              by_cases h_18_21 : j < 218
              ·
                exact checkRange_sound certChunks 12 206 chunk_18 j (by omega) (by omega)
              ·
                by_cases h_19_21 : j < 230
                ·
                  exact checkRange_sound certChunks 12 218 chunk_19 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 230 chunk_20 j (by omega) (by omega)
      ·
        by_cases h_21_43 : j < 374
        ·
          by_cases h_21_32 : j < 302
          ·
            by_cases h_21_26 : j < 266
            ·
              by_cases h_21_23 : j < 254
              ·
                exact checkRange_sound certChunks 12 242 chunk_21 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 254 chunk_22 j (by omega) (by omega)
            ·
              by_cases h_23_26 : j < 278
              ·
                exact checkRange_sound certChunks 12 266 chunk_23 j (by omega) (by omega)
              ·
                by_cases h_24_26 : j < 290
                ·
                  exact checkRange_sound certChunks 12 278 chunk_24 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 290 chunk_25 j (by omega) (by omega)
          ·
            by_cases h_26_32 : j < 338
            ·
              by_cases h_26_29 : j < 314
              ·
                exact checkRange_sound certChunks 12 302 chunk_26 j (by omega) (by omega)
              ·
                by_cases h_27_29 : j < 326
                ·
                  exact checkRange_sound certChunks 12 314 chunk_27 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 326 chunk_28 j (by omega) (by omega)
            ·
              by_cases h_29_32 : j < 350
              ·
                exact checkRange_sound certChunks 12 338 chunk_29 j (by omega) (by omega)
              ·
                by_cases h_30_32 : j < 362
                ·
                  exact checkRange_sound certChunks 12 350 chunk_30 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 362 chunk_31 j (by omega) (by omega)
        ·
          by_cases h_32_43 : j < 400
          ·
            by_cases h_32_37 : j < 387
            ·
              by_cases h_32_34 : j < 383
              ·
                exact checkRange_sound certChunks 9 374 chunk_32 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 4 383 chunk_33 j (by omega) (by omega)
            ·
              by_cases h_34_37 : j < 390
              ·
                exact checkRange_sound certChunks 3 387 chunk_34 j (by omega) (by omega)
              ·
                by_cases h_35_37 : j < 393
                ·
                  exact checkRange_sound certChunks 3 390 chunk_35 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 7 393 chunk_36 j (by omega) (by omega)
          ·
            by_cases h_37_43 : j < 436
            ·
              by_cases h_37_40 : j < 412
              ·
                exact checkRange_sound certChunks 12 400 chunk_37 j (by omega) (by omega)
              ·
                by_cases h_38_40 : j < 424
                ·
                  exact checkRange_sound certChunks 12 412 chunk_38 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 424 chunk_39 j (by omega) (by omega)
            ·
              by_cases h_40_43 : j < 448
              ·
                exact checkRange_sound certChunks 12 436 chunk_40 j (by omega) (by omega)
              ·
                by_cases h_41_43 : j < 460
                ·
                  exact checkRange_sound certChunks 12 448 chunk_41 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 460 chunk_42 j (by omega) (by omega)
    ·
      by_cases h_43_87 : j < 728
      ·
        by_cases h_43_65 : j < 596
        ·
          by_cases h_43_54 : j < 532
          ·
            by_cases h_43_48 : j < 496
            ·
              by_cases h_43_45 : j < 484
              ·
                exact checkRange_sound certChunks 12 472 chunk_43 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 484 chunk_44 j (by omega) (by omega)
            ·
              by_cases h_45_48 : j < 508
              ·
                exact checkRange_sound certChunks 12 496 chunk_45 j (by omega) (by omega)
              ·
                by_cases h_46_48 : j < 520
                ·
                  exact checkRange_sound certChunks 12 508 chunk_46 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 520 chunk_47 j (by omega) (by omega)
          ·
            by_cases h_48_54 : j < 567
            ·
              by_cases h_48_51 : j < 544
              ·
                exact checkRange_sound certChunks 12 532 chunk_48 j (by omega) (by omega)
              ·
                by_cases h_49_51 : j < 556
                ·
                  exact checkRange_sound certChunks 12 544 chunk_49 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 11 556 chunk_50 j (by omega) (by omega)
            ·
              by_cases h_51_54 : j < 572
              ·
                exact checkRange_sound certChunks 5 567 chunk_51 j (by omega) (by omega)
              ·
                by_cases h_52_54 : j < 584
                ·
                  exact checkRange_sound certChunks 12 572 chunk_52 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 584 chunk_53 j (by omega) (by omega)
        ·
          by_cases h_54_65 : j < 656
          ·
            by_cases h_54_59 : j < 620
            ·
              by_cases h_54_56 : j < 608
              ·
                exact checkRange_sound certChunks 12 596 chunk_54 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 608 chunk_55 j (by omega) (by omega)
            ·
              by_cases h_56_59 : j < 632
              ·
                exact checkRange_sound certChunks 12 620 chunk_56 j (by omega) (by omega)
              ·
                by_cases h_57_59 : j < 644
                ·
                  exact checkRange_sound certChunks 12 632 chunk_57 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 644 chunk_58 j (by omega) (by omega)
          ·
            by_cases h_59_65 : j < 692
            ·
              by_cases h_59_62 : j < 668
              ·
                exact checkRange_sound certChunks 12 656 chunk_59 j (by omega) (by omega)
              ·
                by_cases h_60_62 : j < 680
                ·
                  exact checkRange_sound certChunks 12 668 chunk_60 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 680 chunk_61 j (by omega) (by omega)
            ·
              by_cases h_62_65 : j < 704
              ·
                exact checkRange_sound certChunks 12 692 chunk_62 j (by omega) (by omega)
              ·
                by_cases h_63_65 : j < 716
                ·
                  exact checkRange_sound certChunks 12 704 chunk_63 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 716 chunk_64 j (by omega) (by omega)
      ·
        by_cases h_65_87 : j < 845
        ·
          by_cases h_65_76 : j < 781
          ·
            by_cases h_65_70 : j < 747
            ·
              by_cases h_65_67 : j < 740
              ·
                exact checkRange_sound certChunks 12 728 chunk_65 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 7 740 chunk_66 j (by omega) (by omega)
            ·
              by_cases h_67_70 : j < 757
              ·
                exact checkRange_sound certChunks 10 747 chunk_67 j (by omega) (by omega)
              ·
                by_cases h_68_70 : j < 769
                ·
                  exact checkRange_sound certChunks 12 757 chunk_68 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 769 chunk_69 j (by omega) (by omega)
          ·
            by_cases h_70_76 : j < 817
            ·
              by_cases h_70_73 : j < 793
              ·
                exact checkRange_sound certChunks 12 781 chunk_70 j (by omega) (by omega)
              ·
                by_cases h_71_73 : j < 805
                ·
                  exact checkRange_sound certChunks 12 793 chunk_71 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 805 chunk_72 j (by omega) (by omega)
            ·
              by_cases h_73_76 : j < 829
              ·
                exact checkRange_sound certChunks 12 817 chunk_73 j (by omega) (by omega)
              ·
                by_cases h_74_76 : j < 833
                ·
                  exact checkRange_sound certChunks 4 829 chunk_74 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 833 chunk_75 j (by omega) (by omega)
        ·
          by_cases h_76_87 : j < 900
          ·
            by_cases h_76_81 : j < 864
            ·
              by_cases h_76_78 : j < 852
              ·
                exact checkRange_sound certChunks 7 845 chunk_76 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 852 chunk_77 j (by omega) (by omega)
            ·
              by_cases h_78_81 : j < 876
              ·
                exact checkRange_sound certChunks 12 864 chunk_78 j (by omega) (by omega)
              ·
                by_cases h_79_81 : j < 888
                ·
                  exact checkRange_sound certChunks 12 876 chunk_79 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 888 chunk_80 j (by omega) (by omega)
          ·
            by_cases h_81_87 : j < 936
            ·
              by_cases h_81_84 : j < 912
              ·
                exact checkRange_sound certChunks 12 900 chunk_81 j (by omega) (by omega)
              ·
                by_cases h_82_84 : j < 924
                ·
                  exact checkRange_sound certChunks 12 912 chunk_82 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 924 chunk_83 j (by omega) (by omega)
            ·
              by_cases h_84_87 : j < 948
              ·
                exact checkRange_sound certChunks 12 936 chunk_84 j (by omega) (by omega)
              ·
                by_cases h_85_87 : j < 955
                ·
                  exact checkRange_sound certChunks 7 948 chunk_85 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 955 chunk_86 j (by omega) (by omega)
  ·
    by_cases h_87_175 : j < 1442
    ·
      by_cases h_87_131 : j < 1207
      ·
        by_cases h_87_109 : j < 1084
        ·
          by_cases h_87_98 : j < 1027
          ·
            by_cases h_87_92 : j < 991
            ·
              by_cases h_87_89 : j < 979
              ·
                exact checkRange_sound certChunks 12 967 chunk_87 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 979 chunk_88 j (by omega) (by omega)
            ·
              by_cases h_89_92 : j < 1003
              ·
                exact checkRange_sound certChunks 12 991 chunk_89 j (by omega) (by omega)
              ·
                by_cases h_90_92 : j < 1015
                ·
                  exact checkRange_sound certChunks 12 1003 chunk_90 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1015 chunk_91 j (by omega) (by omega)
          ·
            by_cases h_92_98 : j < 1048
            ·
              by_cases h_92_95 : j < 1032
              ·
                exact checkRange_sound certChunks 5 1027 chunk_92 j (by omega) (by omega)
              ·
                by_cases h_93_95 : j < 1036
                ·
                  exact checkRange_sound certChunks 4 1032 chunk_93 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1036 chunk_94 j (by omega) (by omega)
            ·
              by_cases h_95_98 : j < 1060
              ·
                exact checkRange_sound certChunks 12 1048 chunk_95 j (by omega) (by omega)
              ·
                by_cases h_96_98 : j < 1072
                ·
                  exact checkRange_sound certChunks 12 1060 chunk_96 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1072 chunk_97 j (by omega) (by omega)
        ·
          by_cases h_98_109 : j < 1140
          ·
            by_cases h_98_103 : j < 1106
            ·
              by_cases h_98_100 : j < 1094
              ·
                exact checkRange_sound certChunks 10 1084 chunk_98 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 1094 chunk_99 j (by omega) (by omega)
            ·
              by_cases h_100_103 : j < 1118
              ·
                exact checkRange_sound certChunks 12 1106 chunk_100 j (by omega) (by omega)
              ·
                by_cases h_101_103 : j < 1130
                ·
                  exact checkRange_sound certChunks 12 1118 chunk_101 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 10 1130 chunk_102 j (by omega) (by omega)
          ·
            by_cases h_103_109 : j < 1176
            ·
              by_cases h_103_106 : j < 1152
              ·
                exact checkRange_sound certChunks 12 1140 chunk_103 j (by omega) (by omega)
              ·
                by_cases h_104_106 : j < 1164
                ·
                  exact checkRange_sound certChunks 12 1152 chunk_104 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1164 chunk_105 j (by omega) (by omega)
            ·
              by_cases h_106_109 : j < 1188
              ·
                exact checkRange_sound certChunks 12 1176 chunk_106 j (by omega) (by omega)
              ·
                by_cases h_107_109 : j < 1195
                ·
                  exact checkRange_sound certChunks 7 1188 chunk_107 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1195 chunk_108 j (by omega) (by omega)
      ·
        by_cases h_109_131 : j < 1323
        ·
          by_cases h_109_120 : j < 1258
          ·
            by_cases h_109_114 : j < 1225
            ·
              by_cases h_109_111 : j < 1219
              ·
                exact checkRange_sound certChunks 12 1207 chunk_109 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 6 1219 chunk_110 j (by omega) (by omega)
            ·
              by_cases h_111_114 : j < 1237
              ·
                exact checkRange_sound certChunks 12 1225 chunk_111 j (by omega) (by omega)
              ·
                by_cases h_112_114 : j < 1246
                ·
                  exact checkRange_sound certChunks 9 1237 chunk_112 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1246 chunk_113 j (by omega) (by omega)
          ·
            by_cases h_114_120 : j < 1287
            ·
              by_cases h_114_117 : j < 1263
              ·
                exact checkRange_sound certChunks 5 1258 chunk_114 j (by omega) (by omega)
              ·
                by_cases h_115_117 : j < 1275
                ·
                  exact checkRange_sound certChunks 12 1263 chunk_115 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1275 chunk_116 j (by omega) (by omega)
            ·
              by_cases h_117_120 : j < 1299
              ·
                exact checkRange_sound certChunks 12 1287 chunk_117 j (by omega) (by omega)
              ·
                by_cases h_118_120 : j < 1311
                ·
                  exact checkRange_sound certChunks 12 1299 chunk_118 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1311 chunk_119 j (by omega) (by omega)
        ·
          by_cases h_120_131 : j < 1380
          ·
            by_cases h_120_125 : j < 1347
            ·
              by_cases h_120_122 : j < 1335
              ·
                exact checkRange_sound certChunks 12 1323 chunk_120 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 1335 chunk_121 j (by omega) (by omega)
            ·
              by_cases h_122_125 : j < 1356
              ·
                exact checkRange_sound certChunks 9 1347 chunk_122 j (by omega) (by omega)
              ·
                by_cases h_123_125 : j < 1368
                ·
                  exact checkRange_sound certChunks 12 1356 chunk_123 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1368 chunk_124 j (by omega) (by omega)
          ·
            by_cases h_125_131 : j < 1411
            ·
              by_cases h_125_128 : j < 1387
              ·
                exact checkRange_sound certChunks 7 1380 chunk_125 j (by omega) (by omega)
              ·
                by_cases h_126_128 : j < 1399
                ·
                  exact checkRange_sound certChunks 12 1387 chunk_126 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1399 chunk_127 j (by omega) (by omega)
            ·
              by_cases h_128_131 : j < 1423
              ·
                exact checkRange_sound certChunks 12 1411 chunk_128 j (by omega) (by omega)
              ·
                by_cases h_129_131 : j < 1435
                ·
                  exact checkRange_sound certChunks 12 1423 chunk_129 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 7 1435 chunk_130 j (by omega) (by omega)
    ·
      by_cases h_131_175 : j < 1587
      ·
        by_cases h_131_153 : j < 1544
        ·
          by_cases h_131_142 : j < 1480
          ·
            by_cases h_131_136 : j < 1449
            ·
              by_cases h_131_133 : j < 1446
              ·
                exact checkRange_sound certChunks 4 1442 chunk_131 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 3 1446 chunk_132 j (by omega) (by omega)
            ·
              by_cases h_133_136 : j < 1461
              ·
                exact checkRange_sound certChunks 12 1449 chunk_133 j (by omega) (by omega)
              ·
                by_cases h_134_136 : j < 1468
                ·
                  exact checkRange_sound certChunks 7 1461 chunk_134 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1468 chunk_135 j (by omega) (by omega)
          ·
            by_cases h_136_142 : j < 1512
            ·
              by_cases h_136_139 : j < 1488
              ·
                exact checkRange_sound certChunks 8 1480 chunk_136 j (by omega) (by omega)
              ·
                by_cases h_137_139 : j < 1500
                ·
                  exact checkRange_sound certChunks 12 1488 chunk_137 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1500 chunk_138 j (by omega) (by omega)
            ·
              by_cases h_139_142 : j < 1524
              ·
                exact checkRange_sound certChunks 12 1512 chunk_139 j (by omega) (by omega)
              ·
                by_cases h_140_142 : j < 1536
                ·
                  exact checkRange_sound certChunks 12 1524 chunk_140 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 8 1536 chunk_141 j (by omega) (by omega)
        ·
          by_cases h_142_153 : j < 1559
          ·
            by_cases h_142_147 : j < 1551
            ·
              by_cases h_142_144 : j < 1548
              ·
                exact checkRange_sound certChunks 4 1544 chunk_142 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 3 1548 chunk_143 j (by omega) (by omega)
            ·
              by_cases h_144_147 : j < 1554
              ·
                exact checkRange_sound certChunks 3 1551 chunk_144 j (by omega) (by omega)
              ·
                by_cases h_145_147 : j < 1557
                ·
                  exact checkRange_sound certChunks 3 1554 chunk_145 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 2 1557 chunk_146 j (by omega) (by omega)
          ·
            by_cases h_147_153 : j < 1565
            ·
              by_cases h_147_150 : j < 1561
              ·
                exact checkRange_sound certChunks 2 1559 chunk_147 j (by omega) (by omega)
              ·
                by_cases h_148_150 : j < 1563
                ·
                  exact checkRange_sound certChunks 2 1561 chunk_148 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 2 1563 chunk_149 j (by omega) (by omega)
            ·
              by_cases h_150_153 : j < 1567
              ·
                exact checkRange_sound certChunks 2 1565 chunk_150 j (by omega) (by omega)
              ·
                by_cases h_151_153 : j < 1579
                ·
                  exact checkRange_sound certChunks 12 1567 chunk_151 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 8 1579 chunk_152 j (by omega) (by omega)
      ·
        by_cases h_153_175 : j < 1691
        ·
          by_cases h_153_164 : j < 1625
          ·
            by_cases h_153_158 : j < 1603
            ·
              by_cases h_153_155 : j < 1591
              ·
                exact checkRange_sound certChunks 4 1587 chunk_153 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 1591 chunk_154 j (by omega) (by omega)
            ·
              by_cases h_155_158 : j < 1615
              ·
                exact checkRange_sound certChunks 12 1603 chunk_155 j (by omega) (by omega)
              ·
                by_cases h_156_158 : j < 1621
                ·
                  exact checkRange_sound certChunks 6 1615 chunk_156 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 4 1621 chunk_157 j (by omega) (by omega)
          ·
            by_cases h_158_164 : j < 1655
            ·
              by_cases h_158_161 : j < 1636
              ·
                exact checkRange_sound certChunks 11 1625 chunk_158 j (by omega) (by omega)
              ·
                by_cases h_159_161 : j < 1648
                ·
                  exact checkRange_sound certChunks 12 1636 chunk_159 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 7 1648 chunk_160 j (by omega) (by omega)
            ·
              by_cases h_161_164 : j < 1667
              ·
                exact checkRange_sound certChunks 12 1655 chunk_161 j (by omega) (by omega)
              ·
                by_cases h_162_164 : j < 1679
                ·
                  exact checkRange_sound certChunks 12 1667 chunk_162 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1679 chunk_163 j (by omega) (by omega)
        ·
          by_cases h_164_175 : j < 1738
          ·
            by_cases h_164_169 : j < 1715
            ·
              by_cases h_164_166 : j < 1703
              ·
                exact checkRange_sound certChunks 12 1691 chunk_164 j (by omega) (by omega)
              ·
                exact checkRange_sound certChunks 12 1703 chunk_165 j (by omega) (by omega)
            ·
              by_cases h_166_169 : j < 1722
              ·
                exact checkRange_sound certChunks 7 1715 chunk_166 j (by omega) (by omega)
              ·
                by_cases h_167_169 : j < 1726
                ·
                  exact checkRange_sound certChunks 4 1722 chunk_167 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1726 chunk_168 j (by omega) (by omega)
          ·
            by_cases h_169_175 : j < 1771
            ·
              by_cases h_169_172 : j < 1750
              ·
                exact checkRange_sound certChunks 12 1738 chunk_169 j (by omega) (by omega)
              ·
                by_cases h_170_172 : j < 1759
                ·
                  exact checkRange_sound certChunks 9 1750 chunk_170 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 12 1759 chunk_171 j (by omega) (by omega)
            ·
              by_cases h_172_175 : j < 1783
              ·
                exact checkRange_sound certChunks 12 1771 chunk_172 j (by omega) (by omega)
              ·
                by_cases h_173_175 : j < 1795
                ·
                  exact checkRange_sound certChunks 12 1783 chunk_173 j (by omega) (by omega)
                ·
                  exact checkRange_sound certChunks 3 1795 chunk_174 j (by omega) (by omega)

private lemma all_cert_primes : ∀ j < 1798, Nat.Prime (getVal certChunks j) :=
  all_primes_of_checks certChunks 1798 all_checks

set_option maxRecDepth 20000 in
private lemma targets_ok : checkTargets certChunks 1798 targetList = true := rfl

set_option maxRecDepth 8192 in
private lemma admissible_ok : checkAllAdmissible targetList 331 330 = true := rfl

theorem main : OMA.R_mse_4632595_R2_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hd2 hd3
  obtain ⟨n, idx, hmem⟩ :=
    checkAllAdmissible_sound targetList 330 331 admissible_ok m (by omega) (by omega) hd2 hd3
  exact ⟨n, checkTargets_sound certChunks 1798 all_cert_primes targetList targets_ok m n idx hmem⟩

end OMA.P_mse_4632595_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4632595_R2_H2_R1_H2_R1.H1 :=
  OMA.P_mse_4632595_R2_H2_R1_H2_R1_H1.main
