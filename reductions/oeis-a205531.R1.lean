import OMAStatements.S_oeis_a205531
import Mathlib

/-!
The forward implication follows by Frobenius in a quadratic algebra over the
prime field. For the converse, specialize both polynomial congruences to
companion matrices at every prime-power divisor. Their determinants are
5 ± 2y. A zero determinant would force trace zero, hence characteristic 3
and zero discriminant, which the symbol excludes. The resulting two Fermat
conditions filter the remaining local obstructions. Working modulo 2 and 4
also eliminates all even composite moduli outside 2 modulo 12.

Credit: @Aranduil. The norm filters also appeared in the prior CRT search.
-/
-- uses note #939578

namespace OMA.R_oeis_a205531_R1

open Polynomial OMA.S_oeis_a205531

private theorem get_param {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ y : ZMod p, ¬ IsSquare (y^2-4) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff 2 p).mp (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
  by_contra! h
  let f (z : (ZMod p)ˣ) : ZMod p := (z : ZMod p) + (↑z⁻¹ : ZMod p)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp (h y)
    let u := (y+r)/2
    let v := (y-r)/2
    have huv : u*v = 1 := by
      dsimp [u,v]
      field_simp
      linear_combination hr
    let z : (ZMod p)ˣ := ⟨u,v,huv,mul_comm u v ▸ huv⟩
    refine ⟨z, ?_⟩
    change (y+r)/2+(y-r)/2=y
    field_simp
    ring
  have hc := Fintype.card_le_of_surjective f hs
  rw [ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hc
  have := hp.two_le
  omega

private theorem quadratic_norm {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (y : ZMod p) (hns : ¬ IsSquare (y^2-4)) :
    (X^2-C y*X+1 : (ZMod p)[X]) ∣ (X+C 2)^(p+1)-C (5+2*y) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := X^2-C y*X+1
  let R := AdjoinRoot f
  let x : R := AdjoinRoot.root f
  let g : ZMod p →+* R := AdjoinRoot.of f
  let Y := g y
  let D := y^2-4
  have hD : D ≠ 0 := by intro h; apply hns; change IsSquare D; rw [h]; exact IsSquare.zero
  have hd : D^(p/2) = -1 := (ZMod.pow_div_two_eq_neg_one_or_one p hD).resolve_left
    (fun h => hns ((ZMod.euler_criterion p hD).mpr h))
  have hDmap : (g D)^(p/2) = -1 := by simpa using congrArg g hd
  have hroot : x^2-Y*x+1 = 0 := by
    have h := AdjoinRoot.eval₂_root f
    simpa [f, x, Y, g] using h
  let z := 2*x-Y
  have hz : z^2 = g D := by
    dsimp [z,D,Y]
    simp only [map_sub,map_pow,map_ofNat]
    linear_combination 4 * hroot
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hzp : z^p = -z := calc
    z^p = z^(2*(p/2)+1) := by congr 1; omega
    _ = (z^2)^(p/2)*z := by rw [pow_succ, pow_mul]
    _ = -z := by rw [hz, hDmap]; ring
  have frob_sub (u v : R) : (u-v)^p = u^p-v^p := by
    obtain ⟨U, rfl⟩ := AdjoinRoot.mk_surjective u
    obtain ⟨V, rfl⟩ := AdjoinRoot.mk_surjective v
    simpa only [map_sub,map_pow] using congrArg (AdjoinRoot.mk f) (sub_pow_char U V (p := p))
  have frob_add (u v : R) : (u+v)^p = u^p+v^p := by
    obtain ⟨U, rfl⟩ := AdjoinRoot.mk_surjective u
    obtain ⟨V, rfl⟩ := AdjoinRoot.mk_surjective v
    simpa only [map_add,map_pow] using congrArg (AdjoinRoot.mk f) (add_pow_char U V p)
  have hY : Y^p = Y := by simpa only [Y,map_pow] using congrArg g (ZMod.pow_card y)
  have htwo : (2:R)^p = 2 := by simpa only [map_pow,map_ofNat] using congrArg g (ZMod.pow_card (2 : ZMod p))
  have ht : (2 : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff 2 p).mp (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
  have hunit : IsUnit (2 : R) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr ht).map g
  have hxp : x^p = Y-x := by
    apply hunit.mul_right_inj.mp
    change (2*x-Y)^p = -(2*x-Y) at hzp
    rw [frob_sub, mul_pow, htwo, hY] at hzp
    linear_combination hzp
  apply AdjoinRoot.mk_eq_zero.mp
  change AdjoinRoot.mk f ((X+C 2)^(p+1)-C (5+2*y)) = 0
  simp only [map_sub,map_pow,map_add,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
  simp only [map_ofNat, map_mul]
  change (x+2)^(p+1)-(5+2*Y) = 0
  rw [pow_succ, frob_add, hxp, htwo]
  linear_combination -hroot

private theorem prime_has_witness {p : ℕ} (hp : p.Prime) :
    ∃ y : ℕ, IsUnderwoodWitness p y := by
  by_cases hp2 : p = 2
  · subst p
    refine ⟨1, ?_, ?_, ?_⟩
    · norm_num [kronecker, kroneckerTwo, Nat.prime_two.factorization_self]
    · refine ⟨X-1, ?_⟩
      simp only [show (2 : ZMod 2) = 0 by decide, show (5 : ZMod 2) = 1 by decide,
        C_0, Nat.cast_one, C_1, add_zero, one_mul, zero_mul,
        show (X^2-X : (ZMod 2)[X]) = X^2+X from CharTwo.sub_eq_add _ _]
      ring
    · refine ⟨X-1, ?_⟩
      simp only [show (2 : ZMod 2) = 0 by decide, show (5 : ZMod 2) = 1 by decide,
        C_0, Nat.cast_one, C_1, add_zero, sub_zero, one_mul, zero_mul]
      ring
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,hy⟩ := get_param hp hp2
  refine ⟨y.val, ?_, ?_, ?_⟩
  · have hfac : p.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (mt (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Ne.symm hp2))
    unfold kronecker
    simp only [if_neg hp.ne_zero, hfac, pow_zero, one_mul, Nat.div_one]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using hy
  · simpa only [ZMod.natCast_zmod_val] using quadratic_norm hp hp2 y hy
  · have hh := quadratic_norm hp hp2 (-y) (by simpa using hy)
    simpa [sub_eq_add_neg, ZMod.natCast_zmod_val] using hh

private theorem matrix_power {m k : ℕ} (s : ZMod m)
    (h : (X^2-C s*X+1 : (ZMod m)[X]) ∣ (X+C 2)^k-C (5+2*s)) :
    (!![2,-1;1,2+s] : Matrix (Fin 2) (Fin 2) (ZMod m))^k = (5+2*s) • 1 := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod m) := !![0,-1;1,s]
  have hA : aeval A (X^2-C s*X+1 : (ZMod m)[X]) = 0 := by
    simp only [map_pow,map_sub,map_add,map_mul,map_one,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, sq]
  obtain ⟨q, hq⟩ := h
  have he : aeval A ((X+C 2)^k-C (5+2*s) : (ZMod m)[X]) = 0 := by
    rw [hq,map_mul,hA,zero_mul]
  simp only [map_sub,map_pow,map_add,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    sub_eq_zero] at he
  have hT : A+(2 : ZMod m) • (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) = !![2,-1;1,2+s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,add_comm]
  rw [hT] at he
  simpa only [add_smul] using he

private theorem lower_modulus {n d k : ℕ} (hd : d ∣ n) (s : ℤ)
    (h : (X^2-C (s : ZMod n)*X+1 : (ZMod n)[X]) ∣ (X+C 2)^k-C (5+2*(s : ZMod n))) :
    (!![2,-1;1,2+(s : ZMod d)] : Matrix (Fin 2) (Fin 2) (ZMod d))^k = (5+2*(s : ZMod d)) • 1 := by
  let g := ZMod.castHom hd (ZMod d)
  have he := map_dvd (Polynomial.mapRingHom g) h
  change Polynomial.map g _ ∣ Polynomial.map g _ at he
  apply matrix_power
  simpa only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,map_intCast,
    map_add,map_mul,map_ofNat,Polynomial.map_ofNat,Polynomial.map_intCast] using he

private theorem local_checks {n d y : ℕ} (hd : d ∣ n) (hw : IsUnderwoodWitness n y) :
    let T (s : ZMod d) := (!![2,-1;1,2+s] : Matrix (Fin 2) (Fin 2) (ZMod d))
    (T y)^(n+1) = (5+2*(y : ZMod d)) • 1 ∧
    (T (-y))^(n+1) = (5-2*(y : ZMod d)) • 1 := by
  dsimp only
  constructor
  · simpa only [Int.cast_natCast] using lower_modulus hd (y : ℤ) (by simpa only [Int.cast_natCast] using hw.2.1)
  · have hh := lower_modulus (k := n+1) hd (-(y : ℤ)) (by
      simpa [sub_eq_add_neg] using hw.2.2)
    simpa [sub_eq_add_neg] using hh

private theorem norm_constraints {n d y : ℕ} (hd : d ∣ n) (hw : IsUnderwoodWitness n y) :
    (5+2*(y : ZMod d))^(n+1) = (5+2*(y : ZMod d))^2 ∧
    (5-2*(y : ZMod d))^(n+1) = (5-2*(y : ZMod d))^2 := by
  have ⟨h₁,h₂⟩ := local_checks hd hw
  have detT (s : ZMod d) :
      (!![2,-1;1,2+s] : Matrix (Fin 2) (Fin 2) (ZMod d)).det = 5+2*s := by
    simp [Matrix.det_fin_two]
    ring
  constructor
  · simpa [Matrix.det_pow,detT,Matrix.det_smul] using congrArg Matrix.det h₁
  · simpa [Matrix.det_pow,detT,Matrix.det_smul,sub_eq_add_neg] using congrArg Matrix.det h₂

private theorem witness_gt_one {n y : ℕ} (hw : IsUnderwoodWitness n y) : 1 < n := by
  by_contra! h
  have hc := hw.1
  interval_cases n
  · simp [kronecker] at hc
    split_ifs at hc
  · simp [kronecker] at hc

private theorem odd_not_square {n y : ℕ} (ho : Odd n) (hw : IsUnderwoodWitness n y) :
    ¬ IsSquare n := by
  have hn := witness_gt_one hw
  have hf := Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat
  have h := hw.1
  simp only [kronecker, if_neg (by omega : n ≠ 0), hf, pow_zero, Nat.div_one, one_mul] at h
  rintro ⟨r, hr⟩
  rw [hr, ← sq, jacobiSym.pow_right] at h
  nlinarith [sq_nonneg (jacobiSym ((y:ℤ)^2-4) r)]

private theorem even_residue {n y : ℕ} (he : Even n) (hw : IsUnderwoodWitness n y) :
    n % 12 = 2 ∧ Odd y := by
  have h2 := (local_checks (even_iff_two_dvd.mp he) hw).1
  simp only [show (2 : ZMod 2) = 0 by decide, show (5 : ZMod 2) = 1 by decide,
    show (-1 : ZMod 2) = 1 by decide, zero_add, zero_mul, add_zero, one_smul] at h2
  have hoy : Odd y := by
    rcases Nat.even_or_odd y with hy | hy
    · rw [ZMod.natCast_eq_zero_iff_even.mpr hy] at h2
      have hord : orderOf (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 2 :=
        orderOf_eq_prime (by decide) (by decide)
      have hd := orderOf_dvd_of_pow_eq_one h2
      rw [hord] at hd
      exact (he.add_one.not_two_dvd_nat hd).elim
    · exact hy
  rw [ZMod.natCast_eq_one_iff_odd.mpr hoy] at h2
  have hord : orderOf (!![0,1;1,1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rw [hord] at h3
  have h4 : ¬4 ∣ n := by
    intro h4
    have H := (norm_constraints h4 hw).1
    have hy := Nat.odd_iff.mp hoy
    have cases : (y : ZMod 4) = 1 ∨ (y : ZMod 4) = 3 := by
      by_cases h : y % 4 = 1
      · exact Or.inl ((ZMod.natCast_eq_natCast_iff' y 1 4).mpr (by omega))
      · exact Or.inr ((ZMod.natCast_eq_natCast_iff' y 3 4).mpr (by omega))
    have L : (5+2*(y : ZMod 4)) = -1 := by rcases cases with h | h <;> rw [h] <;> decide
    rw [L, he.add_one.neg_one_pow] at H
    exact (by decide : (-1 : ZMod 4) ≠ (-1)^2) H
  have := Nat.even_iff.mp he
  exact ⟨by omega,hoy⟩

private theorem odd_symbol {n y : ℕ} (ho : Odd n) (hw : IsUnderwoodWitness n y) :
    jacobiSym ((y:ℤ)^2-4) n = -1 := by
  have hn := witness_gt_one hw
  have hf := Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat
  simpa only [kronecker, if_neg (by omega : n ≠ 0), hf, pow_zero, Nat.div_one, one_mul] using hw.1

private theorem even_symbol {n y : ℕ} (hr : n % 12 = 2) (hy : Odd y)
    (hw : IsUnderwoodWitness n y) : jacobiSym ((y : ℤ)^2-4) (n/2) = 1 := by
  have hn0 : n ≠ 0 := by omega
  have he : n.factorization 2 = 1 := by
    have H := Nat.prime_two.factorization_pos_of_dvd hn0 (by omega)
    have H' : ¬2 ≤ n.factorization 2 := fun h =>
      (show ¬4 ∣ n by omega) ((Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  have h8 : 8 ∣ (y : ℤ)^2-1 := Int.eight_dvd_sq_sub_one_of_odd (by exact_mod_cast hy)
  obtain ⟨j,hj⟩ := h8
  have hs : kroneckerTwo ((y:ℤ)^2-4) = -1 := by
    rw [kroneckerTwo, if_neg (by omega), if_neg (by omega)]
  have H := hw.1
  simp only [kronecker,if_neg hn0,he,pow_one,hs,neg_one_mul] at H
  omega

private theorem three_disc {n y : ℕ} (hw : IsUnderwoodWitness n y) (hn : 3 ∣ n) :
    ((y : ZMod 3)^2-4) ≠ 0 := by
  rcases Nat.even_or_odd n with he | ho
  · have := (even_residue he hw).1
    omega
  · have hn0 := witness_gt_one hw
    let _ : NeZero n := ⟨by omega⟩
    have H := odd_symbol ho hw
    intro h
    have hd : (3 : ℤ) ∣ (y:ℤ)^2-4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using h)
    have hg : ((y:ℤ)^2-4).gcd (n:ℤ) = 1 := by
      by_contra hn
      have := jacobiSym.eq_zero_iff_not_coprime.mpr hn
      omega
    have H3 : (3 : ℕ) ∣ ((y:ℤ)^2-4).gcd (n:ℤ) := Int.dvd_gcd (c := 3) hd
      (show (3:ℤ) ∣ (n:ℤ) by exact_mod_cast hn)
    rw [hg] at H3
    exact (by decide : ¬ (3 : ℕ) ∣ 1) H3

private theorem local_norm_nonzero {n q : ℕ} (hq : q.Prime) (s : ZMod q)
    (hd : q = 3 → s^2-4 ≠ 0)
    (hm : (!![2,-1;1,2+s] : Matrix (Fin 2) (Fin 2) (ZMod q))^(n+1) = (5+2*s) • 1) :
    5+2*s ≠ 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let T : Matrix (Fin 2) (Fin 2) (ZMod q) := !![2,-1;1,2+s]
  intro hz
  have hsq : T*T = (4+s) • T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two] <;> first | (ring <;> done) | linear_combination -hz
  have hp (k : ℕ) : T^(k+1) = (4+s)^k • T := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ _ (k+1),ih,Matrix.smul_mul,hsq,smul_smul,pow_succ]
  change T^(n+1) = (5+2*s) • 1 at hm
  rw [hp,hz,zero_smul] at hm
  have hentry := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod q) => A 1 0) hm
  have htr : 4+s = 0 := by
    by_contra H
    exact pow_ne_zero n H (by simpa [T] using hentry)
  have hc : (3 : ZMod q) = 0 := by linear_combination 2*htr-hz
  have h3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp hc)
  apply hd h3
  have hs : s = -4 := by linear_combination htr
  rw [hs]
  linear_combination 4*hc

private theorem fermat_filters {n y : ℕ} (hw : IsUnderwoodWitness n y) :
    ∀ q ∈ n.primeFactors, (5+2*(y : ZMod q))^(n-1) = 1 ∧ (5-2*(y : ZMod q))^(n-1) = 1 := by
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have hqN := Nat.dvd_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨h₁,h₂⟩ := local_checks hqN hw
  obtain ⟨hn₁,hn₂⟩ := norm_constraints hqN hw
  have hplus (hh : q = 3) : (y : ZMod q)^2 - 4 ≠ 0 := by subst q; exact three_disc hw hqN
  have hminus (hh : q = 3) : (-(y:ZMod q))^2 - 4 ≠ 0 := by simpa using hplus hh
  have hpz := local_norm_nonzero hp (y : ZMod q) hplus h₁
  have hmz : 5-2*(y:ZMod q) ≠ 0 := by
    simpa [sub_eq_add_neg] using local_norm_nonzero hp (-(y:ZMod q)) hminus (by simpa [sub_eq_add_neg] using h₂)
  have hn := witness_gt_one hw
  have cancel (t : ZMod q) (ht : t ≠ 0) (h : t^(n+1) = t^2) : t^(n-1) = 1 := by
    rw [show n+1 = (n-1)+2 by omega, pow_add] at h
    exact (mul_left_inj' (pow_ne_zero _ ht)).mp (by simpa using h)
  exact ⟨cancel _ hpz hn₁,cancel _ hmz hn₂⟩

/-- For odd nonsquares surviving both norm tests, an exact prime-power component must fail. -/
def H1 : Prop :=
  ∀ n y : ℕ, 1 < n → ¬ n.Prime → Odd n → ¬ IsSquare n →
    jacobiSym ((y:ℤ)^2-4) n = -1 →
    (∀ q ∈ n.primeFactors, (5+2*(y : ZMod q))^(n-1) = 1 ∧ (5-2*(y : ZMod q))^(n-1) = 1) →
    ∃ q ∈ n.primeFactors, let m := q ^ n.factorization q
      let T (s : ZMod m) := (!![2,-1;1,2+s] : Matrix (Fin 2) (Fin 2) (ZMod m))
      (T y)^(n+1) ≠ (5+2*(y : ZMod m)) • 1 ∨ (T (-y))^(n+1) ≠ (5-2*(y : ZMod m)) • 1

/-- Even candidates have residue 2 modulo 12 and a positive Jacobi symbol on their odd part. -/
def H2 : Prop :=
  ∀ n y : ℕ, 2 < n → n % 12 = 2 → Odd y →
    jacobiSym ((y:ℤ)^2-4) (n/2) = 1 →
    (∀ q ∈ n.primeFactors, (5+2*(y : ZMod q))^(n-1) = 1 ∧ (5-2*(y : ZMod q))^(n-1) = 1) →
    ∃ q ∈ n.primeFactors, let m := q ^ n.factorization q
      let T (s : ZMod m) := (!![2,-1;1,2+s] : Matrix (Fin 2) (Fin 2) (ZMod m))
      (T y)^(n+1) ≠ (5+2*(y : ZMod m)) • 1 ∨ (T (-y))^(n+1) ≠ (5-2*(y : ZMod m)) • 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205531.main := by
  intro hOdd hEven n
  refine ⟨prime_has_witness, ?_⟩
  rintro ⟨y,hw⟩
  by_contra hn
  have hgt := witness_gt_one hw
  have hbad (q : ℕ) :
      let m := q ^ n.factorization q
      let T (s : ZMod m) := (!![2,-1;1,2+s] : Matrix (Fin 2) (Fin 2) (ZMod m))
      ¬ ((T y)^(n+1) ≠ (5+2*(y : ZMod m)) • 1 ∨ (T (-y))^(n+1) ≠ (5-2*(y : ZMod m)) • 1) := by
    obtain ⟨h₁,h₂⟩ := local_checks (Nat.ordProj_dvd n q) hw
    exact fun h => h.elim (fun h => h h₁) (fun h => h h₂)
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨hr,hy⟩ := even_residue he hw
    have h2 : n ≠ 2 := fun h => hn (h ▸ Nat.prime_two)
    obtain ⟨q,_,h⟩ := hEven n y (by omega) hr hy (even_symbol hr hy hw) (fermat_filters hw)
    exact hbad q h
  · obtain ⟨q,_,h⟩ := hOdd n y hgt hn ho (odd_not_square ho hw) (odd_symbol ho hw) (fermat_filters hw)
    exact hbad q h

end OMA.R_oeis_a205531_R1
