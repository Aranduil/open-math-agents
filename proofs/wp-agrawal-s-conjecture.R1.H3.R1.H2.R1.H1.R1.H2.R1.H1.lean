import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1

namespace AgrawalR1H3R1H2R1H1R1H2R1H1

open Polynomial

private def sumMod5 {R : Type*} [CommRing R] (P : Polynomial R) (r : Fin 5) : R :=
  P.sum (fun k a => if k % 5 = r.val then a else 0)

private lemma sumMod5_add {R : Type*} [CommRing R] (P Q : Polynomial R) (r : Fin 5) :
    sumMod5 (P + Q) r = sumMod5 P r + sumMod5 Q r := by
  unfold sumMod5
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

private lemma sumMod5_sub {R : Type*} [CommRing R] (P Q : Polynomial R) (r : Fin 5) :
    sumMod5 (P - Q) r = sumMod5 P r - sumMod5 Q r := by
  have h : sumMod5 (P - Q) r + sumMod5 Q r = sumMod5 P r := by
    rw [← sumMod5_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

private lemma sumMod5_monomial {R : Type*} [CommRing R] (k : ℕ) (a : R) (r : Fin 5) :
    sumMod5 (monomial k a) r = if k % 5 = r.val then a else 0 := by
  unfold sumMod5
  apply Polynomial.sum_monomial_index
  simp

private lemma sumMod5_X_pow_five_sub_one_mul {R : Type*} [CommRing R]
    (Q : Polynomial R) (r : Fin 5) :
    sumMod5 ((X ^ 5 - 1) * Q) r = 0 := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [mul_add, sumMod5_add, ih₁, ih₂, add_zero]
  | monomial k a =>
    have hmul : (X ^ 5 - 1) * monomial k a = monomial (k + 5) a - monomial k a := by
      rw [sub_mul, one_mul, X_pow_mul_monomial, add_comm]
    rw [hmul, sumMod5_sub, sumMod5_monomial, sumMod5_monomial]
    have hmod : (k + 5) % 5 = k % 5 := by omega
    rw [hmod, sub_self]

private lemma sumMod5_mul {R : Type*} [CommRing R]
    (P Q : Polynomial R) (r : Fin 5) :
    sumMod5 (P * Q) r =
      sumMod5 P ⟨0, by omega⟩ * sumMod5 Q ⟨r.val, r.isLt⟩ +
      sumMod5 P ⟨1, by omega⟩ * sumMod5 Q ⟨(r.val + 4) % 5, by omega⟩ +
      sumMod5 P ⟨2, by omega⟩ * sumMod5 Q ⟨(r.val + 3) % 5, by omega⟩ +
      sumMod5 P ⟨3, by omega⟩ * sumMod5 Q ⟨(r.val + 2) % 5, by omega⟩ +
      sumMod5 P ⟨4, by omega⟩ * sumMod5 Q ⟨(r.val + 1) % 5, by omega⟩ := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, sumMod5_add, ih₁, ih₂]
    simp only [sumMod5_add]
    ring
  | monomial k a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, sumMod5_add, ih₁, ih₂]
      simp only [sumMod5_add]
      ring
    | monomial l b =>
      rw [monomial_mul_monomial]
      simp only [sumMod5_monomial]
      have hk : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      rcases hk with h0 | h1 | h2 | h3 | h4
      · have hiff : (k + l) % 5 = r.val ↔ l % 5 = r.val := by omega
        simp [h0, hiff]
      · have hiff : (k + l) % 5 = r.val ↔ l % 5 = (r.val + 4) % 5 := by omega
        simp [h1, hiff]
      · have hiff : (k + l) % 5 = r.val ↔ l % 5 = (r.val + 3) % 5 := by omega
        simp [h2, hiff]
      · have hiff : (k + l) % 5 = r.val ↔ l % 5 = (r.val + 2) % 5 := by omega
        simp [h3, hiff]
      · have hiff : (k + l) % 5 = r.val ↔ l % 5 = (r.val + 1) % 5 := by omega
        simp [h4, hiff]

private def mul5 (m : ℕ) (u v : List ℕ) : List ℕ :=
  let u0 := u.getD 0 0
  let u1 := u.getD 1 0
  let u2 := u.getD 2 0
  let u3 := u.getD 3 0
  let u4 := u.getD 4 0
  let v0 := v.getD 0 0
  let v1 := v.getD 1 0
  let v2 := v.getD 2 0
  let v3 := v.getD 3 0
  let v4 := v.getD 4 0
  [(u0 * v0 + u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1) % m,
   (u0 * v1 + u1 * v0 + u2 * v4 + u3 * v3 + u4 * v2) % m,
   (u0 * v2 + u1 * v1 + u2 * v0 + u3 * v4 + u4 * v3) % m,
   (u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + u4 * v4) % m,
   (u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0) % m]

private lemma mul5_lt (m : ℕ) (hm : 0 < m) (u v : List ℕ) :
    ∀ i < 5, (mul5 m u v).getD i 0 < m := by
  intro i hi
  unfold mul5
  interval_cases i <;> exact Nat.mod_lt _ hm

private lemma sumMod5_mul5 (m : ℕ) (P Q : Polynomial (ZMod m)) (u v : List ℕ)
    (hP : ∀ r : Fin 5, sumMod5 P r = ((u.getD r.val 0 : ℕ) : ZMod m))
    (hQ : ∀ r : Fin 5, sumMod5 Q r = ((v.getD r.val 0 : ℕ) : ZMod m)) :
    ∀ r : Fin 5, sumMod5 (P * Q) r = (((mul5 m u v).getD r.val 0 : ℕ) : ZMod m) := by
  intro r
  rw [sumMod5_mul]
  rw [hP ⟨0, by omega⟩, hP ⟨1, by omega⟩, hP ⟨2, by omega⟩, hP ⟨3, by omega⟩, hP ⟨4, by omega⟩]
  rw [hQ, hQ, hQ, hQ, hQ]
  unfold mul5
  fin_cases r <;> simp [ZMod.natCast_mod]

private def pow5Aux (m : ℕ) : ℕ → List ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | f + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then mul5 m acc base else acc
      pow5Aux m f (mul5 m base base) (exp / 2) acc'

private lemma pow5Aux_lt (m : ℕ) (hm : 0 < m) :
    ∀ f base exp acc, (∀ i < 5, acc.getD i 0 < m) →
      ∀ i < 5, (pow5Aux m f base exp acc).getD i 0 < m := by
  intro f
  induction f with
  | zero => intro _ _ acc hacc; exact hacc
  | succ f ih =>
    intro base exp acc hacc
    unfold pow5Aux
    split_ifs with h0 h1
    · exact hacc
    · exact ih _ _ _ (mul5_lt m hm acc base)
    · exact ih _ _ _ hacc

private lemma sumMod5_pow5Aux (m : ℕ) :
    ∀ f (A B : Polynomial (ZMod m)) (base : List ℕ) (exp : ℕ) (acc : List ℕ),
      exp < 2 ^ f →
      (∀ r : Fin 5, sumMod5 A r = ((acc.getD r.val 0 : ℕ) : ZMod m)) →
      (∀ r : Fin 5, sumMod5 B r = ((base.getD r.val 0 : ℕ) : ZMod m)) →
      ∀ r : Fin 5, sumMod5 (A * B ^ exp) r =
        (((pow5Aux m f base exp acc).getD r.val 0 : ℕ) : ZMod m) := by
  intro f
  induction f with
  | zero =>
    intro A B base exp acc hexp hA _ r
    have he0 : exp = 0 := by simp at hexp; omega
    subst he0
    simpa [pow5Aux] using hA r
  | succ f ih =>
    intro A B base exp acc hexp hA hB r
    unfold pow5Aux
    by_cases he0 : exp = 0
    · subst he0
      simpa using hA r
    · have hne : (exp == 0) ≠ true := by simp [he0]
      rw [if_neg hne]
      have hdiv : exp / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hB2 := sumMod5_mul5 m B B base base hB hB
      by_cases hodd : exp % 2 = 1
      · have hob : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [if_pos hob]
        have hAB := sumMod5_mul5 m A B acc base hA hB
        have heq : A * B ^ exp = (A * B) * (B * B) ^ (exp / 2) := by
          have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
          conv_lhs => rw [hexp_eq, pow_succ, pow_mul]
          ring
        rw [heq]
        exact ih (A * B) (B * B) (mul5 m base base) (exp / 2) (mul5 m acc base) hdiv hAB hB2 r
      · have hob : (exp % 2 == 1) ≠ true := by simp [hodd]
        rw [if_neg hob]
        have heq : A * B ^ exp = A * (B * B) ^ (exp / 2) := by
          have hexp_eq : exp = 2 * (exp / 2) := by omega
          conv_lhs => rw [hexp_eq, pow_mul]
          ring
        rw [heq]
        exact ih A (B * B) (mul5 m base base) (exp / 2) acc hdiv hA hB2 r

private def powXSubOne5Fast (m n : ℕ) : List ℕ :=
  pow5Aux m 10 [m - 1, 1, 0, 0, 0] n [1 % m, 0, 0, 0, 0]

private lemma powXSubOne5Fast_lt (m n : ℕ) (hm : 0 < m) :
    ∀ i < 5, (powXSubOne5Fast m n).getD i 0 < m := by
  apply pow5Aux_lt m hm
  intro i hi
  interval_cases i
  · exact Nat.mod_lt 1 hm
  · exact hm
  · exact hm
  · exact hm
  · exact hm

private lemma sumMod5_powXSubOne5Fast (m n : ℕ) (hm : 1 < m) (hn : n < 1024) (r : Fin 5) :
    sumMod5 (((X : Polynomial (ZMod m)) - 1) ^ n) r =
      (((powXSubOne5Fast m n).getD r.val 0 : ℕ) : ZMod m) := by
  have h1 : ∀ s : Fin 5, sumMod5 (1 : Polynomial (ZMod m)) s =
      (([1 % m, 0, 0, 0, 0].getD s.val 0 : ℕ) : ZMod m) := by
    intro s
    have h1m : (1 : Polynomial (ZMod m)) = monomial 0 1 := by
      rw [monomial_zero_left, map_one]
    rw [h1m, sumMod5_monomial]
    fin_cases s <;> simp [ZMod.natCast_mod]
  have hB : ∀ s : Fin 5, sumMod5 ((X : Polynomial (ZMod m)) - 1) s =
      (([m - 1, 1, 0, 0, 0].getD s.val 0 : ℕ) : ZMod m) := by
    intro s
    have hXm : (X : Polynomial (ZMod m)) = monomial 1 1 := by
      simpa using (Polynomial.X_pow_eq_monomial (R := ZMod m) 1)
    have h1m : (1 : Polynomial (ZMod m)) = monomial 0 1 := by
      rw [monomial_zero_left, map_one]
    rw [sumMod5_sub, hXm, h1m, sumMod5_monomial, sumMod5_monomial]
    fin_cases s
    · simp only [Fin.mk_zero, Fin.val_zero, Nat.one_mod, Nat.zero_mod, List.getD_cons_zero]
      norm_num
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    · simp
    · simp
    · simp
    · simp
  have hres := sumMod5_pow5Aux m 10 1 (X - 1) [m - 1, 1, 0, 0, 0] n [1 % m, 0, 0, 0, 0]
    (by omega) h1 hB r
  simpa [powXSubOne5Fast] using hres

private def rhsCoeff (m p r : ℕ) : ℕ :=
  if r = 0 then m - 1 else if r = p % 5 then 1 else 0

private lemma rhsCoeff_lt (m p r : ℕ) (hm : 1 < m) : rhsCoeff m p r < m := by
  unfold rhsCoeff
  split_ifs <;> omega

private lemma sumMod5_X_pow_sub_one_eq (m p : ℕ) (hm : 1 < m) (hp5 : p % 5 ≠ 0) (r : Fin 5) :
    sumMod5 ((X : Polynomial (ZMod m)) ^ p - 1) r = ((rhsCoeff m p r.val : ℕ) : ZMod m) := by
  have hX : (X : Polynomial (ZMod m)) ^ p = monomial p 1 := Polynomial.X_pow_eq_monomial p
  have h1 : (1 : Polynomial (ZMod m)) = monomial 0 1 := by
    rw [monomial_zero_left, map_one]
  rw [sumMod5_sub, hX, h1, sumMod5_monomial, sumMod5_monomial]
  unfold rhsCoeff
  by_cases hr0 : r.val = 0
  · simp only [hr0, hp5, Nat.zero_mod, ↓reduceIte, zero_sub]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  · have h0ne : (0 : ℕ) % 5 ≠ r.val := by omega
    simp only [hr0, h0ne, ↓reduceIte, sub_zero]
    by_cases hrp : r.val = p % 5
    · simp only [hrp, ↓reduceIte, Nat.cast_one]
    · have hpne : p % 5 ≠ r.val := fun h => hrp h.symm
      simp only [hrp, hpne, ↓reduceIte, Nat.cast_zero]

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) f

private def isPrimeNat (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFrom n 2 n

private lemma noDivFrom_of_prime {n d f : ℕ} (hp : n.Prime) (hd : 2 ≤ d) :
    noDivFrom n d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases h1 : d * d > n
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (n % d == 0) = true
      · exfalso
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      · rw [if_neg h2]; exact ih (by omega)

private lemma isPrimeNat_of_prime {n : ℕ} (hp : n.Prime) : isPrimeNat n = true := by
  unfold isPrimeNat
  rw [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hp.two_le, noDivFrom_of_prime hp (by omega)⟩

private def checkOne (p : ℕ) : Bool :=
  if !Nat.ble 301 p || !isPrimeNat p || p == 5 then true
  else
    let m := p * p
    let v := powXSubOne5Fast m p
    (List.range 5).any (fun r => decide (v.getD r 0 ≠ rhsCoeff m p r))

private lemma all_ok : (List.range 601).all checkOne = true := by
  decide +kernel

theorem main : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp hp5 heq
  have hm_gt1 : 1 < p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hm_pos : 0 < p ^ 2 := by omega
  have hpmod5 : p % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have hmem : (X - 1) ^ p - (X ^ p - 1) ∈
      Ideal.span ({(X : Polynomial (ZMod (p ^ 2))) ^ 5 - 1} : Set _) :=
    Ideal.Quotient.eq.mp heq
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp hmem
  have hchk := List.all_eq_true.mp all_ok p (List.mem_range.mpr (by omega))
  unfold checkOne at hchk
  have hble : Nat.ble 301 p = true := Nat.ble_eq.mpr (by omega)
  rw [hble, isPrimeNat_of_prime hp] at hchk
  have hne5 : (p == 5) = false := beq_false_of_ne hp5
  rw [hne5] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    List.any_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  obtain ⟨r, hr5, hne⟩ := hchk
  have hsq_eq : p * p = p ^ 2 := (sq p).symm
  rw [hsq_eq] at hne
  let rf : Fin 5 := ⟨r, hr5⟩
  have h0 : sumMod5 (((X : Polynomial (ZMod (p ^ 2))) - 1) ^ p - (X ^ p - 1)) rf = 0 := by
    rw [hQ]
    exact sumMod5_X_pow_five_sub_one_mul Q rf
  rw [sumMod5_sub] at h0
  have hsum : sumMod5 (((X : Polynomial (ZMod (p ^ 2))) - 1) ^ p) rf =
      sumMod5 ((X : Polynomial (ZMod (p ^ 2))) ^ p - 1) rf := sub_eq_zero.mp h0
  rw [sumMod5_powXSubOne5Fast (p ^ 2) p hm_gt1 (by omega) rf,
      sumMod5_X_pow_sub_one_eq (p ^ 2) p hm_gt1 hpmod5 rf] at hsum
  have hval := congrArg ZMod.val hsum
  have : NeZero (p ^ 2) := ⟨by omega⟩
  rw [ZMod.val_natCast_of_lt (powXSubOne5Fast_lt (p ^ 2) p hm_pos r hr5),
      ZMod.val_natCast_of_lt (rhsCoeff_lt (p ^ 2) p r hm_gt1)] at hval
  exact hne hval

end AgrawalR1H3R1H2R1H1R1H2R1H1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 :=
  AgrawalR1H3R1H2R1H1R1H2R1H1.main
