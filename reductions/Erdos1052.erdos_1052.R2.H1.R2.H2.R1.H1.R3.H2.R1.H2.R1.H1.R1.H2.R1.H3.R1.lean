import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @ywy0728qq-eng
/-
Take the first exponent d at which q reaches -1 modulo p. The square
already divides 1+q^d, so the order does not grow modulo p^2.
If d is a power of two this forces a Fermat number with a distinct
companion prime of the same order. Otherwise remove a prime divisor
of d and put the entire square in the smaller quotient.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2

open scoped Classical in
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    ((P.erase 2).filter (fun p =>
      2 ∈ P ∧ ¬ p ∣ n.factorization 2 ∧
      ∃ d k m : ℕ, 1 < d ∧ d = 2^k ∧ Odd m ∧ n.factorization 2 = d*m ∧
        orderOf (2 : ZMod p) = 2*d ∧ orderOf (2 : ZMod (p^2)) = 2*d ∧
        2*d ∣ p-1 ∧ p^2 ∣ 1+2^d ∧
        ∃ s ∈ P, s ≠ p ∧ s ∣ 1+2^d ∧ orderOf (2 : ZMod s) = 2*d ∧ 2*d ∣ s-1)).card ≤ A

open scoped Classical in
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    ((P.erase 2).filter (fun p =>
      ∃ q ∈ P, (q = 2 ∨ Odd (n.factorization q)) ∧ ¬ p ∣ n.factorization q ∧
      ∃ d m : ℕ, 1 < d ∧ Odd m ∧ n.factorization q = d*m ∧
        orderOf (q : ZMod p) = 2*d ∧ orderOf (q : ZMod (p^2)) = 2*d ∧ 2*d ∣ p-1 ∧
        ∃ t u c : ℕ, t.Prime ∧ Odd t ∧ 0 < u ∧ d = u*t ∧ ¬ p ∣ 1+q^u ∧
          1+q^d = (1+q^u)*c ∧ p^2 ∣ c ∧ c < q^(d-u))).card ≤ B

theorem first_minus_one {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ep : 0 < e)
    (hit : p ∣ 1 + q^e) :
    ∃ d m : ℕ, 0 < d ∧ Odd m ∧ e = d*m ∧
      orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p ∣ q^d+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have q0 : (q : ZMod p) ≠ 0 := by
    intro h
    have dq := (ZMod.natCast_eq_zero_iff q p).mp h
    have dv : p ∣ q^e := dvd_pow dq ep.ne'
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left dv).mp hit))
  have hsum := (ZMod.natCast_eq_zero_iff (1+q^e) p).mpr hit
  push_cast at hsum
  have ne : (q : ZMod p)^e ≠ 1 := by
    intro h
    rw [h] at hsum
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hsum)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dv)
  have minus : (q : ZMod p)^e = -1 := by
    rw [add_comm] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  let a := orderOf (q : ZMod p)
  have af : a ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one q0)
  have ae : a ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, minus]
    norm_num
  obtain ⟨m, hm⟩ := ae
  have mo : Odd m := by
    by_contra h
    obtain ⟨u, hu⟩ := Nat.not_odd_iff_even.mp h
    apply ne
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine ⟨u, ?_⟩
    change e = a * u
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hm, hu]
    ring
  have aev : Even a := by
    have h : Even (a*m) := ⟨e, by rw [← hm, two_mul]⟩
    exact (Nat.even_mul.mp h).resolve_right (Nat.not_even_iff_odd.mpr mo)
  obtain ⟨d, hd⟩ := aev.two_dvd
  have em : e = d*m := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hm, hd, mul_assoc]
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at em; omega)
  have fd : 2*d ∣ p-1 := hd ▸ af
  refine ⟨d, m, dp, mo, em, hd, fd, ?_⟩
  have sq : ((q : ZMod p)^d)^2 = 1 := by
    rw [← pow_mul, mul_comm d 2, ← hd]
    exact pow_orderOf_eq_one _
  have dm : (q : ZMod p)^d = -1 := (sq_eq_one_iff.mp sq).resolve_left (by
    intro h
    apply ne
    rw [em, pow_mul, h, one_pow])
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [dm, neg_add_cancel]

/-- In particular d is minimal: every other exponent giving -1 is a multiple of d. -/
theorem first_divides {p q d t : ℕ} (ord : orderOf (q : ZMod p) = 2*d)
    (hit : p ∣ 1 + q^t) : d ∣ t := by
  have h := (ZMod.natCast_eq_zero_iff (1+q^t) p).mpr hit
  push_cast at h
  rw [add_comm] at h
  have hm : (q : ZMod p)^t = -1 := eq_neg_of_add_eq_zero_left h
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [← ord, orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hm]
  norm_num

theorem square_order {p q d : ℕ} (ord : orderOf (q : ZMod p) = 2*d)
    (sqr : p^2 ∣ 1 + q^d) : orderOf (q : ZMod (p^2)) = 2*d := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr sqr
    push_cast at h
    rw [add_comm] at h
    rw [mul_comm, pow_mul, eq_neg_of_add_eq_zero_left h]
    norm_num
  · let f : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _
    rw [← ord]
    apply orderOf_dvd_of_pow_eq_one
    have h := congrArg f (pow_orderOf_eq_one (q : ZMod (p^2)))
    simpa only [map_pow, map_natCast, map_one] using h

theorem companion_order {s d k : ℕ} (sp : s.Prime) (s2 : s ≠ 2) (dp : 0 < d)
    (hk : d = 2^k) (hs : s ∣ 1+2^d) :
    orderOf (2 : ZMod s) = 2*d ∧ 2*d ∣ s-1 := by
  obtain ⟨u, m, _, mo, um, ord, dv, _⟩ := first_minus_one sp s2 dp hs
  have co : m.Coprime d := by rw [hk]; exact mo.coprime_two_right.pow_right _
  have md : m ∣ d := ⟨u, by rw [um, mul_comm]⟩
  have m1 : m = 1 := Nat.dvd_one.mp (co.dvd_of_dvd_mul_left (by simpa using md))
  rw [m1, mul_one] at um
  rw [um]
  exact ⟨by simpa using ord, dv⟩

theorem smaller_quotient {p q d t : ℕ} (pp : p.Prime) (hq : 1 < q)
    (dp : 0 < d) (tp : t.Prime) (to' : Odd t) (td : t ∣ d)
    (ord : orderOf (q : ZMod p) = 2*d) (sqr : p^2 ∣ 1 + q^d) :
    ∃ u c : ℕ, 0 < u ∧ d = u*t ∧ ¬ p ∣ 1 + q^u ∧
      1 + q^d = (1 + q^u)*c ∧ p^2 ∣ c ∧ c < q^(d-u) := by
  obtain ⟨u, dt⟩ := td
  rw [mul_comm] at dt
  have up : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at dt; omega)
  have ud : u < d := by
    rw [dt]
    simpa only [mul_one] using (Nat.mul_lt_mul_of_pos_left tp.one_lt up)
  have no : ¬ p ∣ 1+q^u := fun h =>
    (not_le.mpr ud) (Nat.le_of_dvd up (first_divides ord h))
  have dv : 1+q^u ∣ 1+q^d := by
    rw [dt, pow_mul]
    simpa using (to'.nat_add_dvd_pow_add_pow 1 (q^u))
  obtain ⟨c, hc⟩ := dv
  have pc : p^2 ∣ c := by
    rw [hc] at sqr
    exact ((pp.coprime_iff_not_dvd.mpr no).pow_left 2).dvd_of_dvd_mul_left sqr
  refine ⟨u, c, up, dt, no, hc, pc, ?_⟩
  have gt : 1 < q^(d-u) := Nat.one_lt_pow (Nat.sub_ne_zero_of_lt ud) hq
  have prod : q^u * q^(d-u) = q^d := by rw [← pow_add, Nat.add_sub_of_le ud.le]
  have h : (1+q^u)*c < (1+q^u)*q^(d-u) := by
    rw [← hc, add_mul, one_mul, prod]
    omega
  exact Nat.lt_of_mul_lt_mul_left h

theorem fermat_other {p d : ℕ} (pp : p.Prime) (dp : 0 < d) (de : Even d)
    (sqr : p^2 ∣ 1+2^d) : ∃ s : ℕ, s.Prime ∧ s ≠ p ∧ s ∣ 1+2^d := by
  by_contra bad
  let N : ℕ := 1 + 2^d
  have nz : N ≠ 0 := by unfold N; positivity
  have pn : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sqr
  have single : N.primeFactors = {p} := by
    ext s
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨sp, dvd, _⟩ := Nat.mem_primeFactors.mp h
      by_contra ne
      exact bad ⟨s, sp, ne, dvd⟩
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨pp, pn, nz⟩
  let a := N.factorization p
  have eq : 1 + 2^d = p^a := by
    have h := Nat.prod_primeFactors_pow_factorization nz
    rw [single, prod_singleton] at h
    exact h
  rcases Nat.even_or_odd a with he | ho
  · obtain ⟨i, hi⟩ := he
    obtain ⟨j, hj⟩ := de
    rw [hi, hj, pow_add, pow_add, ← pow_two, ← pow_two] at eq
    have lt : 2^j < p^i := by
      by_contra! ne
      have := Nat.pow_le_pow_left ne 2
      omega
    have := Nat.pow_le_pow_left (show 2^j+1 ≤ p^i by omega) 2
    have pos : 0 < 2^j := by positivity
    nlinarith
  · have h1 := pp.one_lt
    have sqle := Nat.le_of_dvd (by omega : 0 < 1 + 2^d) sqr
    have gt : p-1 < 2^d := by
      have : p < p^2 := by nlinarith
      omega
    have pe : p ≠ 2 := by
      intro e
      rw [e] at pn
      exact Nat.prime_two.ne_one (Nat.dvd_one.mp
        ((Nat.dvd_add_left (dvd_pow_self 2 dp.ne')).mp pn))
    have pr : 1 ≡ p [MOD p-1] := (Nat.modEq_iff_dvd' h1.le).mpr (dvd_refl _)
    have div : p-1 ∣ 2^d := by
      have h := pr.pow a
      rw [one_pow, ← eq] at h
      simpa using h.dvd'
    obtain ⟨k, le, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
    have kd : k < d := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    let M := 2*(p-1)
    have md : M ∣ 2^d := by
      unfold M
      rw [hk, ← pow_succ']
      exact pow_dvd_pow _ kd
    have c : 1 ≡ p^a [MOD M] := by
      rw [← eq]
      exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using md)
    have b : 1 ≡ p^2 [MOD M] := by
      apply (Nat.modEq_iff_dvd' (by nlinarith)).mpr
      rw [show p^2-1 = (p+1)*(p-1) by
        have hp : p-1+1 = p := by omega
        apply Nat.sub_eq_of_eq_add
        nlinarith [congrArg (fun t => (p+1)*t) hp]]
      have ev : Even (p+1) := (pp.odd_of_ne_two pe).add_odd (by decide)
      exact mul_dvd_mul ev.two_dvd (dvd_refl _)
    obtain ⟨i, hi⟩ := ho
    rw [hi, pow_succ, pow_mul] at c
    have z := c.trans ((b.pow i).mul_right p).symm
    rw [one_pow, one_mul] at z
    have := Nat.le_of_dvd (show 0 < p-1 by omega) z.dvd'
    unfold M at this
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A+B, ?_⟩
  intro n hn four
  have combine {U V : Finset ℕ} (a : U.card ≤ A) (b : V.card ≤ B) :
      (U ∪ V).card ≤ A+B := (card_union_le U V).trans (Nat.add_le_add a b)
  refine le_trans ?_ (combine (ha n hn four) (hb n hn four))
  apply card_le_card
  intro p hp
  obtain ⟨pm, q, hq, src, no, n1, _, hit, high⟩ := mem_filter.mp hp
  obtain ⟨p2, pn⟩ := mem_erase.mp pm
  have pp := Nat.prime_of_mem_primeFactors pn
  have qp := Nat.prime_of_mem_primeFactors hq
  have ep := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨d, m, dp, mo, em, ord, fd, div⟩ := first_minus_one pp p2 ep hit
  have big : 1 < d := by
    by_contra h
    rw [show d = 1 by omega, pow_one] at div
    exact n1 div
  have nd : ¬ p ∣ d := by
    intro h
    apply no
    rw [em]
    exact dvd_mul_of_dvd_left h m
  rw [add_comm] at div
  have sqr := (OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1.square_iff pp p2
    qp.one_lt dp div nd).mpr high
  have ord2 := square_order ord sqr
  rcases d.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, hk⟩|⟨t, tp, td, tOdd⟩
  · have de : Even d := by
      cases k with
      | zero => simp at hk; omega
      | succ k => rw [hk, pow_succ]; exact Nat.even_mul.mpr (Or.inr even_two)
    have q2 : q = 2 := src.resolve_right (by
      rw [em]
      exact fun h => Nat.not_even_iff_odd.mpr h (Nat.even_mul.mpr (Or.inl de)))
    subst q
    obtain ⟨s, sp, ne, sd⟩ := fermat_other pp dp de sqr
    have s2 : s ≠ 2 := by
      intro e
      subst s
      exact Nat.prime_two.ne_one (Nat.dvd_one.mp
        ((Nat.dvd_add_left (dvd_pow_self 2 dp.ne')).mp sd))
    obtain ⟨so, sf⟩ := companion_order sp s2 dp hk sd
    have full : s ∣ 1 + 2^n.factorization 2 := by
      rw [em, pow_mul]
      exact sd.trans (by simpa using (mo.nat_add_dvd_pow_add_pow 1 (2^d)))
    let F := fun z : ℕ => 1+z^n.factorization z
    have prod : (∏ z ∈ n.primeFactors, F z) = 2*n :=
      (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
    have dn : s ∣ 2*n := by
      rw [← prod]
      exact full.trans (dvd_prod_of_mem F hq)
    have sn := Nat.mem_primeFactors.mpr ⟨sp, (sp.dvd_mul.mp dn).resolve_left
      (fun h => s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp h)), hn.2.ne'⟩
    apply mem_union_left
    apply mem_filter.mpr
    exact ⟨pm, hq, no, d, k, m, big, hk, mo, em, by simpa using ord,
      by simpa using ord2, fd, sqr, s, sn, ne, sd, so, sf⟩
  · obtain ⟨u, c, up, dt, early, fac, sq, lt⟩ :=
      smaller_quotient pp qp.one_lt dp tp tOdd td ord sqr
    apply mem_union_right
    exact mem_filter.mpr ⟨pm, q, hq, src, no, d, m, big, mo, em, ord, ord2, fd,
      t, u, c, tp, tOdd, up, dt, early, fac, sq, lt⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
