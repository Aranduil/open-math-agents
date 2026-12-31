import OMAStatements.S_oeis_a277691

-- Credit: @er3s56
-- Source: https://oeis.org/A277691 (Pierre CAMI, terms 2 through 39).
-- At n = 40 we use k = 24075, smaller than the 1216039 listed in revision 26.
-- Only existence is needed here.
-- Statement: @Mingjaam. The Lucas-checking lemmas are adapted from
-- my argument for A261305, reductions/oeis-a261305.R2.lean.
namespace OMA.R_oeis_a277691_R1

-- First count all translates after removing small prime divisors.
def H1 : Prop := ∀ n : ℕ, 40 < n →
  let P := OMA.S_oeis_a277691.primorial n
  let S := (Finset.Ico P (2*P)).filter (fun k =>
    ∀ i : Fin 5, P^19 < ((k + i.val) * P - 1).minFac ^ 20)
  P^6 < 4 * (P.totient * Nat.log 2 P)^5 * S.card

-- Separately count ordered semiprimes by their two prime factors.  The
-- other four translates are only sifted. A tuple may contribute repeatedly.
def H2 : Prop := ∀ n : ℕ, 40 < n →
  let P := OMA.S_oeis_a277691.primorial n
  let D := fun i : Fin 5 => ((Finset.Icc 2 (3*P^2)) ×ˢ (Finset.Icc 2 (3*P^2))).filter (fun v =>
    v.1.Prime ∧ v.2.Prime ∧ v.1 ≤ v.2 ∧ P^19 < v.1^20 ∧
    P ∣ v.1*v.2 + 1 ∧
    (P + i.val)*P ≤ v.1*v.2 + 1 ∧ v.1*v.2 + 1 < (2*P + i.val)*P ∧
    ∀ j : Fin 5, j ≠ i → P^19 < (v.1*v.2 + j.val*P - i.val*P).minFac ^ 20)
  4 * (P.totient * Nat.log 2 P)^5 * (∑ i : Fin 5, (D i).card) ≤ P^6

theorem cast_row {P k : ℕ} (hp : 1 < k * P)
    (h : ∀ i : Fin 5, ((k+i.val)*P-1).Prime) :
    ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (P : ℤ) - 1 + (i : ℤ) * (P : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (P : ℤ) - 1 + (i : ℤ) * (P : ℤ))) := by
  refine ⟨(k : ℤ),fun i => ?_⟩
  have hn : 1 < (k+i.val)*P := by rw [Nat.add_mul]; omega
  have he : (k:ℤ) * P - 1 + (i.val:ℤ) * P = (((k+i.val)*P-1 : ℕ):ℤ) := by
    rw [Int.natCast_sub (by omega : 1 ≤ (k+i.val)*P)]
    push_cast
    ring
  rw [he, Int.natAbs_natCast]
  exact ⟨by omega, h i⟩

-- The cutoff excludes products of three or more primes. This part
-- does not depend on any distribution estimate.
private theorem cube_lt {P q : ℕ} (hP : 6 ≤ P) (hq : P^19 < q^20) :
    3 * P^2 < q^3 := by
  by_contra! h
  have ht : 3^20 ≤ P^17 :=
    (show (3:ℕ)^20 ≤ 6^17 by decide +kernel).trans (Nat.pow_le_pow_left hP 17)
  have hx : (P^19)^3 < (P^19)^3 := calc
    _ < (q^20)^3 := Nat.pow_lt_pow_left hq (by decide)
    _ = (q^3)^20 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 20 3]
    _ ≤ (3*P^2)^20 := Nat.pow_le_pow_left h 20
    _ = 3^20 * P^40 := by rw [mul_pow, ← pow_mul]
    _ ≤ P^17 * P^40 := Nat.mul_le_mul_right _ ht
    _ = (P^19)^3 := by rw [← pow_add, ← pow_mul]
  exact (lt_irrefl _ hx)

private theorem split_two {P m : ℕ} (hP : 6 ≤ P) (hm : 1 < m)
    (hu : m ≤ 3*P^2) (hr : P^19 < m.minFac^20) (hc : ¬ m.Prime) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ m.minFac ≤ m / m.minFac ∧
    m.minFac * (m / m.minFac) = m := by
  let q := m.minFac
  let r := m / q
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have he : q*r = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hl : q ≤ r := Nat.le_of_mul_le_mul_left
    ((show q*q ≤ m by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hc).trans he.ge) hp.pos
  have hr1 : 1 < r := hp.one_lt.trans_le hl
  refine ⟨hp,?_,hl,he⟩
  change r.Prime
  by_contra hb
  have hd : r ∣ m := ⟨q, by rw [Nat.mul_comm, he]⟩
  have ht : q ≤ r.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : r ≠ 1)).two_le ((Nat.minFac_dvd _).trans hd)
  have hh : q^2 ≤ r :=
    (Nat.pow_le_pow_left ht 2).trans (Nat.minFac_sq_le_self (by omega) hb)
  have high : q^3 ≤ 3*P^2 := calc
    q^3 = q*q^2 := by ring
    _ ≤ q*r := Nat.mul_le_mul_left _ hh
    _ = m := he
    _ ≤ _ := hu
  exact (not_lt_of_ge high) (cube_lt hP hr)

private theorem in_box {P k : ℕ} (hP : 6 ≤ P) (h : k ∈ Finset.Ico P (2*P))
    (i : Fin 5) : 1 < (k+i.val)*P ∧ 1 < (k+i.val)*P - 1 ∧
      (k+i.val)*P - 1 ≤ 3*P^2 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp h
  have hb := i.isLt
  have h1 : P ≤ (k + i.val)*P := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (k+i.val)*P ≤ 3*P^2 := calc
    _ ≤ (3*P)*P := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  omega

-- A composite in a sifted tuple determines its two factors. For a fixed
-- position they recover k from qr + 1 = (k+i)P, giving an injection.
set_option maxHeartbeats 2000000 in
private theorem sifted (h1 : H1) (h2 : H2) (n : ℕ) (hn : 40 < n)
    (hp : 6 ≤ OMA.S_oeis_a277691.primorial n) : ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ))) := by
  let P := OMA.S_oeis_a277691.primorial n
  have hP : 6 ≤ P := hp
  let S := (Finset.Ico P (2*P)).filter (fun k =>
    ∀ i : Fin 5, P^19 < ((k + i.val) * P - 1).minFac ^ 20)
  let D := fun i : Fin 5 => ((Finset.Icc 2 (3*P^2)) ×ˢ (Finset.Icc 2 (3*P^2))).filter (fun v =>
    v.1.Prime ∧ v.2.Prime ∧ v.1 ≤ v.2 ∧ P^19 < v.1^20 ∧
    P ∣ v.1*v.2 + 1 ∧
    (P + i.val)*P ≤ v.1*v.2 + 1 ∧ v.1*v.2 + 1 < (2*P + i.val)*P ∧
    ∀ j : Fin 5, j ≠ i → P^19 < (v.1*v.2 + j.val*P - i.val*P).minFac ^ 20)
  let m := fun (i : Fin 5) (k : ℕ) => (k+i.val)*P-1
  let T := fun i => S.filter (fun k => ¬ (m i k).Prime)
  have hcard (i : Fin 5) : (T i).card ≤ (D i).card := by
    let pair := fun k => ((m i k).minFac, m i k / (m i k).minFac)
    have eq (k : ℕ) : (pair k).1 * (pair k).2 = m i k :=
      Nat.mul_div_cancel' (Nat.minFac_dvd _)
    refine Finset.card_le_card_of_injOn pair ?_ ?_
    · intro k hk
      obtain ⟨hs,hc⟩ := Finset.mem_filter.mp (show k ∈ T i from hk)
      obtain ⟨hk,hr⟩ := Finset.mem_filter.mp hs
      have hb := Finset.mem_Ico.mp hk
      obtain ⟨h0,hx,hu⟩ := in_box hP hk i
      obtain ⟨hq,hr',ho,_⟩ := split_two hP hx hu (hr i) hc
      have hqc : (pair k).1 ∣ m i k := ⟨_, (eq k).symm⟩
      have hrc : (pair k).2 ∣ m i k := ⟨(pair k).1, by rw [Nat.mul_comm, eq]⟩
      have qb : (pair k).1 ≤ 3*P^2 := (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hx) hqc).trans hu
      have rb : (pair k).2 ≤ 3*P^2 := (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hx) hrc).trans hu
      have hx' : (pair k).1 * (pair k).2 + 1 = (k+i.val)*P := by
        rw [eq]; exact Nat.sub_add_cancel (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le,qb⟩,
        Finset.mem_Icc.mpr ⟨hr'.two_le,rb⟩⟩, hq, hr', ho, hr i, ?_, ?_, ?_, ?_⟩
      · rw [hx']
        exact dvd_mul_left _ _
      · rw [hx']
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [hx']
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      · intro j _
        have he : (pair k).1 * (pair k).2 + j.val * P - i.val * P = (k+j.val)*P - 1 := by
          rw [Nat.add_mul] at hx' ⊢
          omega
        rw [he]
        exact hr j
    · intro k hk l hl he
      have hv : m i k = m i l := (eq k).symm.trans (by rw [he,eq])
      have pos (j : ℕ) (hj : j ∈ T i) : 1 < (j+i.val)*P :=
        (in_box hP (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1 i).1
      have hk' := pos k hk
      have hl' := pos l hl
      change (k+i.val)*P - 1 = (l+i.val)*P - 1 at hv
      have he' : (k+i.val)*P = (l+i.val)*P := by omega
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (by omega) he')
  have hex : ∃ k ∈ S, ∀ i : Fin 5, (m i k).Prime := by
    by_contra he
    have hsub : S ⊆ Finset.univ.biUnion T := by
      intro k hk
      have : ¬ ∀ i : Fin 5, (m i k).Prime := fun ha => he ⟨k,hk,ha⟩
      obtain ⟨i,hi⟩ := not_forall.mp this
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hk,hi⟩⟩
    have hbound : S.card ≤ ∑ i : Fin 5, (D i).card :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hcard i)))
    have hlow : P^6 < 4 * (P.totient * Nat.log 2 P)^5 * S.card := h1 n hn
    have hu : 4 * (P.totient * Nat.log 2 P)^5 * (∑ i : Fin 5, (D i).card) ≤ P^6 := h2 n hn
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hbound).trans hu)) hlow
  obtain ⟨k,hk,hk'⟩ := hex
  have h0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
  have hkp : P ≤ k * P := Nat.le_mul_of_pos_left _ (by omega)
  exact cast_row (by omega : 1 < k * P) hk'

private theorem C {x : ℕ} {xs : List ℕ} (hx : x.Prime) (hs : ∀ p ∈ xs, Nat.Prime p) :
    ∀ p ∈ x :: xs, Nat.Prime p := by
  intro p hp
  rcases List.mem_cons.mp hp with h | h
  · exact h.symm ▸ hx
  · exact hs p h

private theorem S {x : ℕ} (hx : x.Prime) : ∀ p ∈ [x], Nat.Prime p := by
  intro p hp
  simpa [List.mem_singleton.mp hp] using hx

private theorem factor_mem {q : ℕ} (hq : q.Prime) : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → q ∣ l.prod → q ∈ l := by
  intro l
  induction l with
  | nil => simpa using hq.not_dvd_one
  | cons b l ih =>
    intro hp hd'
    rw [List.prod_cons, hq.dvd_mul] at hd'
    rcases hd' with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hp b (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) h))

-- Exact modular powering in base 64; the kernel checks all the concrete residues.
private theorem L (n a t : ℕ) {qs : List ℕ}
    (hpr : ∀ q ∈ qs, Nat.Prime q)
    (hcheck : qs.prod = n - 1 ∧
      let step : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
        (x.1 ^ 64 % n, x.2.1 / 64, x.2.2 * x.1 ^ (x.2.1 % 64) % n)
      let out := fun e : ℕ => (step^[((t + 5) / 6)] (a, e, 1)).2
      out (n - 1) = (0, 1) ∧ qs.eraseDups.all (fun q =>
        let y := out ((n - 1) / q)
        y.1 == 0 && y.2 % n != 1 % n) = true) :
    n.Prime := by
  let step : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
    (x.1 ^ 64 % n, x.2.1 / 64, x.2.2 * x.1 ^ (x.2.1 % 64) % n)
  let out := fun e : ℕ => (step^[((t + 5) / 6)] (a, e, 1)).2
  have inv (i b e c : ℕ) :
      let x := step^[i] (b, e, c)
      (↑x.2.2 : ZMod n) * (↑x.1 : ZMod n) ^ x.2.1 =
      (↑c : ZMod n) * (↑b : ZMod n) ^ e := by
    induction i generalizing b e c with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      dsimp only [step]
      rw [ih]
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
  have value (e : ℕ) (h : (out e).1 = 0) : (↑a : ZMod n) ^ e = ↑(out e).2 := by
    have he := inv ((t + 5) / 6) a e 1
    dsimp only at he
    change (step^[((t + 5) / 6)] (a, e, 1)).2.1 = 0 at h
    rw [h, pow_zero, mul_one, Nat.cast_one, one_mul] at he
    exact he.symm
  obtain ⟨hprod, h1, hs⟩ := hcheck
  change out (n - 1) = (0, 1) at h1
  refine lucas_primality n ↑a ?_ ?_
  · rw [value _ (by rw [h1]), h1]
    exact Nat.cast_one
  intro q hq hd
  rw [← hprod] at hd
  have he := List.all_eq_true.mp hs q (List.mem_eraseDups.mpr (factor_mem hq qs hpr hd))
  change ((out ((n - 1) / q)).1 == 0 && (out ((n - 1) / q)).2 % n != 1 % n) = true at he
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he
  rw [value _ he.1, ← Nat.cast_one (R := ZMod n)]
  exact fun h => he.2 ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h)

private theorem primorial_step (m r p : ℕ) (h : OMA.S_oeis_a277691.primorial m = r)
    (hp : Nat.Prime p) (hi : Nat.count Nat.Prime p = m) :
    OMA.S_oeis_a277691.primorial (m + 1) = r * p := by
  have he : Nat.nth Nat.Prime m = p := hi ▸ Nat.nth_count hp
  unfold OMA.S_oeis_a277691.primorial at *
  rw [Finset.prod_range_succ, h, he]

private theorem base0 : OMA.S_oeis_a277691.primorial 0 = 1 := by simp [OMA.S_oeis_a277691.primorial]

private theorem row (n k : ℕ) {P : ℕ} (hp : OMA.S_oeis_a277691.primorial n = P) (hl : 1 < k*P)
    (p0 : ((k+0)*P-1).Prime) (p1 : ((k+1)*P-1).Prime) (p2 : ((k+2)*P-1).Prime)
    (p3 : ((k+3)*P-1).Prime) (p4 : ((k+4)*P-1).Prime) :
    ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ))) := by
  rw [hp]
  apply cast_row hl
  intro i
  fin_cases i
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4


private theorem base1 : OMA.S_oeis_a277691.primorial 1 = 2 :=
  primorial_step 0 1 2 base0 (by decide +kernel) (by decide +kernel)

private theorem base2 : OMA.S_oeis_a277691.primorial 2 = 6 :=
  primorial_step 1 2 3 base1 (by decide +kernel) (by decide +kernel)

private theorem base3 : OMA.S_oeis_a277691.primorial 3 = 30 :=
  primorial_step 2 6 5 base2 (by decide +kernel) (by decide +kernel)

private theorem base4 : OMA.S_oeis_a277691.primorial 4 = 210 :=
  primorial_step 3 30 7 base3 (by decide +kernel) (by decide +kernel)

private theorem base5 : OMA.S_oeis_a277691.primorial 5 = 2310 :=
  primorial_step 4 210 11 base4 (by decide +kernel) (by decide +kernel)

private theorem base6 : OMA.S_oeis_a277691.primorial 6 = 30030 :=
  primorial_step 5 2310 13 base5 (by decide +kernel) (by decide +kernel)

private theorem base7 : OMA.S_oeis_a277691.primorial 7 = 510510 :=
  primorial_step 6 30030 17 base6 (by decide +kernel) (by decide +kernel)

private theorem base8 : OMA.S_oeis_a277691.primorial 8 = 9699690 :=
  primorial_step 7 510510 19 base7 (by decide +kernel) (by decide +kernel)

private theorem base9 : OMA.S_oeis_a277691.primorial 9 = 223092870 :=
  primorial_step 8 9699690 23 base8 (by decide +kernel) (by decide +kernel)

private theorem base10 : OMA.S_oeis_a277691.primorial 10 = 6469693230 :=
  primorial_step 9 223092870 29 base9 (by decide +kernel) (by decide +kernel)

private theorem base11 : OMA.S_oeis_a277691.primorial 11 = 200560490130 :=
  primorial_step 10 6469693230 31 base10 (by decide +kernel) (by decide +kernel)

private theorem base12 : OMA.S_oeis_a277691.primorial 12 = 7420738134810 :=
  primorial_step 11 200560490130 37 base11 (by decide +kernel) (by decide +kernel)

private theorem base13 : OMA.S_oeis_a277691.primorial 13 = 304250263527210 :=
  primorial_step 12 7420738134810 41 base12 (by decide +kernel) (by decide +kernel)

private theorem base14 : OMA.S_oeis_a277691.primorial 14 = 13082761331670030 :=
  primorial_step 13 304250263527210 43 base13 (by decide +kernel) (by decide +kernel)

private theorem base15 : OMA.S_oeis_a277691.primorial 15 = 614889782588491410 :=
  primorial_step 14 13082761331670030 47 base14 (by decide +kernel) (by decide +kernel)

private theorem base16 : OMA.S_oeis_a277691.primorial 16 = 32589158477190044730 :=
  primorial_step 15 614889782588491410 53 base15 (by decide +kernel) (by decide +kernel)

private theorem base17 : OMA.S_oeis_a277691.primorial 17 = 1922760350154212639070 :=
  primorial_step 16 32589158477190044730 59 base16 (by decide +kernel) (by decide +kernel)

private theorem base18 : OMA.S_oeis_a277691.primorial 18 = 117288381359406970983270 :=
  primorial_step 17 1922760350154212639070 61 base17 (by decide +kernel) (by decide +kernel)

private theorem base19 : OMA.S_oeis_a277691.primorial 19 = 7858321551080267055879090 :=
  primorial_step 18 117288381359406970983270 67 base18 (by decide +kernel) (by decide +kernel)

private theorem base20 : OMA.S_oeis_a277691.primorial 20 = 557940830126698960967415390 :=
  primorial_step 19 7858321551080267055879090 71 base19 (by decide +kernel) (by decide +kernel)

private theorem base21 : OMA.S_oeis_a277691.primorial 21 = 40729680599249024150621323470 :=
  primorial_step 20 557940830126698960967415390 73 base20 (by decide +kernel) (by decide +kernel)

private theorem base22 : OMA.S_oeis_a277691.primorial 22 = 3217644767340672907899084554130 :=
  primorial_step 21 40729680599249024150621323470 79 base21 (by decide +kernel) (by decide +kernel)

private theorem base23 : OMA.S_oeis_a277691.primorial 23 = 267064515689275851355624017992790 :=
  primorial_step 22 3217644767340672907899084554130 83 base22 (by decide +kernel) (by decide +kernel)

private theorem base24 : OMA.S_oeis_a277691.primorial 24 = 23768741896345550770650537601358310 :=
  primorial_step 23 267064515689275851355624017992790 89 base23 (by decide +kernel) (by decide +kernel)

private theorem base25 : OMA.S_oeis_a277691.primorial 25 = 2305567963945518424753102147331756070 :=
  primorial_step 24 23768741896345550770650537601358310 97 base24 (by decide +kernel) (by decide +kernel)

private theorem base26 : OMA.S_oeis_a277691.primorial 26 = 232862364358497360900063316880507363070 :=
  primorial_step 25 2305567963945518424753102147331756070 101 base25 (by decide +kernel) (by decide +kernel)

private theorem base27 : OMA.S_oeis_a277691.primorial 27 = 23984823528925228172706521638692258396210 :=
  primorial_step 26 232862364358497360900063316880507363070 103 base26 (by decide +kernel) (by decide +kernel)

private theorem base28 : OMA.S_oeis_a277691.primorial 28 = 2566376117594999414479597815340071648394470 :=
  primorial_step 27 23984823528925228172706521638692258396210 107 base27 (by decide +kernel) (by decide +kernel)

private theorem base29 : OMA.S_oeis_a277691.primorial 29 = 279734996817854936178276161872067809674997230 :=
  primorial_step 28 2566376117594999414479597815340071648394470 109 base28 (by decide +kernel) (by decide +kernel)

private theorem base30 : OMA.S_oeis_a277691.primorial 30 = 31610054640417607788145206291543662493274686990 :=
  primorial_step 29 279734996817854936178276161872067809674997230 113 base29 (by decide +kernel) (by decide +kernel)

private theorem base31 : OMA.S_oeis_a277691.primorial 31 = 4014476939333036189094441199026045136645885247730 :=
  primorial_step 30 31610054640417607788145206291543662493274686990 127 base30 (by decide +kernel) (by decide +kernel)

private theorem base32 : OMA.S_oeis_a277691.primorial 32 = 525896479052627740771371797072411912900610967452630 :=
  primorial_step 31 4014476939333036189094441199026045136645885247730 131 base31 (by decide +kernel) (by decide +kernel)

private theorem base33 : OMA.S_oeis_a277691.primorial 33 = 72047817630210000485677936198920432067383702541010310 :=
  primorial_step 32 525896479052627740771371797072411912900610967452630 137 base32 (by decide +kernel) (by decide +kernel)

private theorem base34 : OMA.S_oeis_a277691.primorial 34 = 10014646650599190067509233131649940057366334653200433090 :=
  primorial_step 33 72047817630210000485677936198920432067383702541010310 139 base33 (by decide +kernel) (by decide +kernel)

private theorem base35 : OMA.S_oeis_a277691.primorial 35 = 1492182350939279320058875736615841068547583863326864530410 :=
  primorial_step 34 10014646650599190067509233131649940057366334653200433090 149 base34 (by decide +kernel) (by decide +kernel)

private theorem base36 : OMA.S_oeis_a277691.primorial 36 = 225319534991831177328890236228992001350685163362356544091910 :=
  primorial_step 35 1492182350939279320058875736615841068547583863326864530410 151 base35 (by decide +kernel) (by decide +kernel)

private theorem base37 : OMA.S_oeis_a277691.primorial 37 = 35375166993717494840635767087951744212057570647889977422429870 :=
  primorial_step 36 225319534991831177328890236228992001350685163362356544091910 157 base36 (by decide +kernel) (by decide +kernel)

private theorem base38 : OMA.S_oeis_a277691.primorial 38 = 5766152219975951659023630035336134306565384015606066319856068810 :=
  primorial_step 37 35375166993717494840635767087951744212057570647889977422429870 163 base37 (by decide +kernel) (by decide +kernel)

private theorem base39 : OMA.S_oeis_a277691.primorial 39 = 962947420735983927056946215901134429196419130606213075415963491270 :=
  primorial_step 38 5766152219975951659023630035336134306565384015606066319856068810 167 base38 (by decide +kernel) (by decide +kernel)

private theorem base40 : OMA.S_oeis_a277691.primorial 40 = 166589903787325219380851695350896256250980509594874862046961683989710 :=
  primorial_step 39 962947420735983927056946215901134429196419130606213075415963491270 173 base39 (by decide +kernel) (by decide +kernel)

private theorem six_le_primorial {n : ℕ} (hn : 2 ≤ n) : 6 ≤ OMA.S_oeis_a277691.primorial n := by
  have hp : 0 < OMA.S_oeis_a277691.primorial n := by
    unfold OMA.S_oeis_a277691.primorial
    apply Finset.prod_pos
    intro i _
    exact (Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime i).pos
  have hd : OMA.S_oeis_a277691.primorial 2 ∣ OMA.S_oeis_a277691.primorial n :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hn)
  rw [base2] at hd
  exact Nat.le_of_dvd hp hd


set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
private theorem block20 : ∀ n : ℕ, 2 ≤ n → n ≤ 20 →
    ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ))) := by
  have p0 : Nat.Prime 5 := by norm_num
  have p1 : Nat.Prime 11 := by norm_num
  have p2 : Nat.Prime 17 := by norm_num
  have p3 : Nat.Prime 23 := by norm_num
  have p4 : Nat.Prime 29 := by norm_num
  have r2 := row 2 1 base2 (by decide +kernel) p0 p1 p2 p3 p4
  have p5 : Nat.Prime 359 := by norm_num
  have p6 : Nat.Prime 389 := by norm_num
  have p7 : Nat.Prime 419 := by norm_num
  have p8 : Nat.Prime 449 := by norm_num
  have p9 : Nat.Prime 479 := by norm_num
  have r3 := row 3 12 base3 (by decide +kernel) p5 p6 p7 p8 p9
  have p10 : Nat.Prime 2 := by norm_num
  have p11 : Nat.Prime 127 := by norm_num
  have p12 : Nat.Prime 587 := by norm_num
  have p13 := L 149099 2 18 (C p10 (C p11 (S p12))) (by decide +kernel)
  have p14 : Nat.Prime 163 := by norm_num
  have p15 : Nat.Prime 229 := by norm_num
  have p16 := L 149309 2 18 (C p10 (C p10 (C p14 (S p15)))) (by decide +kernel)
  have p17 : Nat.Prime 3 := by norm_num
  have p18 : Nat.Prime 283 := by norm_num
  have p19 := L 1699 3 11 (C p10 (C p17 (S p18))) (by decide +kernel)
  have p20 := L 37379 2 16 (C p10 (C p1 (S p19))) (by decide +kernel)
  have p21 := L 74759 11 17 (C p10 (S p20)) (by decide +kernel)
  have p22 := L 149519 13 18 (C p10 (S p21)) (by decide +kernel)
  have p23 : Nat.Prime 7 := by norm_num
  have p24 : Nat.Prime 167 := by norm_num
  have p25 := L 2339 2 12 (C p10 (C p23 (S p24))) (by decide +kernel)
  have p26 := L 4679 11 13 (C p10 (S p25)) (by decide +kernel)
  have p27 := L 149729 3 18 (C p10 (C p10 (C p10 (C p10 (C p10 (S p26)))))) (by decide +kernel)
  have p28 : Nat.Prime 61 := by norm_num
  have p29 : Nat.Prime 307 := by norm_num
  have p30 := L 1229 2 11 (C p10 (C p10 (S p29))) (by decide +kernel)
  have p31 := L 149939 2 18 (C p10 (C p28 (S p30))) (by decide +kernel)
  have r4 := row 4 710 base4 (by decide +kernel) p13 p16 p22 p27 p31
  have p32 := L 616769 3 20 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p3 (S p7)))))))) (by decide +kernel)
  have p33 : Nat.Prime 569 := by norm_num
  have p34 := L 154769 3 18 (C p10 (C p10 (C p10 (C p10 (C p2 (S p33)))))) (by decide +kernel)
  have p35 := L 309539 2 19 (C p10 (S p34)) (by decide +kernel)
  have p36 := L 619079 13 20 (C p10 (S p35)) (by decide +kernel)
  have p37 : Nat.Prime 59 := by norm_num
  have p38 : Nat.Prime 47 := by norm_num
  have p39 := L 2633 3 12 (C p10 (C p10 (C p10 (C p23 (S p38))))) (by decide +kernel)
  have p40 := L 621389 2 20 (C p10 (C p10 (C p37 (S p39)))) (by decide +kernel)
  have p41 : Nat.Prime 109 := by norm_num
  have p42 : Nat.Prime 13 := by norm_num
  have p43 := L 2861 2 12 (C p10 (C p10 (C p0 (C p1 (S p42))))) (by decide +kernel)
  have p44 := L 623699 2 20 (C p10 (C p41 (S p43))) (by decide +kernel)
  have p45 := L 4603 2 13 (C p10 (C p17 (C p42 (S p37)))) (by decide +kernel)
  have p46 := L 626009 3 20 (C p10 (C p10 (C p10 (C p2 (S p45))))) (by decide +kernel)
  have r5 := row 5 267 base5 (by decide +kernel) p32 p36 p40 p44 p46
  have p47 : Nat.Prime 107 := by norm_num
  have p48 : Nat.Prime 41 := by norm_num
  have p49 := L 2789 2 12 (C p10 (C p10 (C p2 (S p48)))) (by decide +kernel)
  have p50 := L 4774769 3 23 (C p10 (C p10 (C p10 (C p10 (C p47 (S p49)))))) (by decide +kernel)
  have p51 : Nat.Prime 97 := by norm_num
  have p52 := L 24767 5 15 (C p10 (C p23 (C p4 (S p28)))) (by decide +kernel)
  have p53 := L 4804799 29 23 (C p10 (C p51 (S p52))) (by decide +kernel)
  have p54 : Nat.Prime 79 := by norm_num
  have p55 := L 201451 2 18 (C p10 (C p17 (C p0 (C p0 (C p2 (S p54)))))) (by decide +kernel)
  have p56 := L 1208707 2 21 (C p10 (C p17 (S p55))) (by decide +kernel)
  have p57 := L 4834829 2 23 (C p10 (C p10 (S p56))) (by decide +kernel)
  have p58 : Nat.Prime 73 := by norm_num
  have p59 := L 35771 6 16 (C p10 (C p0 (C p23 (C p23 (S p58))))) (by decide +kernel)
  have p60 := L 2432429 2 22 (C p10 (C p10 (C p2 (S p59)))) (by decide +kernel)
  have p61 := L 4864859 2 23 (C p10 (S p60)) (by decide +kernel)
  have p62 : Nat.Prime 653 := by norm_num
  have p63 : Nat.Prime 937 := by norm_num
  have p64 := L 4894889 3 23 (C p10 (C p10 (C p10 (C p62 (S p63))))) (by decide +kernel)
  have r6 := row 6 159 base6 (by decide +kernel) p50 p53 p57 p61 p64
  have p65 : Nat.Prime 349 := by norm_num
  have p66 := L 30713 3 15 (C p10 (C p10 (C p10 (C p1 (S p65))))) (by decide +kernel)
  have p67 := L 83723639 19 27 (C p10 (C p4 (C p38 (S p66)))) (by decide +kernel)
  have p68 : Nat.Prime 19 := by norm_num
  have p69 : Nat.Prime 577 := by norm_num
  have p70 := L 2309 2 12 (C p10 (C p10 (S p69))) (by decide +kernel)
  have p71 := L 46181 2 16 (C p10 (C p10 (C p0 (S p70)))) (by decide +kernel)
  have p72 := L 21058537 5 25 (C p10 (C p10 (C p10 (C p17 (C p68 (S p71)))))) (by decide +kernel)
  have p73 := L 84234149 2 27 (C p10 (C p10 (S p72))) (by decide +kernel)
  have p74 : Nat.Prime 43 := by norm_num
  have p75 : Nat.Prime 953 := by norm_num
  have p76 := L 985403 2 20 (C p10 (C p1 (C p38 (S p75)))) (by decide +kernel)
  have p77 := L 84744659 2 27 (C p10 (C p74 (S p76))) (by decide +kernel)
  have p78 := L 3469 2 12 (C p10 (C p10 (C p17 (C p2 (S p2))))) (by decide +kernel)
  have p79 := L 83257 5 17 (C p10 (C p10 (C p10 (C p17 (S p78))))) (by decide +kernel)
  have p80 := L 85255169 3 27 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (S p79))))))))))) (by decide +kernel)
  have p81 : Nat.Prime 271 := by norm_num
  have p82 := L 1627 3 11 (C p10 (C p17 (S p81))) (by decide +kernel)
  have p83 : Nat.Prime 599 := by norm_num
  have p84 := L 26357 2 15 (C p10 (C p10 (C p1 (S p83)))) (by decide +kernel)
  have p85 := L 85765679 23 27 (C p10 (C p82 (S p84))) (by decide +kernel)
  have r7 := row 7 164 base7 (by decide +kernel) p67 p73 p77 p80 p85
  have p86 : Nat.Prime 181 := by norm_num
  have p87 : Nat.Prime 433 := by norm_num
  have p88 := L 2351 13 12 (C p10 (C p0 (C p0 (S p38)))) (by decide +kernel)
  have p89 := L 4703 5 13 (C p10 (S p88)) (by decide +kernel)
  have p90 := L 737176439 23 30 (C p10 (C p86 (C p87 (S p89)))) (by decide +kernel)
  have p91 : Nat.Prime 647 := by norm_num
  have p92 : Nat.Prime 53 := by norm_num
  have p93 := L 1061 2 11 (C p10 (C p10 (C p0 (S p92)))) (by decide +kernel)
  have p94 := L 23339879 29 25 (C p10 (C p2 (C p91 (S p93)))) (by decide +kernel)
  have p95 := L 746876129 3 30 (C p10 (C p10 (C p10 (C p10 (C p10 (S p94)))))) (by decide +kernel)
  have p96 : Nat.Prime 499 := by norm_num
  have p97 := L 10529 3 14 (C p10 (C p10 (C p10 (C p10 (C p10 (C p23 (S p38))))))) (by decide +kernel)
  have p98 := L 189523 3 18 (C p10 (C p17 (C p17 (S p97)))) (by decide +kernel)
  have p99 := L 378287909 2 29 (C p10 (C p10 (C p96 (S p98)))) (by decide +kernel)
  have p100 := L 756575819 2 30 (C p10 (S p99)) (by decide +kernel)
  have p101 := L 7753 10 13 (C p10 (C p10 (C p10 (C p17 (C p2 (S p68)))))) (by decide +kernel)
  have p102 : Nat.Prime 71 := by norm_num
  have p103 := L 24709 2 15 (C p10 (C p10 (C p17 (C p4 (S p102))))) (by decide +kernel)
  have p104 := L 766275509 2 30 (C p10 (C p10 (C p101 (S p103)))) (by decide +kernel)
  have p105 : Nat.Prime 31 := by norm_num
  have p106 := L 2357 2 12 (C p10 (C p10 (C p68 (S p105)))) (by decide +kernel)
  have p107 := L 212131 2 18 (C p10 (C p17 (C p17 (C p0 (S p106))))) (by decide +kernel)
  have p108 := L 775975199 23 30 (C p10 (C p105 (C p37 (S p107)))) (by decide +kernel)
  have r8 := row 8 76 base8 (by decide +kernel) p90 p95 p100 p104 p108
  have p109 := L 1217 3 11 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (S p68))))))) (by decide +kernel)
  have p110 := L 92102561 3 27 (C p10 (C p10 (C p10 (C p10 (C p10 (C p0 (C p1 (C p74 (S p109))))))))) (by decide +kernel)
  have p111 := L 20078358299 2 35 (C p10 (C p41 (S p110))) (by decide +kernel)
  have p112 := L 2399 11 12 (C p10 (C p1 (S p41))) (by decide +kernel)
  have p113 := L 3889 11 12 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (C p17 (S p17))))))))) (by decide +kernel)
  have p114 := L 634420349 2 30 (C p10 (C p10 (C p2 (C p112 (S p113))))) (by decide +kernel)
  have p115 := L 20301451169 3 35 (C p10 (C p10 (C p10 (C p10 (C p10 (S p114)))))) (by decide +kernel)
  have p116 := L 2593 7 12 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (S p17))))))))) (by decide +kernel)
  have p117 : Nat.Prime 593 := by norm_num
  have p118 := L 3957683 2 22 (C p10 (C p38 (C p102 (S p117)))) (by decide +kernel)
  have p119 := L 20524544039 29 35 (C p10 (C p116 (S p118))) (by decide +kernel)
  have p120 : Nat.Prime 251 := by norm_num
  have p121 := L 1307 2 11 (C p10 (S p62)) (by decide +kernel)
  have p122 := L 20747636909 2 35 (C p10 (C p10 (C p51 (C p14 (C p120 (S p121)))))) (by decide +kernel)
  have p123 := L 2609 3 12 (C p10 (C p10 (C p10 (C p10 (S p14))))) (by decide +kernel)
  have p124 : Nat.Prime 313 := by norm_num
  have p125 := L 4018921 37 22 (C p10 (C p10 (C p10 (C p17 (C p0 (C p47 (S p124))))))) (by decide +kernel)
  have p126 := L 20970729779 2 35 (C p10 (C p123 (S p125))) (by decide +kernel)
  have r9 := row 9 90 base9 (by decide +kernel) p111 p115 p119 p122 p126
  have p127 : Nat.Prime 67 := by norm_num
  have p128 := L 1009 11 10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (S p23))))))) (by decide +kernel)
  have p129 : Nat.Prime 503 := by norm_num
  have p130 := L 1291 2 11 (C p10 (C p17 (C p0 (S p74)))) (by decide +kernel)
  have p131 := L 32468651 2 25 (C p10 (C p0 (C p0 (C p129 (S p130))))) (by decide +kernel)
  have p132 := L 26339738562637 5 45 (C p10 (C p10 (C p17 (C p127 (C p128 (S p131)))))) (by decide +kernel)
  have p133 := L 105358954250549 2 47 (C p10 (C p10 (S p132))) (by decide +kernel)
  have p134 : Nat.Prime 839 := by norm_num
  have p135 := L 3329 3 12 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (S p42))))))))) (by decide +kernel)
  have p136 := L 19934053 5 25 (C p10 (C p10 (C p17 (C p96 (S p135))))) (by decide +kernel)
  have p137 := L 62792266951 7 36 (C p10 (C p17 (C p17 (C p0 (C p0 (C p23 (S p136))))))) (by decide +kernel)
  have p138 := L 105365423943779 2 47 (C p10 (C p134 (S p137))) (by decide +kernel)
  have p139 : Nat.Prime 607 := by norm_num
  have p140 := L 7561 13 13 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (C p0 (S p23)))))))) (by decide +kernel)
  have p141 := L 4158551 11 22 (C p10 (C p0 (C p0 (C p1 (S p140))))) (by decide +kernel)
  have p142 := L 105371893637009 3 47 (C p10 (C p10 (C p10 (C p10 (C p139 (C p123 (S p141))))))) (by decide +kernel)
  have p143 : Nat.Prime 659 := by norm_num
  have p144 := L 9227 2 14 (C p10 (C p23 (S p143))) (by decide +kernel)
  have p145 := L 10789 2 14 (C p10 (C p10 (C p17 (C p4 (S p105))))) (by decide +kernel)
  have p146 := L 7351 6 13 (C p10 (C p17 (C p0 (C p0 (C p23 (S p23)))))) (by decide +kernel)
  have p147 := L 529273 5 20 (C p10 (C p10 (C p10 (C p17 (C p17 (S p146)))))) (by decide +kernel)
  have p148 := L 105378363330239 41 47 (C p10 (C p144 (C p145 (S p147)))) (by decide +kernel)
  have p149 : Nat.Prime 37 := by norm_num
  have p150 : Nat.Prime 139 := by norm_num
  have p151 := L 1103 5 11 (C p10 (C p68 (S p4))) (by decide +kernel)
  have p152 := L 2146439 7 22 (C p10 (C p23 (C p150 (S p151)))) (by decide +kernel)
  have p153 := L 81564683 2 27 (C p10 (C p68 (S p152))) (by decide +kernel)
  have p154 := L 712059682591 3 40 (C p10 (C p17 (C p17 (C p0 (C p51 (S p153)))))) (by decide +kernel)
  have p155 := L 105384833023469 2 47 (C p10 (C p10 (C p149 (S p154)))) (by decide +kernel)
  have r10 := row 10 16285 base10 (by decide +kernel) p133 p138 p142 p148 p155
  have p156 : Nat.Prime 239 := by norm_num
  have p157 := L 62141 2 16 (C p10 (C p10 (C p0 (C p42 (S p156))))) (by decide +kernel)
  have p158 : Nat.Prime 857 := by norm_num
  have p159 := L 9718381 2 24 (C p10 (C p10 (C p17 (C p17 (C p17 (C p17 (C p0 (C p23 (S p158))))))))) (by decide +kernel)
  have p160 := L 97183811 2 27 (C p10 (C p0 (S p159))) (by decide +kernel)
  have p161 := L 1749308599 6 31 (C p10 (C p17 (C p17 (S p160)))) (by decide +kernel)
  have p162 := L 217407571300919 41 48 (C p10 (C p157 (S p161))) (by decide +kernel)
  have p163 := L 434815142601839 37 49 (C p10 (S p162)) (by decide +kernel)
  have p164 : Nat.Prime 131 := by norm_num
  have p165 : Nat.Prime 193 := by norm_num
  have p166 : Nat.Prime 199 := by norm_num
  have p167 := L 5573 2 13 (C p10 (C p10 (C p23 (S p166)))) (by decide +kernel)
  have p168 := L 32267671 3 25 (C p10 (C p17 (C p0 (C p165 (S p167))))) (by decide +kernel)
  have p169 := L 1699280090203 3 41 (C p10 (C p17 (C p127 (C p164 (S p168))))) (by decide +kernel)
  have p170 := L 435015703091969 3 49 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (S p169))))))))) (by decide +kernel)
  have p171 : Nat.Prime 269 := by norm_num
  have p172 : Nat.Prime 277 := by norm_num
  have p173 := L 1109 2 11 (C p10 (C p10 (S p172))) (by decide +kernel)
  have p174 := L 6287 7 13 (C p10 (C p23 (S p8))) (by decide +kernel)
  have p175 : Nat.Prime 151 := by norm_num
  have p176 := L 2417 3 12 (C p10 (C p10 (C p10 (C p10 (S p175))))) (by decide +kernel)
  have p177 := L 14503 3 14 (C p10 (C p17 (S p176))) (by decide +kernel)
  have p178 := L 217608131791049 3 48 (C p10 (C p10 (C p10 (C p171 (C p173 (C p174 (S p177))))))) (by decide +kernel)
  have p179 := L 435216263582099 2 49 (C p10 (S p178)) (by decide +kernel)
  have p180 : Nat.Prime 751 := by norm_num
  have p181 := L 584279 11 20 (C p10 (C p6 (S p180))) (by decide +kernel)
  have p182 := L 42967 3 16 (C p10 (C p17 (C p17 (C p23 (C p1 (S p105)))))) (by decide +kernel)
  have p183 := L 687473 3 20 (C p10 (C p10 (C p10 (C p10 (S p182))))) (by decide +kernel)
  have p184 := L 435416824072229 2 49 (C p10 (C p10 (C p81 (C p181 (S p183))))) (by decide +kernel)
  have p185 := L 1033 5 11 (C p10 (C p10 (C p10 (C p17 (S p74))))) (by decide +kernel)
  have p186 := L 1427 2 11 (C p10 (C p3 (S p105))) (by decide +kernel)
  have p187 := L 1223 5 11 (C p10 (C p42 (S p38))) (by decide +kernel)
  have p188 := L 147757969 11 28 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p134 (S p187)))))))) (by decide +kernel)
  have p189 := L 435617384562359 53 49 (C p10 (C p185 (C p186 (S p188)))) (by decide +kernel)
  have r11 := row 11 2168 base11 (by decide +kernel) p163 p170 p179 p184 p189
  have p190 : Nat.Prime 89 := by norm_num
  have p191 : Nat.Prime 149 := by norm_num
  have p192 := L 2087 5 12 (C p10 (C p23 (S p191))) (by decide +kernel)
  have p193 := L 5437 5 13 (C p10 (C p10 (C p17 (C p17 (S p175))))) (by decide +kernel)
  have p194 := L 18143 5 15 (C p10 (C p38 (S p165))) (by decide +kernel)
  have p195 := L 789147929 3 30 (C p10 (C p10 (C p10 (C p193 (S p194))))) (by decide +kernel)
  have p196 := L 28436268532591919 59 55 (C p10 (C p190 (C p51 (C p192 (S p195))))) (by decide +kernel)
  have p197 := L 4691 2 13 (C p10 (C p0 (C p23 (S p127)))) (by decide +kernel)
  have p198 : Nat.Prime 179 := by norm_num
  have p199 := L 6803 2 13 (C p10 (C p68 (S p198))) (by decide +kernel)
  have p200 := L 40819 3 16 (C p10 (C p17 (S p199))) (by decide +kernel)
  have p201 : Nat.Prime 997 := by norm_num
  have p202 := L 18568129 7 25 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p51 (S p201))))))))) (by decide +kernel)
  have p203 := L 28443689270726729 3 55 (C p10 (C p10 (C p10 (C p197 (C p200 (S p202)))))) (by decide +kernel)
  have p204 := L 1979 2 11 (C p10 (C p3 (S p74))) (by decide +kernel)
  have p205 := L 2753 3 12 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (S p74))))))) (by decide +kernel)
  have p206 := L 8009 3 13 (C p10 (C p10 (C p10 (C p23 (C p1 (S p42)))))) (by decide +kernel)
  have p207 := L 88195109 2 27 (C p10 (C p10 (C p205 (S p206)))) (by decide +kernel)
  have p208 := L 1058341309 2 30 (C p10 (C p10 (C p17 (S p207)))) (by decide +kernel)
  have p209 := L 25400191417 5 35 (C p10 (C p10 (C p10 (C p17 (S p208))))) (by decide +kernel)
  have p210 := L 28451110008861539 2 55 (C p10 (C p18 (C p204 (S p209)))) (by decide +kernel)
  have p211 : Nat.Prime 443 := by norm_num
  have p212 := L 279977 3 19 (C p10 (C p10 (C p10 (C p54 (S p211))))) (by decide +kernel)
  have p213 := L 3919679 11 22 (C p10 (C p23 (S p212))) (by decide +kernel)
  have p214 : Nat.Prime 409 := by norm_num
  have p215 := L 1637 2 11 (C p10 (C p10 (S p214))) (by decide +kernel)
  have p216 := L 5156551 11 23 (C p10 (C p17 (C p17 (C p0 (C p0 (C p23 (S p215))))))) (by decide +kernel)
  have p217 := L 1815105953 3 31 (C p10 (C p10 (C p10 (C p10 (C p10 (C p1 (S p216))))))) (by decide +kernel)
  have p218 := L 28458530746996349 2 55 (C p10 (C p10 (C p213 (S p217)))) (by decide +kernel)
  have p219 := L 1171 2 11 (C p10 (C p17 (C p17 (C p0 (S p42))))) (by decide +kernel)
  have p220 := L 1609 7 11 (C p10 (C p10 (C p10 (C p17 (S p127))))) (by decide +kernel)
  have p221 := L 4751 19 13 (C p10 (C p0 (C p0 (C p0 (S p68))))) (by decide +kernel)
  have p222 := L 712651 2 20 (C p10 (C p17 (C p0 (C p0 (S p221))))) (by decide +kernel)
  have p223 := L 75541007 5 27 (C p10 (C p92 (S p222))) (by decide +kernel)
  have p224 := L 3777050351 7 32 (C p10 (C p0 (C p0 (S p223)))) (by decide +kernel)
  have p225 := L 14232975742565579 6 54 (C p10 (C p219 (C p220 (S p224)))) (by decide +kernel)
  have p226 := L 28465951485131159 41 55 (C p10 (S p225)) (by decide +kernel)
  have r12 := row 12 3832 base12 (by decide +kernel) p196 p203 p210 p218 p226
  have p227 : Nat.Prime 941 := by norm_num
  have p228 := L 5647 3 13 (C p10 (C p17 (S p227))) (by decide +kernel)
  have p229 := L 42488029 2 26 (C p10 (C p10 (C p17 (C p17 (C p1 (C p68 (S p228))))))) (by decide +kernel)
  have p230 : Nat.Prime 113 := by norm_num
  have p231 : Nat.Prime 293 := by norm_num
  have p232 := L 869707213 2 30 (C p10 (C p10 (C p17 (C p1 (C p230 (C p166 (S p231))))))) (by decide +kernel)
  have p233 := L 2364937298397003329 3 62 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p229 (S p232)))))))) (by decide +kernel)
  have p234 := L 1021 10 10 (C p10 (C p10 (C p17 (C p0 (S p2))))) (by decide +kernel)
  have p235 := L 8011 14 13 (C p10 (C p17 (C p17 (C p0 (S p190))))) (by decide +kernel)
  have p236 : Nat.Prime 157 := by norm_num
  have p237 := L 1887181 2 21 (C p10 (C p10 (C p17 (C p0 (C p102 (S p211)))))) (by decide +kernel)
  have p238 := L 72294129749 2 37 (C p10 (C p10 (C p28 (C p236 (S p237))))) (by decide +kernel)
  have p239 := L 144588259499 2 38 (C p10 (S p238)) (by decide +kernel)
  have p240 := L 2365241548660530539 2 62 (C p10 (C p234 (C p235 (S p239)))) (by decide +kernel)
  have p241 : Nat.Prime 83 := by norm_num
  have p242 := L 6163 3 13 (C p10 (C p17 (C p42 (S p54)))) (by decide +kernel)
  have p243 := L 6471151 7 23 (C p10 (C p17 (C p0 (C p0 (C p23 (S p242)))))) (by decide +kernel)
  have p244 := L 1889576093 2 31 (C p10 (C p10 (C p58 (S p243)))) (by decide +kernel)
  have p245 := L 56687282791 6 36 (C p10 (C p17 (C p0 (S p244)))) (by decide +kernel)
  have p246 := L 106345342515917 2 47 (C p10 (C p10 (C p23 (C p127 (S p245))))) (by decide +kernel)
  have p247 := L 2365545798924057749 2 62 (C p10 (C p10 (C p127 (C p241 (S p246))))) (by decide +kernel)
  have p248 := L 339151 3 19 (C p10 (C p17 (C p0 (C p0 (C p23 (C p2 (S p68))))))) (by decide +kernel)
  have p249 : Nat.Prime 197 := by norm_num
  have p250 : Nat.Prime 911 := by norm_num
  have p251 := L 111143 5 17 (C p10 (C p28 (S p250))) (by decide +kernel)
  have p252 := L 1970565391 6 31 (C p10 (C p17 (C p17 (C p0 (C p249 (S p251)))))) (by decide +kernel)
  have p253 := L 59116961731 2 36 (C p10 (C p17 (C p0 (S p252)))) (by decide +kernel)
  have p254 := L 2365850049187584959 53 62 (C p10 (C p37 (C p248 (S p253)))) (by decide +kernel)
  have p255 := L 931573 2 20 (C p10 (C p10 (C p17 (C p17 (C p230 (S p15)))))) (by decide +kernel)
  have p256 : Nat.Prime 571 := by norm_num
  have p257 := L 12739 2 14 (C p10 (C p17 (C p1 (S p165)))) (by decide +kernel)
  have p258 := L 1121033 3 21 (C p10 (C p10 (C p10 (C p1 (S p257))))) (by decide +kernel)
  have p259 := L 1280219687 5 31 (C p10 (C p256 (S p258))) (by decide +kernel)
  have p260 := L 317494482377 3 39 (C p10 (C p10 (C p10 (C p105 (S p259))))) (by decide +kernel)
  have p261 := L 2366154299451112169 3 62 (C p10 (C p10 (C p10 (C p255 (S p260))))) (by decide +kernel)
  have r13 := row 13 7773 base13 (by decide +kernel) p233 p240 p247 p254 p261
  have p262 : Nat.Prime 233 := by norm_num
  have p263 := L 10009 11 14 (C p10 (C p10 (C p10 (C p17 (C p17 (S p150)))))) (by decide +kernel)
  have p264 := L 1681513 10 21 (C p10 (C p10 (C p10 (C p17 (C p23 (S p263)))))) (by decide +kernel)
  have p265 := L 20178157 2 25 (C p10 (C p10 (C p17 (S p264)))) (by decide +kernel)
  have p266 : Nat.Prime 673 := by norm_num
  have p267 := L 2693 2 12 (C p10 (C p10 (S p266))) (by decide +kernel)
  have p268 := L 861761 3 20 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p0 (S p267)))))))) (by decide +kernel)
  have p269 := L 82729057 5 27 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (S p268))))))) (by decide +kernel)
  have p270 := L 390507342989018725469 3 69 (C p10 (C p10 (C p262 (C p120 (C p265 (S p269)))))) (by decide +kernel)
  have p271 := L 3761 3 12 (C p10 (C p10 (C p10 (C p10 (C p0 (S p38)))))) (by decide +kernel)
  have p272 : Nat.Prime 173 := by norm_num
  have p273 := L 1039 3 11 (C p10 (C p17 (S p272))) (by decide +kernel)
  have p274 := L 864449 3 20 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p42 (S p273)))))))) (by decide +kernel)
  have p275 := L 9613 2 14 (C p10 (C p10 (C p17 (C p17 (C p17 (S p190)))))) (by decide +kernel)
  have p276 := L 178744123 2 28 (C p10 (C p17 (C p17 (C p185 (S p275))))) (by decide +kernel)
  have p277 := L 15014506333 6 34 (C p10 (C p10 (C p17 (C p23 (S p276))))) (by decide +kernel)
  have p278 := L 195260212875175197749 2 68 (C p10 (C p10 (C p271 (C p274 (S p277))))) (by decide +kernel)
  have p279 := L 390520425750350395499 2 69 (C p10 (S p278)) (by decide +kernel)
  have p280 : Nat.Prime 347 := by norm_num
  have p281 : Nat.Prime 547 := by norm_num
  have p282 := L 384049 11 19 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (C p23 (S p11))))))))) (by decide +kernel)
  have p283 := L 4608589 2 23 (C p10 (C p10 (C p17 (S p282)))) (by decide +kernel)
  have p284 := L 18434357 2 25 (C p10 (C p10 (S p283))) (by decide +kernel)
  have p285 := L 147474857 3 28 (C p10 (C p10 (C p10 (S p284)))) (by decide +kernel)
  have p286 := L 666291403927 3 40 (C p10 (C p17 (C p17 (C p120 (S p285))))) (by decide +kernel)
  have p287 := L 252936210175959887 5 58 (C p10 (C p280 (C p281 (S p286)))) (by decide +kernel)
  have p288 := L 390533508511682065529 3 69 (C p10 (C p10 (C p10 (C p165 (S p287))))) (by decide +kernel)
  have p289 : Nat.Prime 557 := by norm_num
  have p290 := L 66841 7 17 (C p10 (C p10 (C p10 (C p17 (C p0 (S p289)))))) (by decide +kernel)
  have p291 : Nat.Prime 461 := by norm_num
  have p292 := L 2767 3 12 (C p10 (C p17 (S p291))) (by decide +kernel)
  have p293 := L 2400542166907 11 42 (C p10 (C p17 (C p17 (C p42 (C p68 (C p241 (C p88 (S p292)))))))) (by decide +kernel)
  have p294 := L 390546591273013735559 47 69 (C p10 (C p109 (C p290 (S p293)))) (by decide +kernel)
  have p295 : Nat.Prime 491 := by norm_num
  have p296 : Nat.Prime 727 := by norm_num
  have p297 := L 34897 5 16 (C p10 (C p10 (C p10 (C p10 (C p17 (S p296)))))) (by decide +kernel)
  have p298 := L 139589 2 18 (C p10 (C p10 (S p297))) (by decide +kernel)
  have p299 : Nat.Prime 191 := by norm_num
  have p300 := L 8597293 5 24 (C p10 (C p10 (C p17 (C p1 (C p1 (C p105 (S p299))))))) (by decide +kernel)
  have p301 := L 362973674753109113 5 59 (C p10 (C p10 (C p10 (C p23 (C p1 (C p295 (C p298 (S p300)))))))) (by decide +kernel)
  have p302 := L 390559674034345405589 2 69 (C p10 (C p10 (C p171 (S p301)))) (by decide +kernel)
  have r14 := row 14 29849 base14 (by decide +kernel) p270 p279 p288 p294 p302
  have p303 := L 3511 7 12 (C p10 (C p17 (C p17 (C p17 (C p0 (S p42)))))) (by decide +kernel)
  have p304 := L 105331 2 17 (C p10 (C p17 (C p0 (S p303)))) (by decide +kernel)
  have p305 := L 3547 2 12 (C p10 (C p17 (C p17 (S p249)))) (by decide +kernel)
  have p306 : Nat.Prime 787 := by norm_num
  have p307 := L 4723 2 13 (C p10 (C p17 (S p306))) (by decide +kernel)
  have p308 := L 1151 17 11 (C p10 (C p0 (C p0 (S p3)))) (by decide +kernel)
  have p309 := L 9209 3 14 (C p10 (C p10 (C p10 (S p308)))) (by decide +kernel)
  have p310 := L 18253 5 15 (C p10 (C p10 (C p17 (C p17 (C p17 (C p42 (S p42))))))) (by decide +kernel)
  have p311 := L 50687207562543067 2 56 (C p10 (C p17 (C p17 (C p305 (C p307 (C p309 (S p310))))))) (by decide +kernel)
  have p312 := L 21355737039080895160709 2 75 (C p10 (C p10 (C p304 (S p311)))) (by decide +kernel)
  have p313 : Nat.Prime 227 := by norm_num
  have p314 := L 7728443 2 23 (C p10 (C p4 (C p313 (S p12)))) (by decide +kernel)
  have p315 := L 7591 6 13 (C p10 (C p17 (C p0 (C p1 (S p3))))) (by decide +kernel)
  have p316 := L 23319553 10 25 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (S p315)))))))))))) (by decide +kernel)
  have p317 := L 7481 6 13 (C p10 (C p10 (C p10 (C p0 (C p1 (S p2)))))) (by decide +kernel)
  have p318 := L 59249521 29 26 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p0 (C p1 (S p317))))))))) (by decide +kernel)
  have p319 := L 21356351928863483652119 53 75 (C p10 (C p314 (C p316 (S p318)))) (by decide +kernel)
  have p320 : Nat.Prime 263 := by norm_num
  have p321 := L 31873 11 15 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (S p241))))))))) (by decide +kernel)
  have p322 : Nat.Prime 103 := by norm_num
  have p323 := L 10006657 5 24 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p1 (C p3 (S p322))))))))))) (by decide +kernel)
  have p324 := L 58937 3 16 (C p10 (C p10 (C p10 (C p92 (S p150))))) (by decide +kernel)
  have p325 := L 5304331 13 23 (C p10 (C p17 (C p17 (C p0 (S p324))))) (by decide +kernel)
  have p326 := L 31825987 5 25 (C p10 (C p17 (S p325))) (by decide +kernel)
  have p327 := L 21356966818646072143529 3 75 (C p10 (C p10 (C p10 (C p320 (C p321 (C p323 (S p326))))))) (by decide +kernel)
  have p328 := L 1237 2 11 (C p10 (C p10 (C p17 (S p322)))) (by decide +kernel)
  have p329 := L 81498509 2 27 (C p10 (C p10 (C p23 (C p42 (C p86 (S p328)))))) (by decide +kernel)
  have p330 := L 2273 3 12 (C p10 (C p10 (C p10 (C p10 (C p10 (S p102)))))) (by decide +kernel)
  have p331 := L 4547 2 13 (C p10 (S p330)) (by decide +kernel)
  have p332 := L 32251 3 15 (C p10 (C p17 (C p0 (C p0 (C p0 (S p74)))))) (by decide +kernel)
  have p333 := L 131030505775441 11 47 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p0 (C p2 (C p58 (C p331 (S p332))))))))))) (by decide +kernel)
  have p334 := L 21357581708428660634939 2 75 (C p10 (C p329 (S p333))) (by decide +kernel)
  have p335 : Nat.Prime 317 := by norm_num
  have p336 := L 445069 10 19 (C p10 (C p10 (C p17 (C p17 (C p17 (C p42 (S p335))))))) (by decide +kernel)
  have p337 : Nat.Prime 829 := by norm_num
  have p338 := L 2591 7 12 (C p10 (C p0 (C p23 (S p149)))) (by decide +kernel)
  have p339 : Nat.Prime 379 := by norm_num
  have p340 := L 8540387 2 24 (C p10 (C p68 (C p339 (S p117)))) (by decide +kernel)
  have p341 := L 11997126624305023 3 54 (C p10 (C p17 (C p41 (C p337 (C p338 (S p340)))))) (by decide +kernel)
  have p342 := L 21358196598211249126349 2 75 (C p10 (C p10 (C p336 (S p341)))) (by decide +kernel)
  have r15 := row 15 34731 base15 (by decide +kernel) p312 p319 p327 p334 p342
  have p343 : Nat.Prime 101 := by norm_num
  have p344 := L 46663 5 16 (C p10 (C p17 (C p23 (C p1 (S p343))))) (by decide +kernel)
  have p345 := L 1091 2 11 (C p10 (C p0 (S p41))) (by decide +kernel)
  have p346 := L 447311 13 19 (C p10 (C p0 (C p48 (S p345)))) (by decide +kernel)
  have p347 := L 32206393 5 25 (C p10 (C p10 (C p10 (C p17 (C p17 (S p346)))))) (by decide +kernel)
  have p348 := L 187129 7 18 (C p10 (C p10 (C p10 (C p17 (C p17 (C p3 (S p230))))))) (by decide +kernel)
  have p349 := L 16220341721 3 34 (C p10 (C p10 (C p10 (C p0 (C p1 (C p249 (S p348))))))) (by decide +kernel)
  have p350 := L 48753381081876306916079 59 76 (C p10 (C p344 (C p347 (S p349)))) (by decide +kernel)
  have p351 := L 912403 2 20 (C p10 (C p17 (C p17 (C p272 (S p231))))) (by decide +kernel)
  have p352 := L 27000793 5 25 (C p10 (C p10 (C p10 (C p17 (C p17 (C p23 (C p42 (C p42 (S p335))))))))) (by decide +kernel)
  have p353 := L 196771 2 18 (C p10 (C p17 (C p0 (C p23 (S p63))))) (by decide +kernel)
  have p354 := L 247537919 13 28 (C p10 (C p2 (C p149 (S p353)))) (by decide +kernel)
  have p355 := L 48785970240353496960809 3 76 (C p10 (C p10 (C p10 (C p351 (C p352 (S p354)))))) (by decide +kernel)
  have p356 : Nat.Prime 421 := by norm_num
  have p357 : Nat.Prime 617 := by norm_num
  have p358 := L 773719 12 20 (C p10 (C p17 (C p1 (C p68 (S p357))))) (by decide +kernel)
  have p359 := L 1201 11 11 (C p10 (C p10 (C p10 (C p10 (C p17 (C p0 (S p0))))))) (by decide +kernel)
  have p360 := L 8301313 5 23 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (S p359)))))))))))) (by decide +kernel)
  have p361 : Nat.Prime 397 := by norm_num
  have p362 := L 11369 3 14 (C p10 (C p10 (C p10 (C p23 (C p23 (S p4)))))) (by decide +kernel)
  have p363 := L 9026987 2 24 (C p10 (C p361 (S p362))) (by decide +kernel)
  have p364 := L 48818559398830687005539 2 76 (C p10 (C p356 (C p358 (C p360 (S p363))))) (by decide +kernel)
  have p365 : Nat.Prime 223 := by norm_num
  have p366 : Nat.Prime 401 := by norm_num
  have p367 := L 1129 11 11 (C p10 (C p10 (C p10 (C p17 (S p38))))) (by decide +kernel)
  have p368 := L 4517 2 13 (C p10 (C p10 (S p367))) (by decide +kernel)
  have p369 : Nat.Prime 541 := by norm_num
  have p370 := L 71413 2 17 (C p10 (C p10 (C p17 (C p1 (S p369))))) (by decide +kernel)
  have p371 := L 634822721329 7 40 (C p10 (C p10 (C p10 (C p10 (C p17 (C p48 (C p368 (S p370)))))))) (by decide +kernel)
  have p372 := L 2539290885317 2 42 (C p10 (C p10 (S p371))) (by decide +kernel)
  have p373 := L 54765861611331700729 29 66 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (C p17 (C p241 (C p366 (S p372)))))))))) (by decide +kernel)
  have p374 := L 48851148557307877050269 2 76 (C p10 (C p10 (C p365 (S p373)))) (by decide +kernel)
  have p375 := L 20681 3 15 (C p10 (C p10 (C p10 (C p0 (C p1 (S p38)))))) (by decide +kernel)
  have p376 := L 87049 19 17 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (C p42 (S p105)))))))) (by decide +kernel)
  have p377 := L 11821 2 14 (C p10 (C p10 (C p17 (C p0 (S p249))))) (by decide +kernel)
  have p378 := L 614693 2 20 (C p10 (C p10 (C p42 (S p377)))) (by decide +kernel)
  have p379 := L 15118989029 10 34 (C p10 (C p10 (C p1 (C p42 (C p74 (S p378)))))) (by decide +kernel)
  have p380 := L 24441868857892533547499 2 75 (C p10 (C p8 (C p375 (C p376 (S p379))))) (by decide +kernel)
  have p381 := L 48883737715785067094999 59 76 (C p10 (S p380)) (by decide +kernel)
  have r16 := row 16 1496 base16 (by decide +kernel) p350 p355 p364 p374 p381
  have p382 := L 38693 2 16 (C p10 (C p10 (C p2 (S p33)))) (by decide +kernel)
  have p383 := L 18185711 13 25 (C p10 (C p0 (C p38 (S p382)))) (by decide +kernel)
  have p384 := L 3643 2 12 (C p10 (C p17 (S p139))) (by decide +kernel)
  have p385 := L 131149 10 18 (C p10 (C p10 (C p17 (C p17 (S p384))))) (by decide +kernel)
  have p386 := L 6819749 2 23 (C p10 (C p10 (C p42 (S p385)))) (by decide +kernel)
  have p387 := L 1718576749 2 31 (C p10 (C p10 (C p17 (C p17 (C p23 (S p386)))))) (by decide +kernel)
  have p388 := L 288220146697378496659 2 68 (C p10 (C p17 (C p4 (C p92 (C p383 (S p387)))))) (by decide +kernel)
  have p389 := L 470375279410121706547489 14 79 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p2 (S p388)))))))) (by decide +kernel)
  have p390 := L 11289006705842920957139737 5 84 (C p10 (C p10 (C p10 (C p17 (S p389))))) (by decide +kernel)
  have p391 := L 45156026823371683828558949 2 86 (C p10 (C p10 (S p390))) (by decide +kernel)
  have p392 : Nat.Prime 809 := by norm_num
  have p393 := L 4423 3 13 (C p10 (C p17 (C p1 (S p127)))) (by decide +kernel)
  have p394 := L 26539 2 15 (C p10 (C p17 (S p393))) (by decide +kernel)
  have p395 := L 29458291 2 25 (C p10 (C p17 (C p0 (C p149 (S p394))))) (by decide +kernel)
  have p396 := L 4583 5 13 (C p10 (C p4 (S p54))) (by decide +kernel)
  have p397 := L 7019 2 13 (C p10 (C p1 (C p1 (S p4)))) (by decide +kernel)
  have p398 := L 122719 3 17 (C p10 (C p17 (C p230 (S p86)))) (by decide +kernel)
  have p399 := L 6890917289 3 33 (C p10 (C p10 (C p10 (C p397 (S p398))))) (by decide +kernel)
  have p400 := L 947432218064611 2 50 (C p10 (C p17 (C p0 (C p396 (S p399))))) (by decide +kernel)
  have p401 := L 45157949583721838041198019 2 86 (C p10 (C p392 (C p395 (S p400)))) (by decide +kernel)
  have p402 := L 6763 2 13 (C p10 (C p17 (C p23 (C p23 (S p3))))) (by decide +kernel)
  have p403 := L 5347 3 13 (C p10 (C p17 (C p17 (C p17 (C p17 (C p17 (S p1))))))) (by decide +kernel)
  have p404 := L 32083 2 15 (C p10 (C p17 (S p403))) (by decide +kernel)
  have p405 := L 388974293 2 29 (C p10 (C p10 (C p23 (C p87 (S p404))))) (by decide +kernel)
  have p406 := L 6229 2 13 (C p10 (C p10 (C p17 (C p17 (S p272))))) (by decide +kernel)
  have p407 := L 186871 3 18 (C p10 (C p17 (C p0 (S p406)))) (by decide +kernel)
  have p408 := L 33263039 17 25 (C p10 (C p190 (S p407))) (by decide +kernel)
  have p409 := L 268233146497 10 38 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p23 (S p408))))))))))) (by decide +kernel)
  have p410 := L 208671597035672003243 2 68 (C p10 (C p405 (S p409))) (by decide +kernel)
  have p411 := L 45159872344071992253837089 3 86 (C p10 (C p10 (C p10 (C p10 (C p10 (C p402 (S p410))))))) (by decide +kernel)
  have p412 := L 599741 11 20 (C p10 (C p10 (C p0 (C p236 (S p299))))) (by decide +kernel)
  have p413 := L 5147 2 13 (C p10 (C p105 (S p241))) (by decide +kernel)
  have p414 := L 92647 3 17 (C p10 (C p17 (C p17 (S p413)))) (by decide +kernel)
  have p415 := L 42617621 2 26 (C p10 (C p10 (C p0 (C p3 (S p414))))) (by decide +kernel)
  have p416 := L 1483 2 11 (C p10 (C p17 (C p42 (S p68)))) (by decide +kernel)
  have p417 := L 3120233 3 22 (C p10 (C p10 (C p10 (C p320 (S p416))))) (by decide +kernel)
  have p418 := L 93606991 3 27 (C p10 (C p17 (C p0 (S p417)))) (by decide +kernel)
  have p419 := L 37651081970735823019 3 66 (C p10 (C p17 (C p1 (C p1 (C p42 (C p415 (S p418))))))) (by decide +kernel)
  have p420 := L 45161795104422146466476159 67 86 (C p10 (C p412 (S p419))) (by decide +kernel)
  have p421 := L 12043 2 14 (C p10 (C p17 (C p17 (C p17 (S p365))))) (by decide +kernel)
  have p422 := L 14081 3 14 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p0 (S p1)))))))))) (by decide +kernel)
  have p423 := L 2112151 3 22 (C p10 (C p17 (C p0 (C p0 (S p422))))) (by decide +kernel)
  have p424 := L 3221 10 12 (C p10 (C p10 (C p0 (C p23 (S p3))))) (by decide +kernel)
  have p425 : Nat.Prime 619 := by norm_num
  have p426 := L 2477 2 12 (C p10 (C p10 (S p425))) (by decide +kernel)
  have p427 := L 4002833 3 22 (C p10 (C p10 (C p10 (C p10 (C p343 (S p426)))))) (by decide +kernel)
  have p428 := L 8005667 2 23 (C p10 (S p427)) (by decide +kernel)
  have p429 := L 443884566148099 2 49 (C p10 (C p17 (C p68 (C p175 (C p424 (S p428)))))) (by decide +kernel)
  have p430 := L 45163717864772300679115229 2 86 (C p10 (C p10 (C p421 (C p423 (S p429))))) (by decide +kernel)
  have r17 := row 17 23485 base17 (by decide +kernel) p391 p401 p411 p420 p430
  have p431 : Nat.Prime 337 := by norm_num
  have p432 := L 1931 2 11 (C p10 (C p0 (S p165))) (by decide +kernel)
  have p433 := L 1220393 3 21 (C p10 (C p10 (C p10 (C p54 (S p432))))) (by decide +kernel)
  have p434 := L 2939 2 12 (C p10 (C p42 (S p230))) (by decide +kernel)
  have p435 := L 3049 11 12 (C p10 (C p10 (C p10 (C p17 (S p11))))) (by decide +kernel)
  have p436 := L 12197 2 14 (C p10 (C p10 (S p435))) (by decide +kernel)
  have p437 := L 358469831 17 29 (C p10 (C p0 (C p434 (S p436)))) (by decide +kernel)
  have p438 := L 5996954938906478426374595099 2 93 (C p10 (C p127 (C p431 (C p425 (C p62 (C p180 (C p433 (S p437)))))))) (by decide +kernel)
  have p439 : Nat.Prime 457 := by norm_num
  have p440 := L 30773 3 15 (C p10 (C p10 (C p23 (C p23 (S p236))))) (by decide +kernel)
  have p441 := L 12323 2 14 (C p10 (C p28 (S p343))) (by decide +kernel)
  have p442 := L 1429469 2 21 (C p10 (C p10 (C p4 (S p441)))) (by decide +kernel)
  have p443 : Nat.Prime 311 := by norm_num
  have p444 := L 25554871 3 25 (C p10 (C p17 (C p17 (C p0 (C p1 (C p241 (S p443))))))) (by decide +kernel)
  have p445 := L 77686807841 3 37 (C p10 (C p10 (C p10 (C p10 (C p10 (C p0 (C p68 (S p444)))))))) (by decide +kernel)
  have p446 := L 3331526505529992871 34 62 (C p10 (C p17 (C p0 (C p442 (S p445))))) (by decide +kernel)
  have p447 := L 5997072227287837833345578369 3 93 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p439 (C p440 (S p446)))))))))) (by decide +kernel)
  have p448 := L 2297 5 12 (C p10 (C p10 (C p10 (C p23 (S p48))))) (by decide +kernel)
  have p449 := L 22091 2 15 (C p10 (C p0 (C p38 (S p38)))) (by decide +kernel)
  have p450 := L 265093 2 19 (C p10 (C p10 (C p17 (S p449)))) (by decide +kernel)
  have p451 := L 11133907 2 24 (C p10 (C p17 (C p23 (S p450)))) (by decide +kernel)
  have p452 := L 1621 2 11 (C p10 (C p10 (C p17 (C p17 (C p17 (C p17 (S p0))))))) (by decide +kernel)
  have p453 := L 1997 2 11 (C p10 (C p10 (S p96))) (by decide +kernel)
  have p454 : Nat.Prime 509 := by norm_num
  have p455 := L 1734673 7 21 (C p10 (C p10 (C p10 (C p10 (C p17 (C p102 (S p454))))))) (by decide +kernel)
  have p456 := L 33692244907207 5 45 (C p10 (C p17 (C p452 (C p453 (S p455))))) (by decide +kernel)
  have p457 := L 117249012277080361 7 57 (C p10 (C p10 (C p10 (C p17 (C p0 (C p4 (S p456))))))) (by decide +kernel)
  have p458 := L 5997189515669197240316561639 83 93 (C p10 (C p448 (C p451 (S p457)))) (by decide +kernel)
  have p459 := L 1499 2 11 (C p10 (C p23 (S p47))) (by decide +kernel)
  have p460 := L 1697 3 11 (C p10 (C p10 (C p10 (C p10 (C p10 (S p92)))))) (by decide +kernel)
  have p461 := L 186671 7 18 (C p10 (C p0 (C p1 (S p460)))) (by decide +kernel)
  have p462 := L 373343 5 19 (C p10 (S p461)) (by decide +kernel)
  have p463 := L 9419 2 14 (C p10 (C p2 (S p172))) (by decide +kernel)
  have p464 := L 18839 7 15 (C p10 (S p463)) (by decide +kernel)
  have p465 := L 1973 2 11 (C p10 (C p10 (C p2 (S p4)))) (by decide +kernel)
  have p466 := L 2683 2 12 (C p10 (C p17 (C p17 (S p191)))) (by decide +kernel)
  have p467 := L 2805586271 11 32 (C p10 (C p0 (C p92 (C p465 (S p466))))) (by decide +kernel)
  have p468 := L 5611172543 5 33 (C p10 (S p467)) (by decide +kernel)
  have p469 := L 11222345087 5 34 (C p10 (S p468)) (by decide +kernel)
  have p470 := L 7611039327383749 2 53 (C p10 (C p10 (C p17 (C p17 (C p464 (S p469)))))) (by decide +kernel)
  have p471 := L 125027243246550964127909 2 77 (C p10 (C p10 (C p1 (C p462 (S p470))))) (by decide +kernel)
  have p472 := L 1000217945972407713023273 3 80 (C p10 (C p10 (C p10 (S p471)))) (by decide +kernel)
  have p473 := L 5997306804050556647287544909 2 93 (C p10 (C p10 (C p459 (S p472)))) (by decide +kernel)
  have p474 := L 1721 3 11 (C p10 (C p10 (C p10 (C p0 (S p74))))) (by decide +kernel)
  have p475 := L 2969 3 12 (C p10 (C p10 (C p10 (C p23 (S p92))))) (by decide +kernel)
  have p476 := L 5792318713 5 33 (C p10 (C p10 (C p10 (C p17 (C p17 (C p3 (C p4 (C p322 (S p219))))))))) (by decide +kernel)
  have p477 := L 92677099409 3 37 (C p10 (C p10 (C p10 (C p10 (S p476))))) (by decide +kernel)
  have p478 := L 4402532930325137 3 52 (C p10 (C p10 (C p10 (C p10 (C p475 (S p477)))))) (by decide +kernel)
  have p479 := L 136381665115612093987 2 67 (C p10 (C p17 (C p17 (C p474 (S p478))))) (by decide +kernel)
  have p480 := L 16093036483642227090467 2 74 (C p10 (C p37 (S p479))) (by decide +kernel)
  have p481 := L 579349313411120175256813 5 79 (C p10 (C p10 (C p17 (C p17 (S p480))))) (by decide +kernel)
  have p482 := L 2998712046215958027129264089 3 92 (C p10 (C p10 (C p10 (C p91 (S p481))))) (by decide +kernel)
  have p483 := L 5997424092431916054258528179 2 93 (C p10 (S p482)) (by decide +kernel)
  have r18 := row 18 51130 base18 (by decide +kernel) p438 p447 p458 p473 p483
  have p484 := L 3539 2 12 (C p10 (C p4 (S p28))) (by decide +kernel)
  have p485 : Nat.Prime 487 := by norm_num
  have p486 := L 879523 2 20 (C p10 (C p17 (C p23 (C p74 (S p485))))) (by decide +kernel)
  have p487 := L 3125173 5 22 (C p10 (C p10 (C p17 (C p105 (C p105 (S p81)))))) (by decide +kernel)
  have p488 := L 12500693 2 24 (C p10 (C p10 (S p487))) (by decide +kernel)
  have p489 := L 3893659631544288559198411 3 82 (C p10 (C p17 (C p17 (C p17 (C p17 (C p0 (C p1 (C p1 (C p234 (C p484 (C p486 (S p488)))))))))))) (by decide +kernel)
  have p490 := L 138762241948975355672712971219 2 97 (C p10 (C p322 (C p272 (S p489)))) (by decide +kernel)
  have p491 := L 6211703 5 23 (C p10 (C p23 (C p3 (C p343 (S p299))))) (by decide +kernel)
  have p492 := L 12423407 5 24 (C p10 (S p491)) (by decide +kernel)
  have p493 := L 99387257 3 27 (C p10 (C p10 (C p10 (S p492)))) (by decide +kernel)
  have p494 := L 1823 5 11 (C p10 (S p250)) (by decide +kernel)
  have p495 := L 4519 3 13 (C p10 (C p17 (C p17 (S p120)))) (by decide +kernel)
  have p496 := L 1733 2 11 (C p10 (C p10 (S p87))) (by decide +kernel)
  have p497 := L 51991 7 16 (C p10 (C p17 (C p0 (S p496)))) (by decide +kernel)
  have p498 := L 2122349 2 22 (C p10 (C p10 (C p2 (C p3 (C p3 (S p37)))))) (by decide +kernel)
  have p499 := L 3636084548087446733 2 62 (C p10 (C p10 (C p494 (C p495 (C p497 (S p498)))))) (by decide +kernel)
  have p500 := L 34692525067631608984942212577 5 95 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p493 (S p499)))))))) (by decide +kernel)
  have p501 := L 138770100270526435939768850309 2 97 (C p10 (C p10 (S p500))) (by decide +kernel)
  have p502 : Nat.Prime 137 := by norm_num
  have p503 := L 166590481 11 28 (C p10 (C p10 (C p10 (C p10 (C p17 (C p0 (C p23 (C p2 (C p68 (S p29)))))))))) (by decide +kernel)
  have p504 := L 19141 2 15 (C p10 (C p10 (C p17 (C p0 (C p1 (S p4)))))) (by decide +kernel)
  have p505 : Nat.Prime 709 := by norm_num
  have p506 := L 1381 2 11 (C p10 (C p10 (C p17 (C p0 (S p3))))) (by decide +kernel)
  have p507 := L 2083 2 12 (C p10 (C p17 (S p280))) (by decide +kernel)
  have p508 := L 2406640334261 2 42 (C p10 (C p10 (C p0 (C p37 (C p505 (C p506 (S p507))))))) (by decide +kernel)
  have p509 := L 3040323174113926867 2 62 (C p10 (C p17 (C p1 (C p504 (S p508))))) (by decide +kernel)
  have p510 := L 138777958592077516206824729399 71 97 (C p10 (C p502 (C p503 (S p509)))) (by decide +kernel)
  have p511 := L 1471 6 11 (C p10 (C p17 (C p0 (C p23 (S p23))))) (by decide +kernel)
  have p512 := L 23537 3 15 (C p10 (C p10 (C p10 (C p10 (S p511))))) (by decide +kernel)
  have p513 := L 65179 2 16 (C p10 (C p17 (C p17 (C p17 (C p2 (S p102)))))) (by decide +kernel)
  have p514 : Nat.Prime 563 := by norm_num
  have p515 := L 1426643 2 21 (C p10 (C p23 (C p86 (S p514)))) (by decide +kernel)
  have p516 := L 1210592450405715241 11 61 (C p10 (C p10 (C p10 (C p17 (C p0 (C p3 (C p92 (C p190 (C p513 (S p515)))))))))) (by decide +kernel)
  have p517 := L 153524133754013934152522797 2 87 (C p10 (C p10 (C p17 (C p8 (C p512 (S p516)))))) (by decide +kernel)
  have p518 := L 138785816913628596473880608489 3 97 (C p10 (C p10 (C p10 (C p230 (S p517))))) (by decide +kernel)
  have p519 := L 1511 11 11 (C p10 (C p0 (S p175))) (by decide +kernel)
  have p520 := L 1277 2 11 (C p10 (C p10 (C p1 (S p4)))) (by decide +kernel)
  have p521 := L 86837 2 17 (C p10 (C p10 (C p2 (S p520)))) (by decide +kernel)
  have p522 := L 9700387597 5 34 (C p10 (C p10 (C p17 (C p17 (C p4 (C p47 (S p521))))))) (by decide +kernel)
  have p523 : Nat.Prime 823 := by norm_num
  have p524 := L 9739309 2 24 (C p10 (C p10 (C p17 (C p124 (S p116))))) (by decide +kernel)
  have p525 := L 32061805229 2 35 (C p10 (C p10 (C p523 (S p524)))) (by decide +kernel)
  have p526 := L 236849275145357810138116873 13 88 (C p10 (C p10 (C p10 (C p17 (C p17 (C p23 (C p519 (C p522 (S p525))))))))) (by decide +kernel)
  have p527 := L 138793675235179676740936487579 2 97 (C p10 (C p231 (S p526))) (by decide +kernel)
  have r19 := row 19 17658 base19 (by decide +kernel) p490 p501 p510 p518 p527
  have p528 := L 154067 2 18 (C p10 (C p1 (C p38 (S p191)))) (by decide +kernel)
  have p529 := L 2003 5 11 (C p10 (C p23 (C p1 (S p42)))) (by decide +kernel)
  have p530 := L 15439 3 14 (C p10 (C p17 (C p105 (S p241)))) (by decide +kernel)
  have p531 := L 78671462449 7 37 (C p10 (C p10 (C p10 (C p10 (C p17 (C p92 (C p529 (S p530)))))))) (by decide +kernel)
  have p532 : Nat.Prime 281 := by norm_num
  have p533 := L 810967 5 20 (C p10 (C p17 (C p42 (C p149 (S p532))))) (by decide +kernel)
  have p534 := L 1036469349823 6 40 (C p10 (C p17 (C p231 (C p296 (S p533))))) (by decide +kernel)
  have p535 := L 895509518247073 5 50 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (S p534))))))))) (by decide +kernel)
  have p536 := L 21708361818569603173320197994119 73 105 (C p10 (C p528 (C p531 (S p535)))) (by decide +kernel)
  have p537 := L 551861 2 20 (C p10 (C p10 (C p0 (C p48 (S p266))))) (by decide +kernel)
  have p538 := L 1103723 2 21 (C p10 (S p537)) (by decide +kernel)
  have p539 := L 6622339 2 23 (C p10 (C p17 (S p538))) (by decide +kernel)
  have p540 := L 64516843 12 26 (C p10 (C p17 (C p17 (C p42 (C p231 (S p227)))))) (by decide +kernel)
  have p541 := L 228713 6 18 (C p10 (C p10 (C p10 (C p1 (C p3 (S p230)))))) (by decide +kernel)
  have p542 := L 178561 7 18 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p17 (C p0 (S p105))))))))))) (by decide +kernel)
  have p543 := L 192845881 11 28 (C p10 (C p10 (C p10 (C p17 (C p17 (C p17 (C p0 (S p542)))))))) (by decide +kernel)
  have p544 := L 529276319773837 2 49 (C p10 (C p10 (C p17 (C p541 (S p543))))) (by decide +kernel)
  have p545 := L 5427229939849932468070291352377 5 103 (C p10 (C p10 (C p10 (C p17 (C p539 (C p540 (S p544))))))) (by decide +kernel)
  have p546 := L 21708919759399729872281165409509 2 105 (C p10 (C p10 (S p545))) (by decide +kernel)
  have p547 := L 19919 7 15 (C p10 (C p3 (S p87))) (by decide +kernel)
  have p548 := L 39839 7 16 (C p10 (S p547)) (by decide +kernel)
  have p549 := L 2699 2 12 (C p10 (C p68 (S p102))) (by decide +kernel)
  have p550 := L 5399 7 13 (C p10 (S p549)) (by decide +kernel)
  have p551 := L 10799 19 14 (C p10 (S p550)) (by decide +kernel)
  have p552 := L 863921 3 20 (C p10 (C p10 (C p10 (C p10 (C p0 (S p551)))))) (by decide +kernel)
  have p553 := L 1131736511 11 31 (C p10 (C p0 (C p164 (S p552)))) (by decide +kernel)
  have p554 := L 16896086562426048919 3 64 (C p10 (C p17 (C p17 (C p41 (C p299 (C p548 (S p553))))))) (by decide +kernel)
  have p555 := L 6811555921122687065401337 5 83 (C p10 (C p10 (C p10 (C p23 (C p3 (C p124 (S p554))))))) (by decide +kernel)
  have p556 := L 21709477700229856571242132824899 2 105 (C p10 (C p289 (C p43 (S p555)))) (by decide +kernel)
  have p557 : Nat.Prime 907 := by norm_num
  have p558 := L 4243 2 13 (C p10 (C p17 (C p23 (S p343)))) (by decide +kernel)
  have p559 := L 178207 3 18 (C p10 (C p17 (C p23 (S p558)))) (by decide +kernel)
  have p560 := L 11071 3 14 (C p10 (C p17 (C p17 (C p17 (C p0 (S p48)))))) (by decide +kernel)
  have p561 := L 6777577633 5 33 (C p10 (C p10 (C p10 (C p10 (C p10 (C p17 (C p23 (C p250 (S p560))))))))) (by decide +kernel)
  have p562 : Nat.Prime 859 := by norm_num
  have p563 := L 6781 2 13 (C p10 (C p10 (C p17 (C p0 (S p230))))) (by decide +kernel)
  have p564 := L 203431 7 18 (C p10 (C p17 (C p0 (S p563)))) (by decide +kernel)
  have p565 := L 619304179577 3 40 (C p10 (C p10 (C p10 (C p211 (C p562 (S p564)))))) (by decide +kernel)
  have p566 := L 21710035641059983270203100240289 3 105 (C p10 (C p10 (C p10 (C p10 (C p10 (C p557 (C p559 (C p561 (S p565))))))))) (by decide +kernel)
  have p567 : Nat.Prime 971 := by norm_num
  have p568 := L 947268761 3 30 (C p10 (C p10 (C p10 (C p0 (C p4 (C p4 (C p4 (S p567)))))))) (by decide +kernel)
  have p569 := L 869592722599 3 40 (C p10 (C p17 (C p17 (C p17 (C p2 (S p568)))))) (by decide +kernel)
  have p570 := L 20870225342377 10 45 (C p10 (C p10 (C p10 (C p17 (S p569))))) (by decide +kernel)
  have p571 := L 125221352054263 21 47 (C p10 (C p17 (S p570))) (by decide +kernel)
  have p572 := L 1279 3 11 (C p10 (C p17 (C p17 (S p102)))) (by decide +kernel)
  have p573 := L 57126577 5 26 (C p10 (C p10 (C p10 (C p10 (C p17 (C p42 (C p241 (S p151)))))))) (by decide +kernel)
  have p574 := L 342759463 3 29 (C p10 (C p17 (S p573))) (by decide +kernel)
  have p575 := L 11653821743 5 34 (C p10 (C p2 (S p574))) (by decide +kernel)
  have p576 := L 86688864262071353 3 57 (C p10 (C p10 (C p10 (C p296 (C p572 (S p575)))))) (by decide +kernel)
  have p577 := L 21710593581890109969164067655679 73 105 (C p10 (C p571 (S p576))) (by decide +kernel)
  have r20 := row 20 38908 base20 (by decide +kernel) p536 p546 p556 p566 p577
  intro n hn hu
  interval_cases n
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
private theorem block29 : ∀ n : ℕ, 21 ≤ n → n ≤ 29 →
    ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ))) := by
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 653 := by norm_num
  have p2 := L 1307 2 11 (C p0 (S p1)) (by decide +kernel)
  have p3 : Nat.Prime 31 := by norm_num
  have p4 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 199 := by norm_num
  have p6 := L 3583 3 12 (C p0 (C p4 (C p4 (S p5)))) (by decide +kernel)
  have p7 := L 1777169 3 21 (C p0 (C p0 (C p0 (C p0 (C p3 (S p6)))))) (by decide +kernel)
  have p8 : Nat.Prime 5 := by norm_num
  have p9 : Nat.Prime 11 := by norm_num
  have p10 : Nat.Prime 13 := by norm_num
  have p11 := L 4057 5 12 (C p0 (C p0 (C p0 (C p4 (C p10 (S p10)))))) (by decide +kernel)
  have p12 : Nat.Prime 7 := by norm_num
  have p13 : Nat.Prime 751 := by norm_num
  have p14 : Nat.Prime 859 := by norm_num
  have p15 := L 45157631 14 26 (C p0 (C p8 (C p12 (C p13 (S p14))))) (by decide +kernel)
  have p16 : Nat.Prime 17 := by norm_num
  have p17 : Nat.Prime 503 := by norm_num
  have p18 := L 7043 2 13 (C p0 (C p12 (S p17))) (by decide +kernel)
  have p19 := L 46695091 2 26 (C p0 (C p4 (C p8 (C p10 (C p16 (S p18)))))) (by decide +kernel)
  have p20 := L 42346018528230685935151 6 76 (C p0 (C p4 (C p4 (C p8 (C p8 (C p9 (C p11 (C p15 (S p19))))))))) (by decide +kernel)
  have p21 := L 1573754128674383044155857317557329 3 111 (C p0 (C p0 (C p0 (C p0 (C p2 (C p7 (S p20))))))) (by decide +kernel)
  have p22 : Nat.Prime 181 := by norm_num
  have p23 := L 13033 5 14 (C p0 (C p0 (C p0 (C p4 (C p4 (S p22)))))) (by decide +kernel)
  have p24 : Nat.Prime 29 := by norm_num
  have p25 := L 22621 2 15 (C p0 (C p0 (C p4 (C p8 (C p10 (S p24)))))) (by decide +kernel)
  have p26 := L 15233 3 14 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (S p16))))))))) (by decide +kernel)
  have p27 := L 30467 2 15 (C p0 (S p26)) (by decide +kernel)
  have p28 : Nat.Prime 23 := by norm_num
  have p29 : Nat.Prime 883 := by norm_num
  have p30 := L 3533 2 12 (C p0 (C p0 (S p29))) (by decide +kernel)
  have p31 := L 19014607 5 25 (C p0 (C p4 (C p4 (C p10 (C p28 (S p30)))))) (by decide +kernel)
  have p32 := L 76058429 2 27 (C p0 (C p0 (S p31))) (by decide +kernel)
  have p33 : Nat.Prime 463 := by norm_num
  have p34 := L 46301 2 16 (C p0 (C p0 (C p8 (C p8 (S p33))))) (by decide +kernel)
  have p35 := L 250395809 3 28 (C p0 (C p0 (C p0 (C p0 (C p0 (C p10 (C p10 (S p34)))))))) (by decide +kernel)
  have p36 := L 500791619 2 29 (C p0 (S p35)) (by decide +kernel)
  have p37 := L 1151820723701 2 41 (C p0 (C p0 (C p8 (C p8 (C p28 (S p36)))))) (by decide +kernel)
  have p38 := L 1573794858354982293180007938880799 101 111 (C p0 (C p23 (C p25 (C p27 (C p32 (S p37)))))) (by decide +kernel)
  have p39 : Nat.Prime 19 := by norm_num
  have p40 := L 1103 5 11 (C p0 (C p39 (S p24))) (by decide +kernel)
  have p41 : Nat.Prime 397 := by norm_num
  have p42 := L 2383 5 12 (C p0 (C p4 (S p41))) (by decide +kernel)
  have p43 := L 486133 2 19 (C p0 (C p0 (C p4 (C p16 (S p42))))) (by decide +kernel)
  have p44 := L 1667 2 11 (C p0 (C p12 (C p12 (S p16)))) (by decide +kernel)
  have p45 : Nat.Prime 563 := by norm_num
  have p46 := L 28151 7 15 (C p0 (C p8 (C p8 (S p45)))) (by decide +kernel)
  have p47 : Nat.Prime 43 := by norm_num
  have p48 : Nat.Prime 761 := by norm_num
  have p49 := L 1523 2 11 (C p0 (S p48)) (by decide +kernel)
  have p50 := L 21323 5 15 (C p0 (C p12 (S p49))) (by decide +kernel)
  have p51 : Nat.Prime 311 := by norm_num
  have p52 := L 158611 2 18 (C p0 (C p4 (C p8 (C p16 (S p51))))) (by decide +kernel)
  have p53 := L 66616621 2 26 (C p0 (C p0 (C p4 (C p8 (C p12 (S p52)))))) (by decide +kernel)
  have p54 := L 488640376096553 3 49 (C p0 (C p0 (C p0 (C p47 (C p50 (S p53)))))) (by decide +kernel)
  have p55 := L 733784873095443323504033 3 80 (C p0 (C p0 (C p0 (C p0 (C p0 (C p44 (C p46 (S p54)))))))) (by decide +kernel)
  have p56 := L 1573835588035581542204158560204269 2 111 (C p0 (C p0 (C p40 (C p43 (S p55))))) (by decide +kernel)
  have p57 : Nat.Prime 491 := by norm_num
  have p58 := L 1621 2 11 (C p0 (C p0 (C p4 (C p4 (C p4 (C p4 (S p8))))))) (by decide +kernel)
  have p59 := L 1151 17 11 (C p0 (C p8 (C p8 (S p28)))) (by decide +kernel)
  have p60 := L 9209 3 14 (C p0 (C p0 (C p0 (S p59)))) (by decide +kernel)
  have p61 := L 73673 3 17 (C p0 (C p0 (C p0 (S p60)))) (by decide +kernel)
  have p62 := L 48624181 14 26 (C p0 (C p0 (C p4 (C p8 (C p9 (S p61)))))) (by decide +kernel)
  have p63 : Nat.Prime 41 := by norm_num
  have p64 := L 20747 5 15 (C p0 (C p9 (C p28 (S p63)))) (by decide +kernel)
  have p65 := L 6639041 6 23 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p8 (S p64)))))))) (by decide +kernel)
  have p66 := L 79668493 5 27 (C p0 (C p0 (C p4 (S p65)))) (by decide +kernel)
  have p67 := L 478010959 3 29 (C p0 (C p4 (S p66))) (by decide +kernel)
  have p68 : Nat.Prime 61 := by norm_num
  have p69 : Nat.Prime 71 := by norm_num
  have p70 := L 8663 5 14 (C p0 (C p68 (S p69))) (by decide +kernel)
  have p71 := L 571759 3 20 (C p0 (C p4 (C p9 (S p70)))) (by decide +kernel)
  have p72 := L 42538869601 11 36 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p8 (C p8 (C p3 (S p71)))))))))) (by decide +kernel)
  have p73 := L 1573876317716180791228309181527739 2 111 (C p0 (C p57 (C p58 (C p62 (C p67 (S p72)))))) (by decide +kernel)
  have p74 : Nat.Prime 937 := by norm_num
  have p75 := L 8513 5 14 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (S p39)))))))) (by decide +kernel)
  have p76 : Nat.Prime 887 := by norm_num
  have p77 := L 60317 2 16 (C p0 (C p0 (C p16 (S p76)))) (by decide +kernel)
  have p78 := L 844439 7 20 (C p0 (C p12 (S p77))) (by decide +kernel)
  have p79 : Nat.Prime 163 := by norm_num
  have p80 := L 40151791 6 26 (C p0 (C p4 (C p4 (C p8 (C p12 (C p16 (C p28 (S p79)))))))) (by decide +kernel)
  have p81 : Nat.Prime 53 := by norm_num
  have p82 := L 1697 3 11 (C p0 (C p0 (C p0 (C p0 (C p0 (S p81)))))) (by decide +kernel)
  have p83 := L 178609 11 18 (C p0 (C p0 (C p0 (C p0 (C p4 (C p68 (S p68))))))) (by decide +kernel)
  have p84 := L 1818596839 6 31 (C p0 (C p4 (C p82 (S p83)))) (by decide +kernel)
  have p85 := L 196739630924597505031557475356401 3 108 (C p0 (C p0 (C p0 (C p0 (C p8 (C p8 (C p74 (C p75 (C p78 (C p80 (S p84))))))))))) (by decide +kernel)
  have p86 := L 1573917047396780040252459802851209 3 111 (C p0 (C p0 (C p0 (S p85)))) (by decide +kernel)
  have r21 := row 21 38639 base21 (by decide +kernel) p21 p38 p56 p73 p86
  have p87 : Nat.Prime 97 := by norm_num
  have p88 : Nat.Prime 149 := by norm_num
  have p89 : Nat.Prime 743 := by norm_num
  have p90 := L 837609163 3 30 (C p0 (C p4 (C p10 (C p87 (C p88 (S p89)))))) (by decide +kernel)
  have p91 : Nat.Prime 229 := by norm_num
  have p92 : Nat.Prime 83 := by norm_num
  have p93 : Nat.Prime 509 := by norm_num
  have p94 := L 1019 2 10 (C p0 (S p93)) (by decide +kernel)
  have p95 := L 207877 6 18 (C p0 (C p0 (C p4 (C p16 (S p94))))) (by decide +kernel)
  have p96 := L 1247263 3 21 (C p0 (C p4 (S p95))) (by decide +kernel)
  have p97 := L 207045659 2 28 (C p0 (C p92 (S p96))) (by decide +kernel)
  have p98 := L 9938191633 5 34 (C p0 (C p0 (C p0 (C p0 (C p4 (S p97)))))) (by decide +kernel)
  have p99 : Nat.Prime 59 := by norm_num
  have p100 := L 1889 3 11 (C p0 (C p0 (C p0 (C p0 (C p0 (S p99)))))) (by decide +kernel)
  have p101 : Nat.Prime 137 := by norm_num
  have p102 := L 33703 5 16 (C p0 (C p4 (C p63 (S p101)))) (by decide +kernel)
  have p103 := L 337031 7 19 (C p0 (C p8 (S p102))) (by decide +kernel)
  have p104 := L 37073411 2 26 (C p0 (C p8 (C p9 (S p103)))) (by decide +kernel)
  have p105 := L 1680760161097 5 41 (C p0 (C p0 (C p0 (C p4 (C p100 (S p104)))))) (by decide +kernel)
  have p106 := L 130055137214751397385908187 2 87 (C p0 (C p16 (C p91 (C p98 (S p105))))) (by decide +kernel)
  have p107 := L 871482997010384553739927556063339849 3 120 (C p0 (C p0 (C p0 (C p90 (S p106))))) (by decide +kernel)
  have p108 := L 4201 11 13 (C p0 (C p0 (C p0 (C p4 (C p8 (C p8 (S p12))))))) (by decide +kernel)
  have p109 := L 1567 3 11 (C p0 (C p4 (C p4 (C p4 (S p24))))) (by decide +kernel)
  have p110 := L 6269 2 13 (C p0 (C p0 (S p109))) (by decide +kernel)
  have p111 := L 12539 2 14 (C p0 (S p110)) (by decide +kernel)
  have p112 := L 11731 3 14 (C p0 (C p4 (C p8 (C p16 (S p28))))) (by decide +kernel)
  have p113 := L 1181 7 11 (C p0 (C p0 (C p8 (S p99)))) (by decide +kernel)
  have p114 := L 44879 7 16 (C p0 (C p39 (S p113))) (by decide +kernel)
  have p115 := L 1052951099 2 30 (C p0 (C p112 (S p114))) (by decide +kernel)
  have p116 := L 2040619229863 3 41 (C p0 (C p4 (C p16 (C p39 (S p115))))) (by decide +kernel)
  have p117 : Nat.Prime 37 := by norm_num
  have p118 := L 18461 2 15 (C p0 (C p0 (C p8 (C p10 (S p69))))) (by decide +kernel)
  have p119 := L 923051 2 20 (C p0 (C p8 (C p8 (S p118)))) (by decide +kernel)
  have p120 := L 7650246689 3 33 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (C p117 (S p119)))))))) (by decide +kernel)
  have p121 := L 1989064139141 2 41 (C p0 (C p0 (C p8 (C p10 (S p120))))) (by decide +kernel)
  have p122 := L 3978128278283 2 42 (C p0 (S p121)) (by decide +kernel)
  have p123 := L 871486214655151894412835455147893979 2 120 (C p0 (C p94 (C p108 (C p111 (C p116 (S p122)))))) (by decide +kernel)
  have p124 : Nat.Prime 443 := by norm_num
  have p125 := L 10457 3 14 (C p0 (C p0 (C p0 (S p2)))) (by decide +kernel)
  have p126 := L 1789 6 11 (C p0 (C p0 (C p4 (S p88)))) (by decide +kernel)
  have p127 : Nat.Prime 269 := by norm_num
  have p128 := L 16141 6 14 (C p0 (C p0 (C p4 (C p8 (S p127))))) (by decide +kernel)
  have p129 := L 47741 3 16 (C p0 (C p0 (C p8 (C p12 (C p9 (S p3)))))) (by decide +kernel)
  have p130 := L 95483 2 17 (C p0 (S p129)) (by decide +kernel)
  have p131 := L 4013 2 12 (C p0 (C p0 (C p16 (S p99)))) (by decide +kernel)
  have p132 : Nat.Prime 557 := by norm_num
  have p133 := L 1721 3 11 (C p0 (C p0 (C p0 (C p8 (S p47))))) (by decide +kernel)
  have p134 := L 9585971 2 24 (C p0 (C p8 (C p132 (S p133)))) (by decide +kernel)
  have p135 := L 4770094201253 3 43 (C p0 (C p0 (C p3 (C p131 (S p134))))) (by decide +kernel)
  have p136 := L 47031767432613924847005578377 5 96 (C p0 (C p0 (C p0 (C p4 (C p88 (C p126 (C p128 (C p130 (S p135))))))))) (by decide +kernel)
  have p137 := L 871489432299919235085743354232448109 2 120 (C p0 (C p0 (C p124 (C p125 (S p136))))) (by decide +kernel)
  have p138 : Nat.Prime 73 := by norm_num
  have p139 := L 629850313 5 30 (C p0 (C p0 (C p0 (C p4 (C p4 (C p12 (C p12 (C p10 (C p3 (S p124)))))))))) (by decide +kernel)
  have p140 := L 183916291397 2 38 (C p0 (C p0 (C p138 (S p139)))) (by decide +kernel)
  have p141 := L 3797 2 12 (C p0 (C p0 (C p10 (S p138)))) (by decide +kernel)
  have p142 := L 1093537 10 21 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (S p141)))))))) (by decide +kernel)
  have p143 : Nat.Prime 431 := by norm_num
  have p144 := L 43963 12 16 (C p0 (C p4 (C p16 (S p143)))) (by decide +kernel)
  have p145 : Nat.Prime 47 := by norm_num
  have p146 := L 1223 5 11 (C p0 (C p10 (S p145))) (by decide +kernel)
  have p147 := L 259277 2 18 (C p0 (C p0 (C p81 (S p146)))) (by decide +kernel)
  have p148 := L 2074217 3 21 (C p0 (C p0 (C p0 (S p147)))) (by decide +kernel)
  have p149 := L 3282796870957 2 42 (C p0 (C p0 (C p4 (C p4 (C p144 (S p148)))))) (by decide +kernel)
  have p150 := L 2089298427971660257039 3 71 (C p0 (C p4 (C p87 (C p142 (S p149))))) (by decide +kernel)
  have p151 := L 2369264417319862731482227 3 81 (C p0 (C p4 (C p4 (C p4 (C p4 (C p12 (S p150))))))) (by decide +kernel)
  have p152 := L 871492649944686575758651253317002239 89 120 (C p0 (C p140 (S p151))) (by decide +kernel)
  have p153 := L 2103301 2 22 (C p0 (C p0 (C p4 (C p4 (C p4 (C p8 (C p8 (C p39 (S p63))))))))) (by decide +kernel)
  have p154 := L 21391 6 15 (C p0 (C p4 (C p8 (C p28 (S p3))))) (by decide +kernel)
  have p155 := L 128347 3 17 (C p0 (C p4 (S p154))) (by decide +kernel)
  have p156 := L 612985273 5 30 (C p0 (C p0 (C p0 (C p4 (C p5 (S p155)))))) (by decide +kernel)
  have p157 := L 5131673 5 23 (C p0 (C p0 (C p0 (C p12 (C p12 (C p10 (C p39 (S p81)))))))) (by decide +kernel)
  have p158 : Nat.Prime 947 := by norm_num
  have p159 := L 41669 2 16 (C p0 (C p0 (C p9 (S p158)))) (by decide +kernel)
  have p160 := L 83339 2 17 (C p0 (S p159)) (by decide +kernel)
  have p161 := L 35002381 13 26 (C p0 (C p0 (C p4 (C p8 (C p12 (S p160)))))) (by decide +kernel)
  have p162 := L 560038097 3 30 (C p0 (C p0 (C p0 (C p0 (S p161))))) (by decide +kernel)
  have p163 := L 42246806005790330701 2 66 (C p0 (C p0 (C p4 (C p8 (C p8 (C p12 (C p12 (C p157 (S p162))))))))) (by decide +kernel)
  have p164 := L 871495867589453916431559152401556369 3 120 (C p0 (C p0 (C p0 (C p0 (C p153 (C p156 (S p163))))))) (by decide +kernel)
  have r22 := row 22 270845 base22 (by decide +kernel) p107 p123 p137 p152 p164
  have p165 : Nat.Prime 197 := by norm_num
  have p166 : Nat.Prime 211 := by norm_num
  have p167 := L 4049 3 12 (C p0 (C p0 (C p0 (C p0 (C p9 (S p28)))))) (by decide +kernel)
  have p168 : Nat.Prime 337 := by norm_num
  have p169 := L 5393 3 13 (C p0 (C p0 (C p0 (C p0 (S p168))))) (by decide +kernel)
  have p170 := L 1261963 5 21 (C p0 (C p4 (C p4 (C p10 (S p169))))) (by decide +kernel)
  have p171 : Nat.Prime 439 := by norm_num
  have p172 : Nat.Prime 131 := by norm_num
  have p173 := L 1049 3 11 (C p0 (C p0 (C p0 (S p172)))) (by decide +kernel)
  have p174 := L 2441 6 12 (C p0 (C p0 (C p0 (C p8 (S p68))))) (by decide +kernel)
  have p175 : Nat.Prime 641 := by norm_num
  have p176 := L 3847 5 12 (C p0 (C p4 (S p175))) (by decide +kernel)
  have p177 := L 669379 2 20 (C p0 (C p4 (C p24 (S p176)))) (by decide +kernel)
  have p178 := L 132537043 2 27 (C p0 (C p4 (C p4 (C p9 (S p177))))) (by decide +kernel)
  have p179 := L 1357502180556749 2 51 (C p0 (C p0 (C p173 (C p174 (S p178))))) (by decide +kernel)
  have p180 := L 283186371457476323659091 2 78 (C p0 (C p8 (C p39 (C p63 (C p68 (C p171 (S p179))))))) (by decide +kernel)
  have p181 := L 120294403930951900277816437672528385279 97 127 (C p0 (C p165 (C p166 (C p167 (C p170 (S p180)))))) (by decide +kernel)
  have p182 : Nat.Prime 709 := by norm_num
  have p183 := L 7090001 3 23 (C p0 (C p0 (C p0 (C p0 (C p8 (C p8 (C p8 (C p8 (S p182))))))))) (by decide +kernel)
  have p184 := L 212700031 3 28 (C p0 (C p4 (C p8 (S p183)))) (by decide +kernel)
  have p185 : Nat.Prime 547 := by norm_num
  have p186 := L 2659 2 12 (C p0 (C p4 (S p124))) (by decide +kernel)
  have p187 := L 5701 2 13 (C p0 (C p0 (C p4 (C p8 (C p8 (S p39)))))) (by decide +kernel)
  have p188 := L 12747437 2 24 (C p0 (C p0 (C p10 (C p47 (S p187))))) (by decide +kernel)
  have p189 : Nat.Prime 127 := by norm_num
  have p190 : Nat.Prime 173 := by norm_num
  have p191 := L 43943 5 16 (C p0 (C p189 (S p190))) (by decide +kernel)
  have p192 := L 30847987 5 25 (C p0 (C p4 (C p4 (C p4 (C p10 (S p191)))))) (by decide +kernel)
  have p193 := L 1480703377 5 31 (C p0 (C p0 (C p0 (C p0 (C p4 (S p192)))))) (by decide +kernel)
  have p194 := L 141390048734251935244978635307 5 97 (C p0 (C p4 (C p4 (C p9 (C p39 (C p117 (C p117 (C p185 (C p186 (C p188 (S p193))))))))))) (by decide +kernel)
  have p195 := L 120294670995467589553667793296546378069 2 127 (C p0 (C p0 (C p184 (S p194)))) (by decide +kernel)
  have p196 := L 1901 2 11 (C p0 (C p0 (C p8 (C p8 (S p39))))) (by decide +kernel)
  have p197 := L 3803 2 12 (C p0 (S p196)) (by decide +kernel)
  have p198 : Nat.Prime 307 := by norm_num
  have p199 := L 1229 2 11 (C p0 (C p0 (S p198))) (by decide +kernel)
  have p200 := L 22123 2 15 (C p0 (C p4 (C p4 (S p199)))) (by decide +kernel)
  have p201 := L 3672419 2 22 (C p0 (C p92 (S p200))) (by decide +kernel)
  have p202 := L 7344839 13 23 (C p0 (S p201)) (by decide +kernel)
  have p203 : Nat.Prime 103 := by norm_num
  have p204 : Nat.Prime 109 := by norm_num
  have p205 := L 44909 2 16 (C p0 (C p0 (C p203 (S p204)))) (by decide +kernel)
  have p206 := L 27753763 2 25 (C p0 (C p4 (C p203 (S p205)))) (by decide +kernel)
  have p207 : Nat.Prime 193 := by norm_num
  have p208 := L 3389 3 12 (C p0 (C p0 (C p12 (C p9 (S p9))))) (by decide +kernel)
  have p209 : Nat.Prime 107 := by norm_num
  have p210 := L 5351 11 13 (C p0 (C p8 (C p8 (S p209)))) (by decide +kernel)
  have p211 := L 6907 2 13 (C p0 (C p4 (S p59))) (by decide +kernel)
  have p212 := L 501021043493 2 39 (C p0 (C p0 (C p208 (C p210 (S p211))))) (by decide +kernel)
  have p213 := L 4061276578554259 3 52 (C p0 (C p4 (C p12 (C p207 (S p212))))) (by decide +kernel)
  have p214 := L 48735318942651109 2 56 (C p0 (C p0 (C p4 (S p213)))) (by decide +kernel)
  have p215 := L 194941275770604437 2 58 (C p0 (C p0 (S p214))) (by decide +kernel)
  have p216 := L 10820707933309995822492863 5 84 (C p0 (C p206 (S p215))) (by decide +kernel)
  have p217 := L 120294938059983278829519148920564370859 2 127 (C p0 (C p5 (C p197 (C p202 (S p216))))) (by decide +kernel)
  have p218 := L 188719 6 18 (C p0 (C p4 (C p69 (S p124)))) (by decide +kernel)
  have p219 : Nat.Prime 601 := by norm_num
  have p220 := L 2111 7 12 (C p0 (C p8 (S p166))) (by decide +kernel)
  have p221 := L 326542147 3 29 (C p0 (C p4 (C p12 (C p24 (C p189 (S p220)))))) (by decide +kernel)
  have p222 : Nat.Prime 139 := by norm_num
  have p223 := L 6673 5 13 (C p0 (C p0 (C p0 (C p0 (C p4 (S p222)))))) (by decide +kernel)
  have p224 := L 146807 5 18 (C p0 (C p9 (S p223))) (by decide +kernel)
  have p225 := L 12331789 10 24 (C p0 (C p0 (C p4 (C p12 (S p224))))) (by decide +kernel)
  have p226 := L 42457 11 16 (C p0 (C p0 (C p0 (C p4 (C p24 (S p68)))))) (by decide +kernel)
  have p227 := L 19530221 2 25 (C p0 (C p0 (C p8 (C p28 (S p226))))) (by decide +kernel)
  have p228 := L 634379314880801947 2 60 (C p0 (C p4 (C p171 (C p225 (S p227))))) (by decide +kernel)
  have p229 := L 1244981016796332362299512856091 2 100 (C p0 (C p8 (C p219 (C p221 (S p228))))) (by decide +kernel)
  have p230 := L 120295205124498968105370504544582363649 3 127 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p218 (S p229))))))))))) (by decide +kernel)
  have p231 : Nat.Prime 239 := by norm_num
  have p232 := L 13463 5 14 (C p0 (C p81 (S p189))) (by decide +kernel)
  have p233 := L 26927 5 15 (C p0 (S p232)) (by decide +kernel)
  have p234 : Nat.Prime 89 := by norm_num
  have p235 := L 614101 2 20 (C p0 (C p0 (C p4 (C p8 (C p8 (C p28 (S p234))))))) (by decide +kernel)
  have p236 := L 3359 11 12 (C p0 (C p28 (S p138))) (by decide +kernel)
  have p237 : Nat.Prime 593 := by norm_num
  have p238 := L 122180589743 5 37 (C p0 (C p28 (C p28 (C p88 (C p237 (S p2)))))) (by decide +kernel)
  have p239 := L 219156056905557559 3 58 (C p0 (C p4 (C p234 (C p236 (S p238))))) (by decide +kernel)
  have p240 := L 3944809024300036063 3 62 (C p0 (C p4 (C p4 (S p239)))) (by decide +kernel)
  have p241 := L 4662764266722642626467 2 72 (C p0 (C p4 (C p165 (S p240)))) (by decide +kernel)
  have p242 := L 447625369605373692140833 5 79 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (S p241))))))) (by decide +kernel)
  have p243 := L 9346164361401006050390841328523 2 103 (C p0 (C p16 (C p235 (S p242)))) (by decide +kernel)
  have p244 := L 120295472189014657381221860168600356439 89 127 (C p0 (C p231 (C p233 (S p243)))) (by decide +kernel)
  have r23 := row 23 450432 base23 (by decide +kernel) p181 p195 p217 p230 p244
  have p245 : Nat.Prime 101 := by norm_num
  have p246 := L 1231 3 11 (C p0 (C p4 (C p8 (S p63)))) (by decide +kernel)
  have p247 : Nat.Prime 433 := by norm_num
  have p248 := L 911899 2 20 (C p0 (C p4 (C p4 (C p4 (C p4 (C p10 (S p247))))))) (by decide +kernel)
  have p249 := L 13621947263 5 34 (C p0 (C p12 (C p9 (C p87 (S p248))))) (by decide +kernel)
  have p250 : Nat.Prime 383 := by norm_num
  have p251 := L 1931 2 11 (C p0 (C p8 (S p207))) (by decide +kernel)
  have p252 := L 11587 2 14 (C p0 (C p4 (S p251))) (by decide +kernel)
  have p253 := L 4449409 11 23 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (S p252))))))))) (by decide +kernel)
  have p254 := L 106785817 5 27 (C p0 (C p0 (C p0 (C p4 (S p253))))) (by decide +kernel)
  have p255 := L 50796518145463 3 46 (C p0 (C p4 (C p4 (C p4 (C p28 (C p250 (S p254))))))) (by decide +kernel)
  have p256 := L 14054671376324787908863631663441 3 104 (C p0 (C p0 (C p0 (C p0 (C p8 (C p12 (C p39 (C p28 (C p92 (C p249 (S p255))))))))))) (by decide +kernel)
  have p257 := L 678003362593256835732806585078745792749 2 129 (C p0 (C p0 (C p87 (C p245 (C p246 (S p256)))))) (by decide +kernel)
  have p258 := L 1356006725186513671465613170157491585499 2 130 (C p0 (S p257)) (by decide +kernel)
  have p259 : Nat.Prime 809 := by norm_num
  have p260 := L 883429 2 20 (C p0 (C p0 (C p4 (C p12 (C p10 (S p259)))))) (by decide +kernel)
  have p261 := L 49787 2 16 (C p0 (C p9 (C p3 (S p138)))) (by decide +kernel)
  have p262 := L 4003 2 12 (C p0 (C p4 (C p28 (S p24)))) (by decide +kernel)
  have p263 := L 336253 2 19 (C p0 (C p0 (C p4 (C p12 (S p262))))) (by decide +kernel)
  have p264 := L 1345013 2 21 (C p0 (C p0 (S p263))) (by decide +kernel)
  have p265 := L 31321 7 15 (C p0 (C p0 (C p0 (C p4 (C p4 (C p4 (C p8 (S p24)))))))) (by decide +kernel)
  have p266 := L 313211 2 19 (C p0 (C p8 (S p265))) (by decide +kernel)
  have p267 := L 43505007901 7 36 (C p0 (C p0 (C p4 (C p8 (C p8 (C p33 (S p266))))))) (by decide +kernel)
  have p268 := L 117029602383895427 2 57 (C p0 (C p264 (S p267))) (by decide +kernel)
  have p269 := L 55888294590804119577878009 3 86 (C p0 (C p0 (C p0 (C p9 (C p204 (C p261 (S p268))))))) (by decide +kernel)
  have p270 := L 23983790964108498267411413026243 2 105 (C p0 (C p4 (C p4 (C p4 (C p4 (C p4 (C p29 (S p269)))))))) (by decide +kernel)
  have p271 := L 1356030493928410017016383820695092943809 3 130 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p260 (S p270)))))))) (by decide +kernel)
  have p272 : Nat.Prime 929 := by norm_num
  have p273 : Nat.Prime 941 := by norm_num
  have p274 : Nat.Prime 739 := by norm_num
  have p275 := L 19545073 5 25 (C p0 (C p0 (C p0 (C p0 (C p4 (C p39 (C p24 (S p274)))))))) (by decide +kernel)
  have p276 : Nat.Prime 757 := by norm_num
  have p277 : Nat.Prime 233 := by norm_num
  have p278 := L 143063 5 18 (C p0 (C p277 (S p198))) (by decide +kernel)
  have p279 := L 11519 7 14 (C p0 (C p10 (S p124))) (by decide +kernel)
  have p280 := L 2695447 3 22 (C p0 (C p4 (C p4 (C p10 (S p279))))) (by decide +kernel)
  have p281 := L 2789 2 12 (C p0 (C p0 (C p16 (S p63)))) (by decide +kernel)
  have p282 := L 3577394521 11 32 (C p0 (C p0 (C p0 (C p4 (C p4 (C p8 (C p12 (C p93 (S p281))))))))) (by decide +kernel)
  have p283 := L 39682994635545882062488847 5 86 (C p0 (C p39 (C p276 (C p278 (C p280 (S p282)))))) (by decide +kernel)
  have p284 := L 1356054262670306362567154471232694302119 97 130 (C p0 (C p272 (C p273 (C p275 (S p283))))) (by decide +kernel)
  have p285 := L 23857 5 15 (C p0 (C p0 (C p0 (C p0 (C p4 (C p12 (S p69))))))) (by decide +kernel)
  have p286 : Nat.Prime 367 := by norm_num
  have p287 := L 2203 5 12 (C p0 (C p4 (S p286))) (by decide +kernel)
  have p288 := L 26437 5 15 (C p0 (C p0 (C p4 (S p287)))) (by decide +kernel)
  have p289 : Nat.Prime 79 := by norm_num
  have p290 := L 4583 5 13 (C p0 (C p24 (S p289))) (by decide +kernel)
  have p291 := L 714949 2 20 (C p0 (C p0 (C p4 (C p10 (S p290))))) (by decide +kernel)
  have p292 := L 2729 3 12 (C p0 (C p0 (C p0 (C p9 (S p3))))) (by decide +kernel)
  have p293 := L 54581 10 16 (C p0 (C p0 (C p8 (S p292)))) (by decide +kernel)
  have p294 := L 3929833 5 22 (C p0 (C p0 (C p0 (C p4 (C p4 (S p293)))))) (by decide +kernel)
  have p295 := L 2689 19 12 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (S p12))))))))) (by decide +kernel)
  have p296 : Nat.Prime 719 := by norm_num
  have p297 : Nat.Prime 167 := by norm_num
  have p298 := L 3054097 5 22 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (C p189 (S p297)))))))) (by decide +kernel)
  have p299 := L 439179148601 3 39 (C p0 (C p0 (C p0 (C p8 (C p8 (C p296 (S p298))))))) (by decide +kernel)
  have p300 := L 191314342355270419 2 58 (C p0 (C p4 (C p4 (C p4 (C p4 (C p295 (S p299))))))) (by decide +kernel)
  have p301 := L 1356078031412202708117925121770295660429 2 130 (C p0 (C p0 (C p285 (C p288 (C p291 (C p294 (S p300))))))) (by decide +kernel)
  have p302 := L 10513 7 14 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (S p138))))))) (by decide +kernel)
  have p303 := L 63079 3 16 (C p0 (C p4 (S p302))) (by decide +kernel)
  have p304 := L 1451 2 11 (C p0 (C p8 (C p8 (S p24)))) (by decide +kernel)
  have p305 := L 133493 3 18 (C p0 (C p0 (C p28 (S p304)))) (by decide +kernel)
  have p306 := L 4877 2 13 (C p0 (C p0 (C p28 (S p81)))) (by decide +kernel)
  have p307 := L 1150973 2 21 (C p0 (C p0 (C p99 (S p306)))) (by decide +kernel)
  have p308 := L 27623353 5 25 (C p0 (C p0 (C p0 (C p4 (S p307))))) (by decide +kernel)
  have p309 : Nat.Prime 67 := by norm_num
  have p310 := L 5743 10 13 (C p0 (C p4 (C p4 (C p9 (S p24))))) (by decide +kernel)
  have p311 := L 430954721 3 29 (C p0 (C p0 (C p0 (C p0 (C p0 (C p8 (C p12 (C p309 (S p310))))))))) (by decide +kernel)
  have p312 := L 92342689429319108325384577 5 87 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p39 (C p145 (C p25 (C p308 (S p311))))))))))))) (by decide +kernel)
  have p313 := L 678050900077049526834347886153948509369 3 129 (C p0 (C p0 (C p0 (C p204 (C p303 (C p305 (S p312))))))) (by decide +kernel)
  have p314 := L 1356101800154099053668695772307897018739 2 130 (C p0 (S p313)) (by decide +kernel)
  have r24 := row 24 57050 base24 (by decide +kernel) p258 p271 p284 p301 p314
  have p315 : Nat.Prime 151 := by norm_num
  have p316 := L 1511 11 11 (C p0 (C p8 (S p315))) (by decide +kernel)
  have p317 : Nat.Prime 877 := by norm_num
  have p318 := L 115320239 11 27 (C p0 (C p9 (C p47 (C p222 (S p317))))) (by decide +kernel)
  have p319 : Nat.Prime 677 := by norm_num
  have p320 := L 3100661 2 22 (C p0 (C p0 (C p8 (C p91 (S p319))))) (by decide +kernel)
  have p321 := L 6201323 2 23 (C p0 (S p320)) (by decide +kernel)
  have p322 := L 52723648147 2 36 (C p0 (C p4 (C p10 (C p204 (S p321))))) (by decide +kernel)
  have p323 : Nat.Prime 251 := by norm_num
  have p324 := L 1163 5 11 (C p0 (C p12 (S p92))) (by decide +kernel)
  have p325 := L 2170159 6 22 (C p0 (C p4 (C p51 (S p324)))) (by decide +kernel)
  have p326 := L 16799008279 3 34 (C p0 (C p4 (C p10 (C p234 (C p204 (C p88 (S p88))))))) (by decide +kernel)
  have p327 := L 18301172541888673223 5 64 (C p0 (C p323 (C p325 (S p326)))) (by decide +kernel)
  have p328 := L 336267087541453862250239948188336622809499 2 138 (C p0 (C p316 (C p318 (C p322 (S p327))))) (by decide +kernel)
  have p329 : Nat.Prime 569 := by norm_num
  have p330 := L 1291 2 11 (C p0 (C p4 (C p8 (S p47)))) (by decide +kernel)
  have p331 := L 6217 5 13 (C p0 (C p0 (C p0 (C p4 (C p12 (S p117)))))) (by decide +kernel)
  have p332 := L 62171 2 16 (C p0 (C p8 (S p331))) (by decide +kernel)
  have p333 := L 160525523 2 28 (C p0 (C p330 (S p332))) (by decide +kernel)
  have p334 := L 3653560903481 3 42 (C p0 (C p0 (C p0 (C p8 (C p329 (S p333)))))) (by decide +kernel)
  have p335 : Nat.Prime 223 := by norm_num
  have p336 : Nat.Prime 673 := by norm_num
  have p337 := L 115757 2 17 (C p0 (C p0 (C p47 (S p336)))) (by decide +kernel)
  have p338 := L 3009683 2 22 (C p0 (C p10 (S p337))) (by decide +kernel)
  have p339 := L 6019367 5 23 (C p0 (S p338)) (by decide +kernel)
  have p340 := L 6744527 5 23 (C p0 (C p99 (C p68 (S p74)))) (by decide +kernel)
  have p341 := L 851010732578921459 2 60 (C p0 (C p145 (C p335 (C p339 (S p340))))) (by decide +kernel)
  have p342 := L 5254209267334653246385385957663811790087 5 132 (C p0 (C p4 (C p9 (C p9 (C p168 (C p211 (C p334 (S p341)))))))) (by decide +kernel)
  have p343 := L 336269393109417807768664701290483954565569 3 138 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p342))))))) (by decide +kernel)
  have p344 := L 6719 11 13 (C p0 (S p236)) (by decide +kernel)
  have p345 := L 289064819 2 29 (C p0 (C p12 (C p12 (C p171 (S p344))))) (by decide +kernel)
  have p346 : Nat.Prime 263 := by norm_num
  have p347 := L 264053 2 19 (C p0 (C p0 (C p323 (S p346)))) (by decide +kernel)
  have p348 := L 528107 2 20 (C p0 (S p347)) (by decide +kernel)
  have p349 := L 39079919 7 26 (C p0 (C p117 (S p348))) (by decide +kernel)
  have p350 := L 39236238677 2 36 (C p0 (C p0 (C p323 (S p349)))) (by decide +kernel)
  have p351 : Nat.Prime 571 := by norm_num
  have p352 := L 3217 5 12 (C p0 (C p0 (C p0 (C p0 (C p4 (S p309)))))) (by decide +kernel)
  have p353 := L 51473 3 16 (C p0 (C p0 (C p0 (C p0 (S p352))))) (by decide +kernel)
  have p354 := L 58782167 5 26 (C p0 (C p351 (S p353))) (by decide +kernel)
  have p355 := L 18913 7 15 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (S p165))))))) (by decide +kernel)
  have p356 := L 1487 5 11 (C p0 (S p89)) (by decide +kernel)
  have p357 := L 238113311 7 28 (C p0 (C p8 (C p309 (C p231 (S p356))))) (by decide +kernel)
  have p358 := L 9006874101887 5 44 (C p0 (C p355 (S p357))) (by decide +kernel)
  have p359 := L 14824420172942706175613 2 74 (C p0 (C p0 (C p12 (C p354 (S p358))))) (by decide +kernel)
  have p360 := L 336271698677381753287089454392631286321639 103 138 (C p0 (C p345 (C p350 (S p359)))) (by decide +kernel)
  have p361 : Nat.Prime 487 := by norm_num
  have p362 := L 175891 3 18 (C p0 (C p4 (C p8 (C p9 (C p10 (S p63)))))) (by decide +kernel)
  have p363 := L 10553461 10 24 (C p0 (C p0 (C p4 (C p8 (S p362))))) (by decide +kernel)
  have p364 := L 1471 6 11 (C p0 (C p4 (C p8 (C p12 (S p12))))) (by decide +kernel)
  have p365 := L 1153 5 11 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (S p4))))))))) (by decide +kernel)
  have p366 := L 2311 3 12 (C p0 (C p4 (C p8 (C p12 (S p9))))) (by decide +kernel)
  have p367 := L 27733 2 15 (C p0 (C p0 (C p4 (S p366)))) (by decide +kernel)
  have p368 := L 43167801151 6 36 (C p0 (C p4 (C p4 (C p4 (C p8 (C p8 (C p365 (S p367)))))))) (by decide +kernel)
  have p369 := L 1015997367889937 3 50 (C p0 (C p0 (C p0 (C p0 (C p364 (S p368)))))) (by decide +kernel)
  have p370 : Nat.Prime 293 := by norm_num
  have p371 := L 23473 5 15 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (S p79))))))) (by decide +kernel)
  have p372 := L 13755179 2 24 (C p0 (C p370 (S p371))) (by decide +kernel)
  have p373 := L 38707073707 5 36 (C p0 (C p4 (C p12 (C p309 (S p372))))) (by decide +kernel)
  have p374 := L 16099665409394753 3 54 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p309 (C p87 (S p373))))))))) (by decide +kernel)
  have p375 := L 336274004245345698805514207494778618077709 2 138 (C p0 (C p0 (C p361 (C p363 (C p369 (S p374)))))) (by decide +kernel)
  have p376 : Nat.Prime 227 := by norm_num
  have p377 := L 1979 2 11 (C p0 (C p28 (S p47))) (by decide +kernel)
  have p378 := L 3257 3 12 (C p0 (C p0 (C p0 (C p9 (S p117))))) (by decide +kernel)
  have p379 := L 169725618197 2 38 (C p0 (C p0 (C p24 (C p376 (C p377 (S p378)))))) (by decide +kernel)
  have p380 := L 34274051887465787 2 55 (C p0 (C p9 (C p309 (C p101 (S p379))))) (by decide +kernel)
  have p381 := L 1233865867948768333 2 61 (C p0 (C p0 (C p4 (C p4 (S p380))))) (by decide +kernel)
  have p382 := L 67091113 5 26 (C p0 (C p0 (C p0 (C p4 (C p4 (C p4 (C p9 (C p9 (C p16 (S p315)))))))))) (by decide +kernel)
  have p383 := L 5381 3 13 (C p0 (C p0 (C p8 (S p127)))) (by decide +kernel)
  have p384 := L 3390031 3 22 (C p0 (C p4 (C p4 (C p8 (C p12 (S p383)))))) (by decide +kernel)
  have p385 := L 34212192853 5 35 (C p0 (C p0 (C p4 (C p24 (C p24 (S p384)))))) (by decide +kernel)
  have p386 := L 752869583710520247593 3 70 (C p0 (C p0 (C p0 (C p63 (C p382 (S p385)))))) (by decide +kernel)
  have p387 := L 336276309813309644323938960596925949833779 2 138 (C p0 (C p22 (C p381 (S p386)))) (by decide +kernel)
  have r25 := row 25 145850 base25 (by decide +kernel) p328 p343 p360 p375 p387
  have p388 : Nat.Prime 157 := by norm_num
  have p389 := L 8389 6 14 (C p0 (C p0 (C p4 (C p4 (S p277))))) (by decide +kernel)
  have p390 := L 234893 2 18 (C p0 (C p0 (C p12 (S p389)))) (by decide +kernel)
  have p391 := L 469787 2 19 (C p0 (S p390)) (by decide +kernel)
  have p392 := L 1693 2 11 (C p0 (C p0 (C p4 (C p4 (S p145))))) (by decide +kernel)
  have p393 := L 86227877 3 27 (C p0 (C p0 (C p12 (C p16 (C p209 (S p392)))))) (by decide +kernel)
  have p394 := L 1439 7 11 (C p0 (S p296)) (by decide +kernel)
  have p395 := L 167077 5 18 (C p0 (C p0 (C p4 (C p4 (C p4 (C p12 (C p10 (S p16)))))))) (by decide +kernel)
  have p396 := L 480847607 5 29 (C p0 (C p394 (S p395))) (by decide +kernel)
  have p397 := L 2267 2 12 (C p0 (C p9 (S p203))) (by decide +kernel)
  have p398 := L 45341 2 16 (C p0 (C p0 (C p8 (S p397)))) (by decide +kernel)
  have p399 := L 6359 13 13 (C p0 (C p9 (C p16 (S p16)))) (by decide +kernel)
  have p400 := L 67073 3 17 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p172)))))))))) (by decide +kernel)
  have p401 := L 6950506699 10 33 (C p0 (C p4 (C p4 (C p4 (C p39 (C p245 (S p400))))))) (by decide +kernel)
  have p402 := L 88396544197883 2 47 (C p0 (C p399 (S p401))) (by decide +kernel)
  have p403 := L 24047926262857278619 2 65 (C p0 (C p4 (C p398 (S p402)))) (by decide +kernel)
  have p404 := L 147083320924486405060028792967868626750630239 107 147 (C p0 (C p388 (C p391 (C p393 (C p396 (S p403)))))) (by decide +kernel)
  have p405 := L 800801921 3 30 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p8 (C p3 (C p22 (S p335))))))))))) (by decide +kernel)
  have p406 := L 13577 3 14 (C p0 (C p0 (C p0 (S p82)))) (by decide +kernel)
  have p407 := L 357281 6 19 (C p0 (C p0 (C p0 (C p0 (C p0 (C p8 (C p12 (C p9 (S p24))))))))) (by decide +kernel)
  have p408 := L 55240957512157 5 46 (C p0 (C p0 (C p4 (C p10 (C p138 (C p406 (S p407))))))) (by decide +kernel)
  have p409 : Nat.Prime 353 := by norm_num
  have p410 := L 14827 2 14 (C p0 (C p4 (C p12 (S p409)))) (by decide +kernel)
  have p411 := L 1173199 3 21 (C p0 (C p4 (C p10 (C p10 (C p10 (S p234)))))) (by decide +kernel)
  have p412 := L 48497 3 16 (C p0 (C p0 (C p0 (C p0 (C p12 (S p247)))))) (by decide +kernel)
  have p413 := L 678959 13 20 (C p0 (C p12 (S p412))) (by decide +kernel)
  have p414 := L 12221263 3 24 (C p0 (C p4 (C p4 (S p413)))) (by decide +kernel)
  have p415 := L 831223512119139193091 6 70 (C p0 (C p8 (C p16 (C p28 (C p410 (C p411 (S p414))))))) (by decide +kernel)
  have p416 := L 147083553786850763557389693031185507257993309 2 147 (C p0 (C p0 (C p405 (C p408 (S p415))))) (by decide +kernel)
  have p417 : Nat.Prime 613 := by norm_num
  have p418 := L 6131 2 13 (C p0 (C p8 (S p417))) (by decide +kernel)
  have p419 := L 12263 5 14 (C p0 (S p418)) (by decide +kernel)
  have p420 := L 24527 5 15 (C p0 (S p419)) (by decide +kernel)
  have p421 := L 27126863 7 25 (C p0 (C p12 (C p289 (S p420)))) (by decide +kernel)
  have p422 := L 2707 2 12 (C p0 (C p4 (C p9 (S p63)))) (by decide +kernel)
  have p423 := L 502635761 3 29 (C p0 (C p0 (C p0 (C p0 (C p8 (C p9 (C p166 (S p422)))))))) (by decide +kernel)
  have p424 := L 6967 5 13 (C p0 (C p4 (C p4 (C p4 (C p4 (S p47)))))) (by decide +kernel)
  have p425 := L 6121 7 13 (C p0 (C p0 (C p0 (C p4 (C p4 (C p8 (S p16))))))) (by decide +kernel)
  have p426 := L 538649 6 20 (C p0 (C p0 (C p0 (C p9 (S p425))))) (by decide +kernel)
  have p427 := L 53589521085241 13 46 (C p0 (C p0 (C p0 (C p4 (C p8 (C p12 (C p16 (C p424 (S p426))))))))) (by decide +kernel)
  have p428 := L 18169 11 15 (C p0 (C p0 (C p0 (C p4 (S p276))))) (by decide +kernel)
  have p429 := L 1669 2 11 (C p0 (C p0 (C p4 (S p222)))) (by decide +kernel)
  have p430 := L 14059657 7 24 (C p0 (C p0 (C p0 (C p4 (C p4 (C p4 (C p4 (C p10 (S p429))))))))) (by decide +kernel)
  have p431 := L 100647263765003 2 47 (C p0 (C p165 (C p428 (S p430)))) (by decide +kernel)
  have p432 := L 147083786649215122054750593094502387765356379 2 147 (C p0 (C p421 (C p423 (C p427 (S p431))))) (by decide +kernel)
  have p433 := L 5039 11 13 (C p0 (C p9 (S p91))) (by decide +kernel)
  have p434 := L 10079 11 14 (C p0 (S p433)) (by decide +kernel)
  have p435 : Nat.Prime 283 := by norm_num
  have p436 : Nat.Prime 281 := by norm_num
  have p437 := L 360271 3 19 (C p0 (C p4 (C p4 (C p8 (S p262))))) (by decide +kernel)
  have p438 := L 15131383 6 24 (C p0 (C p4 (C p12 (S p437)))) (by decide +kernel)
  have p439 := L 1403133145591 7 41 (C p0 (C p4 (C p8 (C p9 (C p436 (S p438)))))) (by decide +kernel)
  have p440 := L 9625381128102612721 11 64 (C p0 (C p0 (C p0 (C p0 (C p4 (C p8 (C p245 (C p435 (S p439))))))))) (by decide +kernel)
  have p441 : Nat.Prime 389 := by norm_num
  have p442 := L 23039 7 15 (C p0 (S p279)) (by decide +kernel)
  have p443 := L 5822166844099 7 43 (C p0 (C p4 (C p4 (C p9 (C p16 (C p207 (C p441 (S p442)))))))) (by decide +kernel)
  have p444 := L 104799003193783 3 47 (C p0 (C p4 (C p4 (S p443)))) (by decide +kernel)
  have p445 := L 173547149288904649 13 58 (C p0 (C p0 (C p0 (C p4 (C p4 (C p28 (S p444))))))) (by decide +kernel)
  have p446 := L 189513487023483876709 2 68 (C p0 (C p0 (C p4 (C p12 (C p10 (S p445)))))) (by decide +kernel)
  have p447 := L 147084019511579480552111493157819268272719449 3 147 (C p0 (C p0 (C p0 (C p434 (C p440 (S p446)))))) (by decide +kernel)
  have p448 := L 233365753 10 28 (C p0 (C p0 (C p0 (C p4 (C p4 (C p4 (C p39 (C p245 (S p45))))))))) (by decide +kernel)
  have p449 : Nat.Prime 257 := by norm_num
  have p450 := L 1566673 5 21 (C p0 (C p0 (C p0 (C p0 (C p4 (C p189 (S p449))))))) (by decide +kernel)
  have p451 := L 18800077 2 25 (C p0 (C p0 (C p4 (S p450)))) (by decide +kernel)
  have p452 := L 2467510106251 15 42 (C p0 (C p4 (C p8 (C p8 (C p8 (C p8 (C p8 (C p12 (S p451))))))))) (by decide +kernel)
  have p453 := L 3003391 3 22 (C p0 (C p4 (C p4 (C p8 (C p10 (C p16 (S p315))))))) (by decide +kernel)
  have p454 := L 27431 17 15 (C p0 (C p8 (C p10 (S p166)))) (by decide +kernel)
  have p455 := L 3557 2 12 (C p0 (C p0 (C p12 (S p189)))) (by decide +kernel)
  have p456 := L 1301863 5 21 (C p0 (C p4 (C p68 (S p455)))) (by decide +kernel)
  have p457 := L 41853765432917 2 46 (C p0 (C p0 (C p370 (C p454 (S p456))))) (by decide +kernel)
  have p458 := L 127714473976011365891753 3 77 (C p0 (C p0 (C p0 (C p189 (C p453 (S p457)))))) (by decide +kernel)
  have p459 := L 147084252373943839049472393221136148780082519 107 147 (C p0 (C p448 (C p452 (S p458)))) (by decide +kernel)
  have r26 := row 26 631632 base26 (by decide +kernel) p404 p416 p432 p447 p459
  have p460 := L 4993 5 13 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (S p10))))))))) (by decide +kernel)
  have p461 := L 345475657 10 29 (C p0 (C p0 (C p0 (C p4 (C p4 (C p3 (C p3 (S p460)))))))) (by decide +kernel)
  have p462 := L 5527610513 3 33 (C p0 (C p0 (C p0 (C p0 (S p461))))) (by decide +kernel)
  have p463 := L 1249 7 11 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (S p10))))))) (by decide +kernel)
  have p464 := L 2531 2 12 (C p0 (C p8 (C p9 (S p28)))) (by decide +kernel)
  have p465 := L 135937 5 18 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (S p99))))))))))) (by decide +kernel)
  have p466 := L 717475487 7 30 (C p0 (C p12 (C p10 (C p24 (S p465))))) (by decide +kernel)
  have p467 := L 10895582745583 3 44 (C p0 (C p4 (C p464 (S p466)))) (by decide +kernel)
  have p468 : Nat.Prime 691 := by norm_num
  have p469 := L 36541 10 16 (C p0 (C p0 (C p4 (C p4 (C p8 (C p12 (S p24))))))) (by decide +kernel)
  have p470 := L 1461641 7 21 (C p0 (C p0 (C p0 (C p8 (S p469))))) (by decide +kernel)
  have p471 := L 33416036543 5 35 (C p0 (C p12 (C p28 (C p69 (S p470))))) (by decide +kernel)
  have p472 := L 1431609837575207 5 51 (C p0 (C p3 (C p468 (S p471)))) (by decide +kernel)
  have p473 := L 65343235350434808128651138888568427 2 116 (C p0 (C p4 (C p10 (C p47 (C p463 (C p467 (S p472))))))) (by decide +kernel)
  have p474 := L 261372941401739232514604555554273709 2 118 (C p0 (C p0 (S p473))) (by decide +kernel)
  have p475 := L 5779071274823946952529118269277983583791610869 2 153 (C p0 (C p0 (C p462 (S p474)))) (by decide +kernel)
  have p476 : Nat.Prime 863 := by norm_num
  have p477 := L 5179 2 13 (C p0 (C p4 (S p476))) (by decide +kernel)
  have p478 := L 20717 2 15 (C p0 (C p0 (S p477))) (by decide +kernel)
  have p479 : Nat.Prime 659 := by norm_num
  have p480 := L 1319 13 11 (C p0 (S p479)) (by decide +kernel)
  have p481 := L 5669 3 13 (C p0 (C p0 (C p10 (S p204)))) (by decide +kernel)
  have p482 := L 1039 3 11 (C p0 (C p4 (S p190))) (by decide +kernel)
  have p483 := L 1831 3 11 (C p0 (C p4 (C p8 (S p68)))) (by decide +kernel)
  have p484 := L 3537323549 2 32 (C p0 (C p0 (C p9 (C p28 (C p28 (C p92 (S p483))))))) (by decide +kernel)
  have p485 := L 352826800071457 5 49 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p482 (S p484)))))))) (by decide +kernel)
  have p486 := L 3793 5 12 (C p0 (C p0 (C p0 (C p0 (C p4 (S p289)))))) (by decide +kernel)
  have p487 : Nat.Prime 647 := by norm_num
  have p488 := L 43997 2 16 (C p0 (C p0 (C p16 (S p487)))) (by decide +kernel)
  have p489 := L 8975389 7 24 (C p0 (C p0 (C p4 (C p16 (S p488))))) (by decide +kernel)
  have p490 := L 785318929203437 2 50 (C p0 (C p0 (C p138 (C p289 (C p486 (S p489)))))) (by decide +kernel)
  have p491 := L 2937092795220854381 2 62 (C p0 (C p0 (C p8 (C p9 (C p16 (S p490)))))) (by decide +kernel)
  have p492 := L 139477126505948638262231282902920844621567 3 137 (C p0 (C p4 (C p4 (C p480 (C p481 (C p485 (S p491))))))) (by decide +kernel)
  have p493 := L 5779095259647475877757290975799622276050007079 107 153 (C p0 (C p478 (S p492))) (by decide +kernel)
  have p494 := L 17863 6 15 (C p0 (C p4 (C p10 (S p91)))) (by decide +kernel)
  have p495 := L 7502461 11 23 (C p0 (C p0 (C p4 (C p8 (C p12 (S p494)))))) (by decide +kernel)
  have p496 := L 3586176359 23 32 (C p0 (C p231 (S p495))) (by decide +kernel)
  have p497 : Nat.Prime 683 := by norm_num
  have p498 := L 1367 5 11 (C p0 (S p497)) (by decide +kernel)
  have p499 := L 19139 2 15 (C p0 (C p12 (S p498))) (by decide +kernel)
  have p500 := L 634511 11 20 (C p0 (C p8 (C p209 (S p237)))) (by decide +kernel)
  have p501 : Nat.Prime 769 := by norm_num
  have p502 := L 13781 7 14 (C p0 (C p0 (C p8 (C p10 (S p81))))) (by decide +kernel)
  have p503 : Nat.Prime 457 := by norm_num
  have p504 := L 11063971 2 24 (C p0 (C p4 (C p4 (C p8 (C p127 (S p503)))))) (by decide +kernel)
  have p505 := L 1657 11 11 (C p0 (C p0 (C p0 (C p4 (C p4 (S p28)))))) (by decide +kernel)
  have p506 := L 81869057 3 27 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p207 (S p505)))))))))) (by decide +kernel)
  have p507 := L 153588207546579399494129 3 78 (C p0 (C p0 (C p0 (C p0 (C p501 (C p502 (C p504 (S p506)))))))) (by decide +kernel)
  have p508 := L 201437362037686557727146893026004029 2 118 (C p0 (C p0 (C p4 (C p4 (C p4 (C p499 (C p500 (S p507)))))))) (by decide +kernel)
  have p509 := L 5779119244471004802985463682321260968308403289 3 153 (C p0 (C p0 (C p0 (C p496 (S p508))))) (by decide +kernel)
  have p510 := L 19937 3 15 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (S p234))))))) (by decide +kernel)
  have p511 := L 4729 17 13 (C p0 (C p0 (C p0 (C p4 (S p165))))) (by decide +kernel)
  have p512 := L 113497 5 17 (C p0 (C p0 (C p0 (C p4 (S p511))))) (by decide +kernel)
  have p513 := L 3404911 11 22 (C p0 (C p4 (C p8 (S p512)))) (by decide +kernel)
  have p514 : Nat.Prime 113 := by norm_num
  have p515 := L 186451 3 18 (C p0 (C p4 (C p8 (C p8 (C p9 (S p514)))))) (by decide +kernel)
  have p516 := L 165195587 2 28 (C p0 (C p124 (S p515))) (by decide +kernel)
  have p517 : Nat.Prime 461 := by norm_num
  have p518 := L 3897670177 13 32 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (C p3 (C p517 (S p158)))))))))) (by decide +kernel)
  have p519 : Nat.Prime 953 := by norm_num
  have p520 : Nat.Prime 823 := by norm_num
  have p521 := L 1209811 3 21 (C p0 (C p4 (C p8 (C p12 (C p12 (S p520)))))) (by decide +kernel)
  have p522 := L 41506195789 6 36 (C p0 (C p0 (C p4 (C p4 (C p519 (S p521)))))) (by decide +kernel)
  have p523 := L 166522857505469 2 48 (C p0 (C p0 (C p16 (C p99 (S p522))))) (by decide +kernel)
  have p524 := L 5779143229294533728213636388842899660566799499 2 153 (C p0 (C p41 (C p510 (C p513 (C p516 (C p518 (S p523))))))) (by decide +kernel)
  have p525 := L 1607 5 11 (C p0 (C p9 (S p138))) (by decide +kernel)
  have p526 := L 2549 2 12 (C p0 (C p0 (C p12 (C p12 (S p10))))) (by decide +kernel)
  have p527 := L 5099 2 13 (C p0 (S p526)) (by decide +kernel)
  have p528 := L 71387 2 17 (C p0 (C p12 (S p527))) (by decide +kernel)
  have p529 := L 860884387801 38 40 (C p0 (C p0 (C p0 (C p4 (C p8 (C p8 (C p245 (C p5 (S p528))))))))) (by decide +kernel)
  have p530 := L 2341 7 12 (C p0 (C p0 (C p4 (C p4 (C p8 (S p10)))))) (by decide +kernel)
  have p531 := L 3137 3 12 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (S p12)))))))) (by decide +kernel)
  have p532 := L 1609 7 11 (C p0 (C p0 (C p0 (C p4 (S p309))))) (by decide +kernel)
  have p533 := L 19309 6 15 (C p0 (C p0 (C p4 (S p532)))) (by decide +kernel)
  have p534 := L 64399019 2 26 (C p0 (C p39 (C p117 (C p79 (S p436))))) (by decide +kernel)
  have p535 := L 533072797221427 2 49 (C p0 (C p4 (C p12 (C p9 (C p39 (C p28 (C p63 (S p534)))))))) (by decide +kernel)
  have p536 := L 151179265702969750084572263 5 87 (C p0 (C p530 (C p531 (C p533 (S p535))))) (by decide +kernel)
  have p537 := L 6651887690930669003721179573 2 93 (C p0 (C p0 (C p9 (S p536)))) (by decide +kernel)
  have p538 := L 5779167214118062653441809095364538352825195709 2 153 (C p0 (C p0 (C p388 (C p525 (C p529 (S p537)))))) (by decide +kernel)
  have r27 := row 27 240947 base27 (by decide +kernel) p475 p493 p509 p524 p538
  have p539 := L 11243 5 14 (C p0 (C p12 (C p9 (S p138)))) (by decide +kernel)
  have p540 := L 292319 11 19 (C p0 (C p10 (S p539))) (by decide +kernel)
  have p541 := L 375337597 6 29 (C p0 (C p0 (C p4 (C p209 (S p540))))) (by decide +kernel)
  have p542 := L 12761478299 2 34 (C p0 (C p16 (S p541))) (by decide +kernel)
  have p543 := L 10711 3 14 (C p0 (C p4 (C p4 (C p8 (C p12 (S p16)))))) (by decide +kernel)
  have p544 := L 2683 2 12 (C p0 (C p4 (C p4 (S p88)))) (by decide +kernel)
  have p545 := L 10733 2 14 (C p0 (C p0 (S p544))) (by decide +kernel)
  have p546 := L 1123 2 11 (C p0 (C p4 (C p9 (S p16)))) (by decide +kernel)
  have p547 := L 26953 7 15 (C p0 (C p0 (C p0 (C p4 (S p546))))) (by decide +kernel)
  have p548 := L 303657726181223 5 49 (C p0 (C p12 (C p12 (C p543 (C p545 (S p547)))))) (by decide +kernel)
  have p549 := L 76249 7 17 (C p0 (C p0 (C p0 (C p4 (C p4 (C p4 (S p409))))))) (by decide +kernel)
  have p550 := L 33555553 7 26 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p16 (C p24 (S p182))))))))) (by decide +kernel)
  have p551 := L 14428887791 13 34 (C p0 (C p8 (C p47 (S p550)))) (by decide +kernel)
  have p552 := L 2020044290741 2 41 (C p0 (C p0 (C p8 (C p12 (S p551))))) (by decide +kernel)
  have p553 := L 297578921964940703389 2 69 (C p0 (C p0 (C p4 (C p12 (C p28 (C p549 (S p552))))))) (by decide +kernel)
  have p554 := L 1021694863423510026899643727069405243799025662759 109 160 (C p0 (C p124 (C p542 (C p548 (S p553))))) (by decide +kernel)
  have p555 := L 15551 7 14 (C p0 (C p8 (C p8 (S p51)))) (by decide +kernel)
  have p556 := L 40992437 2 26 (C p0 (C p0 (C p479 (S p555)))) (by decide +kernel)
  have p557 := L 37423 6 16 (C p0 (C p4 (C p4 (C p4 (C p4 (C p4 (C p12 (S p9)))))))) (by decide +kernel)
  have p558 := L 3742301 2 22 (C p0 (C p0 (C p8 (C p8 (S p557))))) (by decide +kernel)
  have p559 := L 29938409 3 25 (C p0 (C p0 (C p0 (S p558)))) (by decide +kernel)
  have p560 := L 59876819 2 26 (C p0 (S p559)) (by decide +kernel)
  have p561 := L 49578006133 2 36 (C p0 (C p0 (C p4 (C p4 (C p28 (S p560)))))) (by decide +kernel)
  have p562 := L 297468036799 6 39 (C p0 (C p4 (S p561))) (by decide +kernel)
  have p563 := L 1381 2 11 (C p0 (C p0 (C p4 (C p8 (S p28))))) (by decide +kernel)
  have p564 := L 8287 3 14 (C p0 (C p4 (S p563))) (by decide +kernel)
  have p565 := L 33149 2 16 (C p0 (C p0 (S p564))) (by decide +kernel)
  have p566 := L 1988941 6 21 (C p0 (C p0 (C p4 (C p8 (S p565))))) (by decide +kernel)
  have p567 := L 22051 3 15 (C p0 (C p4 (C p4 (C p8 (C p8 (C p12 (S p12))))))) (by decide +kernel)
  have p568 := L 617429 2 20 (C p0 (C p0 (C p12 (S p567)))) (by decide +kernel)
  have p569 := L 196342423 6 28 (C p0 (C p4 (C p81 (S p568)))) (by decide +kernel)
  have p570 := L 767094249808336833847 3 70 (C p0 (C p4 (C p4 (C p68 (C p126 (C p566 (S p569))))))) (by decide +kernel)
  have p571 := L 4602565498850021003083 2 72 (C p0 (C p4 (S p570))) (by decide +kernel)
  have p572 := L 27615392993100126018499 2 75 (C p0 (C p4 (S p571))) (by decide +kernel)
  have p573 := L 6959079034261231756661749 2 83 (C p0 (C p0 (C p4 (C p4 (C p12 (S p572)))))) (by decide +kernel)
  have p574 := L 6231011770534816104608870940432381367511 7 133 (C p0 (C p8 (C p12 (C p47 (C p562 (S p573)))))) (by decide +kernel)
  have p575 := L 1021697429799627621899058206667220583870674057229 2 160 (C p0 (C p0 (C p556 (S p574)))) (by decide +kernel)
  have p576 := L 3319 6 12 (C p0 (C p4 (C p12 (S p289)))) (by decide +kernel)
  have p577 := L 214831 12 18 (C p0 (C p4 (C p4 (C p8 (C p12 (C p9 (S p3))))))) (by decide +kernel)
  have p578 := L 14178847 6 24 (C p0 (C p4 (C p9 (S p577)))) (by decide +kernel)
  have p579 := L 1057174832321 6 40 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p8 (C p277 (S p578))))))))) (by decide +kernel)
  have p580 := L 69773538933187 3 46 (C p0 (C p4 (C p9 (S p579)))) (by decide +kernel)
  have p581 := L 2421473 3 22 (C p0 (C p0 (C p0 (C p0 (C p0 (C p3 (S p174))))))) (by decide +kernel)
  have p582 := L 9734113 5 24 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (C p138 (S p33))))))))) (by decide +kernel)
  have p583 := L 3907 2 12 (C p0 (C p4 (C p4 (C p12 (S p3))))) (by decide +kernel)
  have p584 := L 6361 19 13 (C p0 (C p0 (C p0 (C p4 (C p8 (S p81)))))) (by decide +kernel)
  have p585 := L 28843 2 15 (C p0 (C p4 (C p9 (C p39 (S p28))))) (by decide +kernel)
  have p586 := L 21504556558831 3 45 (C p0 (C p4 (C p8 (C p583 (C p584 (S p585)))))) (by decide +kernel)
  have p587 := L 1013763152073755667702726239 7 90 (C p0 (C p581 (C p582 (S p586)))) (by decide +kernel)
  have p588 := L 32440420866360181366487239649 3 95 (C p0 (C p0 (C p0 (C p0 (C p0 (S p587)))))) (by decide +kernel)
  have p589 := L 2205948618912492332921132296133 2 101 (C p0 (C p0 (C p16 (S p588)))) (by decide +kernel)
  have p590 := L 1021699996175745216898472686265035923942322451699 2 160 (C p0 (C p576 (C p580 (S p589)))) (by decide +kernel)
  have p591 : Nat.Prime 521 := by norm_num
  have p592 := L 18757 2 15 (C p0 (C p0 (C p4 (C p4 (S p591))))) (by decide +kernel)
  have p593 := L 337627 2 19 (C p0 (C p4 (C p4 (S p592)))) (by decide +kernel)
  have p594 := L 21149 3 15 (C p0 (C p0 (C p16 (S p51)))) (by decide +kernel)
  have p595 := L 42299 2 16 (C p0 (S p594)) (by decide +kernel)
  have p596 := L 344398459 2 29 (C p0 (C p4 (C p28 (C p99 (S p595))))) (by decide +kernel)
  have p597 := L 6781 2 13 (C p0 (C p0 (C p4 (C p8 (S p514))))) (by decide +kernel)
  have p598 := L 108497 3 17 (C p0 (C p0 (C p0 (C p0 (S p597))))) (by decide +kernel)
  have p599 := L 375833609 3 29 (C p0 (C p0 (C p0 (C p247 (S p598))))) (by decide +kernel)
  have p600 := L 31570023157 5 35 (C p0 (C p0 (C p4 (C p12 (S p599))))) (by decide +kernel)
  have p601 := L 161322818332271 7 48 (C p0 (C p8 (C p12 (C p138 (S p600))))) (by decide +kernel)
  have p602 : Nat.Prime 967 := by norm_num
  have p603 := L 498973 5 19 (C p0 (C p0 (C p4 (C p47 (S p602))))) (by decide +kernel)
  have p604 := L 5987677 5 23 (C p0 (C p0 (C p4 (S p603)))) (by decide +kernel)
  have p605 := L 2539 2 12 (C p0 (C p4 (C p4 (C p4 (S p145))))) (by decide +kernel)
  have p606 := L 30469 2 15 (C p0 (C p0 (C p4 (S p605)))) (by decide +kernel)
  have p607 := L 94754689969 19 37 (C p0 (C p0 (C p0 (C p0 (C p4 (C p309 (C p602 (S p606)))))))) (by decide +kernel)
  have p608 := L 6808325733234144157 7 63 (C p0 (C p0 (C p4 (C p604 (S p607))))) (by decide +kernel)
  have p609 := L 1021702562551862811897887165862851264013970846169 3 160 (C p0 (C p0 (C p0 (C p593 (C p596 (C p601 (S p608))))))) (by decide +kernel)
  have p610 : Nat.Prime 271 := by norm_num
  have p611 := L 10133 2 14 (C p0 (C p0 (C p16 (S p88)))) (by decide +kernel)
  have p612 := L 1549 2 11 (C p0 (C p0 (C p4 (C p4 (S p47))))) (by decide +kernel)
  have p613 := L 548347 2 20 (C p0 (C p4 (C p99 (S p612)))) (by decide +kernel)
  have p614 := L 1489 14 11 (C p0 (C p0 (C p0 (C p0 (C p4 (S p3)))))) (by decide +kernel)
  have p615 := L 4472957 2 23 (C p0 (C p0 (C p13 (S p614)))) (by decide +kernel)
  have p616 := L 134188711 15 27 (C p0 (C p4 (C p8 (S p615)))) (by decide +kernel)
  have p617 := L 649529 3 20 (C p0 (C p0 (C p0 (C p9 (C p9 (C p9 (S p68))))))) (by decide +kernel)
  have p618 := L 1299059 2 21 (C p0 (S p617)) (by decide +kernel)
  have p619 := L 2598119 23 22 (C p0 (S p618)) (by decide +kernel)
  have p620 := L 46766143 3 26 (C p0 (C p4 (C p4 (S p619)))) (by decide +kernel)
  have p621 := L 69494488499 2 37 (C p0 (C p89 (S p620))) (by decide +kernel)
  have p622 := L 7499 2 13 (C p0 (C p28 (S p79))) (by decide +kernel)
  have p623 := L 34555393 15 26 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (S p622)))))))))))) (by decide +kernel)
  have p624 := L 212722999309 6 38 (C p0 (C p0 (C p4 (C p4 (C p4 (C p4 (C p39 (S p623)))))))) (by decide +kernel)
  have p625 := L 5136416385613784886419767565182272761523167 5 142 (C p0 (C p277 (C p611 (C p613 (C p616 (C p621 (S p624))))))) (by decide +kernel)
  have p626 := L 1021705128927980406897301645460666604085619240639 109 160 (C p0 (C p610 (C p286 (S p625)))) (by decide +kernel)
  have r28 := row 28 398108 base28 (by decide +kernel) p554 p575 p590 p609 p626
  have p627 := L 25411 7 15 (C p0 (C p4 (C p8 (C p12 (C p9 (S p9)))))) (by decide +kernel)
  have p628 := L 4269049 13 23 (C p0 (C p0 (C p0 (C p4 (C p12 (S p627)))))) (by decide +kernel)
  have p629 := L 17076197 2 25 (C p0 (C p0 (S p628))) (by decide +kernel)
  have p630 : Nat.Prime 331 := by norm_num
  have p631 := L 227877613 5 28 (C p0 (C p0 (C p4 (C p203 (C p630 (S p132)))))) (by decide +kernel)
  have p632 : Nat.Prime 373 := by norm_num
  have p633 := L 1493 2 11 (C p0 (C p0 (S p632))) (by decide +kernel)
  have p634 := L 1043597 2 20 (C p0 (C p0 (C p16 (C p203 (S p88))))) (by decide +kernel)
  have p635 := L 187847461 2 28 (C p0 (C p0 (C p4 (C p4 (C p8 (S p634)))))) (by decide +kernel)
  have p636 := L 34208932681083449 3 55 (C p0 (C p0 (C p0 (C p289 (C p207 (C p633 (S p635))))))) (by decide +kernel)
  have p637 := L 51241 17 16 (C p0 (C p0 (C p0 (C p4 (C p8 (C p12 (S p68))))))) (by decide +kernel)
  have p638 := L 406420635330637 5 49 (C p0 (C p0 (C p4 (C p39 (C p68 (C p250 (C p614 (S p637)))))))) (by decide +kernel)
  have p639 := L 160942571590932253 2 58 (C p0 (C p0 (C p4 (C p4 (C p9 (S p638)))))) (by decide +kernel)
  have p640 := L 85696536540153041843278723913346101426125726413269 2 166 (C p0 (C p0 (C p629 (C p631 (C p636 (S p639)))))) (by decide +kernel)
  have p641 := L 6011 2 13 (C p0 (C p8 (S p219))) (by decide +kernel)
  have p642 := L 66347 2 17 (C p0 (C p12 (C p12 (S p319)))) (by decide +kernel)
  have p643 := L 2392870903 3 32 (C p0 (C p4 (C p641 (S p642)))) (by decide +kernel)
  have p644 := L 60737 3 16 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p10 (S p138)))))))) (by decide +kernel)
  have p645 := L 4449457 15 23 (C p0 (C p0 (C p0 (C p0 (C p4 (C p4 (C p9 (C p81 (S p81))))))))) (by decide +kernel)
  have p646 := L 605126153 3 30 (C p0 (C p0 (C p0 (C p16 (S p645))))) (by decide +kernel)
  have p647 := L 399383260981 2 39 (C p0 (C p0 (C p4 (C p8 (C p9 (S p646)))))) (by decide +kernel)
  have p648 := L 194058728977623977 3 58 (C p0 (C p0 (C p0 (C p644 (S p647))))) (by decide +kernel)
  have p649 : Nat.Prime 241 := by norm_num
  have p650 := L 1399 13 11 (C p0 (C p4 (S p277))) (by decide +kernel)
  have p651 := L 5479 3 13 (C p0 (C p4 (C p9 (S p92)))) (by decide +kernel)
  have p652 := L 11540857 5 24 (C p0 (C p0 (C p0 (C p4 (C p47 (C p81 (S p166))))))) (by decide +kernel)
  have p653 := L 15204599274829369 7 54 (C p0 (C p0 (C p0 (C p4 (C p47 (C p277 (C p651 (S p652)))))))) (by decide +kernel)
  have p654 := L 92274614764239514008079 3 77 (C p0 (C p4 (C p4 (C p649 (C p650 (S p653)))))) (by decide +kernel)
  have p655 := L 85696816275149859698214902189507973493935401410499 2 166 (C p0 (C p643 (C p648 (S p654)))) (by decide +kernel)
  have p656 := L 5366453 3 23 (C p0 (C p0 (C p12 (C p10 (C p28 (S p175)))))) (by decide +kernel)
  have p657 := L 2103649577 3 31 (C p0 (C p0 (C p0 (C p12 (C p12 (S p656)))))) (by decide +kernel)
  have p658 := L 2650598467021 2 42 (C p0 (C p0 (C p4 (C p4 (C p8 (C p12 (S p657))))))) (by decide +kernel)
  have p659 := L 74216757076589 2 47 (C p0 (C p0 (C p12 (S p658)))) (by decide +kernel)
  have p660 : Nat.Prime 191 := by norm_num
  have p661 : Nat.Prime 313 := by norm_num
  have p662 := L 1975657 5 21 (C p0 (C p0 (C p0 (C p4 (C p346 (S p661)))))) (by decide +kernel)
  have p663 := L 11853943 3 24 (C p0 (C p4 (S p662))) (by decide +kernel)
  have p664 := L 38357167042702721 3 56 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p8 (C p203 (C p660 (C p449 (S p663)))))))))))) (by decide +kernel)
  have p665 := L 4519 3 13 (C p0 (C p4 (C p4 (S p323)))) (by decide +kernel)
  have p666 := L 18077 2 15 (C p0 (C p0 (S p665))) (by decide +kernel)
  have p667 := L 108463 5 17 (C p0 (C p4 (S p666))) (by decide +kernel)
  have p668 := L 650779 3 20 (C p0 (C p4 (S p667))) (by decide +kernel)
  have p669 := L 3063867533 2 32 (C p0 (C p0 (C p9 (C p209 (S p668))))) (by decide +kernel)
  have p670 := L 139865552881451 10 47 (C p0 (C p8 (C p8 (C p9 (C p92 (S p669)))))) (by decide +kernel)
  have p671 := L 5314891009495139 2 53 (C p0 (C p39 (S p670))) (by decide +kernel)
  have p672 := L 1881471417361279207 6 61 (C p0 (C p4 (C p99 (S p671)))) (by decide +kernel)
  have p673 := L 85697096010146677553151080465669845561745076407729 3 166 (C p0 (C p0 (C p0 (C p0 (C p659 (C p664 (S p672))))))) (by decide +kernel)
  have p674 := L 2087 5 12 (C p0 (C p12 (S p88))) (by decide +kernel)
  have p675 := L 9421 2 14 (C p0 (C p0 (C p4 (C p8 (S p388))))) (by decide +kernel)
  have p676 := L 5229992783 5 33 (C p0 (C p12 (C p39 (C p674 (S p675))))) (by decide +kernel)
  have p677 := L 1579457820467 2 41 (C p0 (C p315 (S p676))) (by decide +kernel)
  have p678 := L 28430240768407 5 45 (C p0 (C p4 (C p4 (S p677)))) (by decide +kernel)
  have p679 : Nat.Prime 853 := by norm_num
  have p680 : Nat.Prime 347 := by norm_num
  have p681 := L 215141 3 18 (C p0 (C p0 (C p8 (C p3 (S p680))))) (by decide +kernel)
  have p682 := L 54415948749961 11 46 (C p0 (C p0 (C p0 (C p4 (C p8 (C p12 (C p409 (C p679 (S p681))))))))) (by decide +kernel)
  have p683 : Nat.Prime 643 := by norm_num
  have p684 := L 2217473 3 22 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p68 (S p69))))))))))) (by decide +kernel)
  have p685 := L 17948226463 6 35 (C p0 (C p4 (C p39 (C p69 (S p684))))) (by decide +kernel)
  have p686 := L 328632026537531 2 49 (C p0 (C p8 (C p483 (S p685)))) (by decide +kernel)
  have p687 := L 27696875839636430258177 3 75 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p683 (S p686))))))))))))))))))) (by decide +kernel)
  have p688 := L 85697375745143495408087258741831717629554751404959 113 166 (C p0 (C p678 (C p682 (S p687)))) (by decide +kernel)
  have p689 := L 1699 3 11 (C p0 (C p4 (S p435))) (by decide +kernel)
  have p690 := L 2143 3 12 (C p0 (C p4 (C p4 (C p12 (S p16))))) (by decide +kernel)
  have p691 := L 47147 2 16 (C p0 (C p9 (S p690))) (by decide +kernel)
  have p692 : Nat.Prime 661 := by norm_num
  have p693 := L 43627 2 16 (C p0 (C p4 (C p9 (S p692)))) (by decide +kernel)
  have p694 := L 208933 2 18 (C p0 (C p0 (C p4 (C p28 (S p276))))) (by decide +kernel)
  have p695 := L 14625311 7 24 (C p0 (C p8 (C p12 (S p694)))) (by decide +kernel)
  have p696 := L 117002489 3 27 (C p0 (C p0 (C p0 (S p695)))) (by decide +kernel)
  have p697 := L 10208935175207 5 44 (C p0 (C p693 (S p696))) (by decide +kernel)
  have p698 := L 76319167554155022031099 3 77 (C p0 (C p4 (C p4 (C p28 (C p250 (C p691 (S p697))))))) (by decide +kernel)
  have p699 := L 16453 2 15 (C p0 (C p0 (C p4 (C p4 (S p503))))) (by decide +kernel)
  have p700 := L 232433 3 18 (C p0 (C p0 (C p0 (C p0 (C p138 (S p5)))))) (by decide +kernel)
  have p701 := L 13241 3 14 (C p0 (C p0 (C p0 (C p8 (S p630))))) (by decide +kernel)
  have p702 := L 25528649 3 25 (C p0 (C p0 (C p0 (C p649 (S p701))))) (by decide +kernel)
  have p703 := L 125743799960722726889 3 67 (C p0 (C p0 (C p0 (C p12 (C p28 (C p699 (C p700 (S p702)))))))) (by decide +kernel)
  have p704 := L 165227353148389663132147 5 78 (C p0 (C p4 (C p4 (C p138 (S p703))))) (by decide +kernel)
  have p705 := L 85697655480140313263023437017993589697364426402189 2 166 (C p0 (C p0 (C p689 (C p698 (S p704))))) (by decide +kernel)
  have r29 := row 29 306349 base29 (by decide +kernel) p640 p655 p673 p688 p705
  intro n hn hu
  interval_cases n
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
private theorem block35 : ∀ n : ℕ, 30 ≤ n → n ≤ 35 →
    ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ))) := by
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 3 := by norm_num
  have p2 := L 1297 10 11 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (S p1)))))))) (by decide +kernel)
  have p3 := L 20753 3 15 (C p0 (C p0 (C p0 (C p0 (S p2))))) (by decide +kernel)
  have p4 := L 41507 2 16 (C p0 (S p3)) (by decide +kernel)
  have p5 : Nat.Prime 73 := by norm_num
  have p6 : Nat.Prime 17 := by norm_num
  have p7 : Nat.Prime 643 := by norm_num
  have p8 := L 21863 5 15 (C p0 (C p6 (S p7))) (by decide +kernel)
  have p9 := L 3191999 13 22 (C p0 (C p5 (S p8))) (by decide +kernel)
  have p10 : Nat.Prime 41 := by norm_num
  have p11 : Nat.Prime 53 := by norm_num
  have p12 : Nat.Prime 5 := by norm_num
  have p13 : Nat.Prime 89 := by norm_num
  have p14 := L 2671 7 12 (C p0 (C p1 (C p12 (S p13)))) (by decide +kernel)
  have p15 := L 34824499 2 26 (C p0 (C p1 (C p10 (C p11 (S p14))))) (by decide +kernel)
  have p16 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 83 := by norm_num
  have p18 : Nat.Prime 337 := by norm_num
  have p19 : Nat.Prime 739 := by norm_num
  have p20 := L 2149739177 3 32 (C p0 (C p0 (C p0 (C p16 (C p17 (C p18 (S p19))))))) (by decide +kernel)
  have p21 : Nat.Prime 7 := by norm_num
  have p22 : Nat.Prime 463 := by norm_num
  have p23 := L 11113 13 14 (C p0 (C p0 (C p0 (C p1 (S p22))))) (by decide +kernel)
  have p24 : Nat.Prime 587 := by norm_num
  have p25 : Nat.Prime 257 := by norm_num
  have p26 := L 1543 5 11 (C p0 (C p1 (S p25))) (by decide +kernel)
  have p27 := L 5434447 3 23 (C p0 (C p1 (C p24 (S p26)))) (by decide +kernel)
  have p28 : Nat.Prime 331 := by norm_num
  have p29 : Nat.Prime 19 := by norm_num
  have p30 : Nat.Prime 577 := by norm_num
  have p31 := L 2309 2 12 (C p0 (C p0 (S p30))) (by decide +kernel)
  have p32 := L 263227 2 19 (C p0 (C p1 (C p29 (S p31)))) (by decide +kernel)
  have p33 := L 871281371 2 30 (C p0 (C p12 (C p28 (S p32)))) (by decide +kernel)
  have p34 := L 738649459514746573 6 60 (C p0 (C p0 (C p1 (C p16 (C p27 (S p33)))))) (by decide +kernel)
  have p35 := L 229841120420446602640973 2 78 (C p0 (C p0 (C p21 (C p23 (S p34))))) (by decide +kernel)
  have p36 := L 9118900172722311912331917256190807299722374977562189 2 173 (C p0 (C p0 (C p4 (C p9 (C p15 (C p20 (S p35))))))) (by decide +kernel)
  have p37 : Nat.Prime 131 := by norm_num
  have p38 : Nat.Prime 11 := by norm_num
  have p39 := L 1301 2 11 (C p0 (C p0 (C p12 (C p12 (S p16))))) (by decide +kernel)
  have p40 : Nat.Prime 29 := by norm_num
  have p41 := L 8933 2 14 (C p0 (C p0 (C p21 (C p38 (S p40))))) (by decide +kernel)
  have p42 := L 4241 3 13 (C p0 (C p0 (C p0 (C p0 (C p12 (S p11)))))) (by decide +kernel)
  have p43 : Nat.Prime 31 := by norm_num
  have p44 := L 8681 15 14 (C p0 (C p0 (C p0 (C p12 (C p21 (S p43)))))) (by decide +kernel)
  have p45 : Nat.Prime 67 := by norm_num
  have p46 := L 1877 2 11 (C p0 (C p0 (C p21 (S p45)))) (by decide +kernel)
  have p47 := L 15017 3 14 (C p0 (C p0 (C p0 (S p46)))) (by decide +kernel)
  have p48 := L 521450309 2 29 (C p0 (C p0 (C p44 (S p47)))) (by decide +kernel)
  have p49 := L 6257403709 2 33 (C p0 (C p0 (C p1 (S p48)))) (by decide +kernel)
  have p50 := L 371527087818167 5 49 (C p0 (C p21 (C p42 (S p49)))) (by decide +kernel)
  have p51 := L 1200032493652679411 2 61 (C p0 (C p12 (C p6 (C p29 (S p50))))) (by decide +kernel)
  have p52 : Nat.Prime 761 := by norm_num
  have p53 := L 1523 2 11 (C p0 (S p52)) (by decide +kernel)
  have p54 : Nat.Prime 103 := by norm_num
  have p55 := L 16069 2 14 (C p0 (C p0 (C p1 (C p16 (S p54))))) (by decide +kernel)
  have p56 := L 289243 2 19 (C p0 (C p1 (C p1 (S p55)))) (by decide +kernel)
  have p57 : Nat.Prime 229 := by norm_num
  have p58 : Nat.Prime 37 := by norm_num
  have p59 := L 3331 3 12 (C p0 (C p1 (C p1 (C p12 (S p58))))) (by decide +kernel)
  have p60 := L 4436893 5 23 (C p0 (C p0 (C p1 (C p1 (C p58 (S p59)))))) (by decide +kernel)
  have p61 := L 6096290983 3 33 (C p0 (C p1 (C p57 (S p60)))) (by decide +kernel)
  have p62 := L 112851807538935617 3 57 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p56 (S p61)))))))) (by decide +kernel)
  have p63 := L 37812126633995767832021 2 76 (C p0 (C p0 (C p12 (C p38 (C p53 (S p62)))))) (by decide +kernel)
  have p64 := L 34805083140370047060838570234340071921316291039119 3 165 (C p0 (C p1 (C p38 (C p39 (C p41 (C p51 (S p63))))))) (by decide +kernel)
  have p65 := L 9118931782776952329939705401397098843384868252249179 2 173 (C p0 (C p37 (S p64))) (by decide +kernel)
  have p66 : Nat.Prime 97 := by norm_num
  have p67 := L 14551 3 14 (C p0 (C p1 (C p12 (C p12 (S p66))))) (by decide +kernel)
  have p68 : Nat.Prime 61 := by norm_num
  have p69 : Nat.Prime 107 := by norm_num
  have p70 := L 2075587 2 21 (C p0 (C p1 (C p11 (C p68 (S p69))))) (by decide +kernel)
  have p71 := L 12453523 2 24 (C p0 (C p1 (S p70))) (by decide +kernel)
  have p72 := L 4999 3 13 (C p0 (C p1 (C p21 (C p21 (S p6))))) (by decide +kernel)
  have p73 := L 148770241 19 28 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p12 (C p43 (S p72)))))))))) (by decide +kernel)
  have p74 := L 43177 5 16 (C p0 (C p0 (C p0 (C p1 (C p21 (S p25)))))) (by decide +kernel)
  have p75 := L 1888993751 13 31 (C p0 (C p12 (C p12 (C p12 (C p12 (C p12 (C p21 (S p74)))))))) (by decide +kernel)
  have p76 : Nat.Prime 211 := by norm_num
  have p77 := L 1041449 3 20 (C p0 (C p0 (C p0 (C p40 (C p45 (S p45)))))) (by decide +kernel)
  have p78 : Nat.Prime 163 := by norm_num
  have p79 := L 5869 2 13 (C p0 (C p0 (C p1 (C p1 (S p78))))) (by decide +kernel)
  have p80 := L 1255967 5 21 (C p0 (C p69 (S p79))) (by decide +kernel)
  have p81 := L 3014320801 11 32 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p12 (C p12 (S p80))))))))) (by decide +kernel)
  have p82 := L 2797910658043002750337 5 72 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p38 (C p76 (C p77 (S p81)))))))))))) (by decide +kernel)
  have p83 := L 42281885991196240677299249152697 3 106 (C p0 (C p0 (C p0 (C p75 (S p82))))) (by decide +kernel)
  have p84 := L 9118963392831592747547493546603390387047361526936169 3 173 (C p0 (C p0 (C p0 (C p67 (C p71 (C p73 (S p83))))))) (by decide +kernel)
  have p85 := L 1277 2 11 (C p0 (C p0 (C p38 (S p40)))) (by decide +kernel)
  have p86 := L 2474827 5 22 (C p0 (C p1 (C p6 (C p29 (S p85))))) (by decide +kernel)
  have p87 := L 663253637 2 30 (C p0 (C p0 (C p45 (S p86)))) (by decide +kernel)
  have p88 := L 583493 2 20 (C p0 (C p0 (C p21 (C p21 (C p16 (S p57)))))) (by decide +kernel)
  have p89 : Nat.Prime 23 := by norm_num
  have p90 : Nat.Prime 653 := by norm_num
  have p91 := L 16979 2 15 (C p0 (C p16 (S p90))) (by decide +kernel)
  have p92 := L 30460327 5 25 (C p0 (C p1 (C p16 (C p89 (S p91))))) (by decide +kernel)
  have p93 := L 35546775164423 5 46 (C p0 (C p88 (S p92))) (by decide +kernel)
  have p94 := L 143111316811966999 3 57 (C p0 (C p1 (C p38 (C p68 (S p93))))) (by decide +kernel)
  have p95 := L 9463 3 14 (C p0 (C p1 (C p29 (S p17)))) (by decide +kernel)
  have p96 := L 6763 2 13 (C p0 (C p1 (C p21 (C p21 (S p89))))) (by decide +kernel)
  have p97 := L 67631 7 17 (C p0 (C p12 (S p96))) (by decide +kernel)
  have p98 : Nat.Prime 233 := by norm_num
  have p99 := L 6991 6 13 (C p0 (C p1 (C p12 (S p98)))) (by decide +kernel)
  have p100 := L 41947 5 16 (C p0 (C p1 (S p99))) (by decide +kernel)
  have p101 := L 2917 5 12 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p1 (S p1)))))))) (by decide +kernel)
  have p102 := L 70009 19 17 (C p0 (C p0 (C p0 (C p1 (S p101))))) (by decide +kernel)
  have p103 := L 11746670093 2 34 (C p0 (C p0 (C p100 (S p102)))) (by decide +kernel)
  have p104 := L 586386581305182857863 5 69 (C p0 (C p1 (C p16 (C p95 (C p97 (S p103)))))) (by decide +kernel)
  have p105 := L 6874440254962546978958580284279452756856767 3 143 (C p0 (C p1 (C p1 (C p1 (C p58 (C p10 (C p94 (S p104)))))))) (by decide +kernel)
  have p106 := L 9118995002886233165155281691809681930709854801623159 127 173 (C p0 (C p87 (S p105))) (by decide +kernel)
  have p107 : Nat.Prime 461 := by norm_num
  have p108 := L 13831 6 14 (C p0 (C p1 (C p12 (S p107)))) (by decide +kernel)
  have p109 := L 4082911201 11 32 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p12 (C p12 (C p10 (S p108))))))))))) (by decide +kernel)
  have p110 : Nat.Prime 409 := by norm_num
  have p111 := L 4091 2 12 (C p0 (C p12 (S p110))) (by decide +kernel)
  have p112 : Nat.Prime 173 := by norm_num
  have p113 := L 124561 13 17 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p12 (S p112)))))))) (by decide +kernel)
  have p114 := L 105876851 10 27 (C p0 (C p12 (C p12 (C p6 (S p113))))) (by decide +kernel)
  have p115 := L 124744952863009 7 47 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p111 (S p114))))))))) (by decide +kernel)
  have p116 : Nat.Prime 167 := by norm_num
  have p117 : Nat.Prime 71 := by norm_num
  have p118 : Nat.Prime 911 := by norm_num
  have p119 := L 163981 6 18 (C p0 (C p0 (C p1 (C p1 (C p12 (S p118)))))) (by decide +kernel)
  have p120 : Nat.Prime 47 := by norm_num
  have p121 : Nat.Prime 467 := by norm_num
  have p122 := L 219491 2 18 (C p0 (C p12 (C p120 (S p121)))) (by decide +kernel)
  have p123 := L 102218284425641 3 47 (C p0 (C p0 (C p0 (C p12 (C p117 (C p119 (S p122))))))) (by decide +kernel)
  have p124 := L 59082168398020499 2 56 (C p0 (C p6 (C p6 (S p123)))) (by decide +kernel)
  have p125 := L 863436852937299235870831 3 80 (C p0 (C p1 (C p12 (C p116 (C p101 (S p124)))))) (by decide +kernel)
  have p126 := L 558365475270893209830249124552046158643137 10 139 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p115 (S p125)))))))))))) (by decide +kernel)
  have p127 := L 9119026612940873582763069837015973474372348076310149 2 173 (C p0 (C p0 (C p109 (S p126)))) (by decide +kernel)
  have r30 := row 30 288481 base30 (by decide +kernel) p36 p65 p84 p106 p127
  have p128 := L 1693 2 11 (C p0 (C p0 (C p1 (C p1 (S p120))))) (by decide +kernel)
  have p129 : Nat.Prime 151 := by norm_num
  have p130 := L 159457 5 18 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p38 (S p129)))))))) (by decide +kernel)
  have p131 : Nat.Prime 109 := by norm_num
  have p132 := L 202087 3 18 (C p0 (C p1 (C p1 (C p54 (S p131))))) (by decide +kernel)
  have p133 := L 808349 2 20 (C p0 (C p0 (S p132))) (by decide +kernel)
  have p134 : Nat.Prime 193 := by norm_num
  have p135 := L 33769 11 16 (C p0 (C p0 (C p0 (C p1 (C p1 (C p21 (S p45))))))) (by decide +kernel)
  have p136 := L 117313507 2 27 (C p0 (C p1 (C p1 (C p134 (S p135))))) (by decide +kernel)
  have p137 := L 703881043 2 30 (C p0 (C p1 (S p136))) (by decide +kernel)
  have p138 := L 384319049479 7 39 (C p0 (C p1 (C p21 (C p16 (S p137))))) (by decide +kernel)
  have p139 : Nat.Prime 293 := by norm_num
  have p140 : Nat.Prime 43 := by norm_num
  have p141 := L 6709 2 13 (C p0 (C p0 (C p1 (C p16 (S p140))))) (by decide +kernel)
  have p142 := L 7297 5 13 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p29))))))))) (by decide +kernel)
  have p143 := L 3313 10 12 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (S p89))))))) (by decide +kernel)
  have p144 : Nat.Prime 773 := by norm_num
  have p145 := L 4639 3 13 (C p0 (C p1 (S p144))) (by decide +kernel)
  have p146 := L 1361 3 11 (C p0 (C p0 (C p0 (C p0 (C p12 (S p6)))))) (by decide +kernel)
  have p147 := L 10889 3 14 (C p0 (C p0 (C p0 (S p146)))) (by decide +kernel)
  have p148 := L 196003 3 18 (C p0 (C p1 (C p1 (S p147)))) (by decide +kernel)
  have p149 := L 6664103 5 23 (C p0 (C p6 (S p148))) (by decide +kernel)
  have p150 := L 13328207 5 24 (C p0 (S p149)) (by decide +kernel)
  have p151 := L 7783969653857063 5 53 (C p0 (C p29 (C p143 (C p145 (S p150))))) (by decide +kernel)
  have p152 := L 15567939307714127 5 54 (C p0 (S p151)) (by decide +kernel)
  have p153 := L 4912737611030522754614603867 2 92 (C p0 (C p38 (C p139 (C p141 (C p142 (S p152)))))) (by decide +kernel)
  have p154 := L 1648067232381330679745130039877361335992371916635844629 2 181 (C p0 (C p0 (C p128 (C p130 (C p133 (C p138 (S p153))))))) (by decide +kernel)
  have p155 := L 17597 2 15 (C p0 (C p0 (C p11 (S p17)))) (by decide +kernel)
  have p156 := L 14711093 2 24 (C p0 (C p0 (C p38 (C p29 (S p155))))) (by decide +kernel)
  have p157 := L 23392601 6 25 (C p0 (C p0 (C p0 (C p12 (C p12 (C p21 (C p21 (C p21 (C p38 (S p43)))))))))) (by decide +kernel)
  have p158 : Nat.Prime 113 := by norm_num
  have p159 : Nat.Prime 251 := by norm_num
  have p160 := L 546384833 3 30 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p21 (C p140 (C p158 (S p159)))))))))) (by decide +kernel)
  have p161 : Nat.Prime 241 := by norm_num
  have p162 := L 1583 5 11 (C p0 (C p21 (S p158))) (by decide +kernel)
  have p163 := L 206909 2 18 (C p0 (C p0 (C p16 (C p89 (S p112))))) (by decide +kernel)
  have p164 := L 315745616909 2 39 (C p0 (C p0 (C p161 (C p162 (S p163))))) (by decide +kernel)
  have p165 := L 631491233819 2 40 (C p0 (S p164)) (by decide +kernel)
  have p166 := L 1262982467639 7 41 (C p0 (S p165)) (by decide +kernel)
  have p167 := L 2525964935279 7 42 (C p0 (S p166)) (by decide +kernel)
  have p168 : Nat.Prime 439 := by norm_num
  have p169 : Nat.Prime 619 := by norm_num
  have p170 := L 1129490923019 2 41 (C p0 (C p10 (C p112 (C p139 (C p168 (S p169)))))) (by decide +kernel)
  have p171 := L 2258981846039 7 42 (C p0 (S p170)) (by decide +kernel)
  have p172 := L 66730323731992061 2 56 (C p0 (C p0 (C p12 (C p21 (C p76 (S p171)))))) (by decide +kernel)
  have p173 := L 2394542406159913805077324034713301667503 5 131 (C p0 (C p16 (C p160 (C p167 (S p172))))) (by decide +kernel)
  have p174 := L 1648071246858270012781319134318560362037508562521092359 131 181 (C p0 (C p156 (C p157 (S p173)))) (by decide +kernel)
  have p175 : Nat.Prime 883 := by norm_num
  have p176 := L 2393 3 12 (C p0 (C p0 (C p0 (C p16 (S p89))))) (by decide +kernel)
  have p177 : Nat.Prime 139 := by norm_num
  have p178 := L 475381 2 19 (C p0 (C p0 (C p1 (C p1 (C p12 (C p29 (S p177))))))) (by decide +kernel)
  have p179 := L 52573335553 10 36 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (S p178)))))))))))))))) (by decide +kernel)
  have p180 := L 3364693475393 3 42 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p179))))))) (by decide +kernel)
  have p181 := L 4286619487650683 2 52 (C p0 (C p21 (C p21 (C p16 (S p180))))) (by decide +kernel)
  have p182 : Nat.Prime 947 := by norm_num
  have p183 := L 1303 6 11 (C p0 (C p1 (C p21 (S p43)))) (by decide +kernel)
  have p184 := L 52259 2 16 (C p0 (C p6 (C p40 (S p11)))) (by decide +kernel)
  have p185 := L 1070891429 2 30 (C p0 (C p0 (C p120 (C p131 (S p184))))) (by decide +kernel)
  have p186 : Nat.Prime 277 := by norm_num
  have p187 : Nat.Prime 137 := by norm_num
  have p188 := L 264137 3 19 (C p0 (C p0 (C p0 (C p187 (S p161))))) (by decide +kernel)
  have p189 := L 22096116599 7 35 (C p0 (C p129 (C p186 (S p188)))) (by decide +kernel)
  have p190 := L 175189083540092277684874267 2 88 (C p0 (C p1 (C p182 (C p183 (C p185 (S p189)))))) (by decide +kernel)
  have p191 := L 22744097959676020042716486587543 5 105 (C p0 (C p177 (C p121 (S p190)))) (by decide +kernel)
  have p192 := L 1648075261335209345817508228759759388082645208406340089 3 181 (C p0 (C p0 (C p0 (C p175 (C p176 (C p181 (S p191))))))) (by decide +kernel)
  have p193 : Nat.Prime 751 := by norm_num
  have p194 := L 7723 3 13 (C p0 (C p1 (C p1 (C p1 (C p38 (S p16)))))) (by decide +kernel)
  have p195 := L 34799839 3 26 (C p0 (C p1 (C p193 (S p194)))) (by decide +kernel)
  have p196 : Nat.Prime 263 := by norm_num
  have p197 := L 44257 5 16 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p107))))))) (by decide +kernel)
  have p198 := L 6518170961 6 33 (C p0 (C p0 (C p0 (C p0 (C p12 (C p21 (C p196 (S p197)))))))) (by decide +kernel)
  have p199 : Nat.Prime 79 := by norm_num
  have p200 := L 2029 2 11 (C p0 (C p0 (C p1 (C p16 (S p16))))) (by decide +kernel)
  have p201 : Nat.Prime 347 := by norm_num
  have p202 := L 131861 2 18 (C p0 (C p0 (C p12 (C p29 (S p201))))) (by decide +kernel)
  have p203 := L 263723 2 19 (C p0 (S p202)) (by decide +kernel)
  have p204 := L 527447 5 20 (C p0 (S p203)) (by decide +kernel)
  have p205 := L 507270042463 3 39 (C p0 (C p1 (C p199 (C p200 (S p204))))) (by decide +kernel)
  have p206 := L 20023 3 15 (C p0 (C p1 (C p120 (S p117)))) (by decide +kernel)
  have p207 : Nat.Prime 59 := by norm_num
  have p208 := L 54163 2 16 (C p0 (C p1 (C p1 (C p1 (C p6 (S p207)))))) (by decide +kernel)
  have p209 := L 13014068989 2 34 (C p0 (C p0 (C p1 (C p206 (S p208))))) (by decide +kernel)
  have p210 := L 286309517759 11 39 (C p0 (C p38 (S p209))) (by decide +kernel)
  have p211 := L 54478975039182521 6 56 (C p0 (C p0 (C p0 (C p12 (C p45 (C p117 (S p210))))))) (by decide +kernel)
  have p212 := L 1288972549427058446861 2 71 (C p0 (C p0 (C p12 (C p21 (C p16 (C p16 (S p211))))))) (by decide +kernel)
  have p213 := L 7161531484616736730759717 2 83 (C p0 (C p0 (C p1 (C p22 (S p212))))) (by decide +kernel)
  have p214 := L 1648079275812148678853697323200958414127781854291587819 2 181 (C p0 (C p195 (C p198 (C p205 (S p213))))) (by decide +kernel)
  have p215 : Nat.Prime 503 := by norm_num
  have p216 := L 7043 2 13 (C p0 (C p21 (S p215))) (by decide +kernel)
  have p217 := L 6553 10 13 (C p0 (C p0 (C p0 (C p1 (C p1 (C p21 (S p16))))))) (by decide +kernel)
  have p218 : Nat.Prime 797 := by norm_num
  have p219 : Nat.Prime 743 := by norm_num
  have p220 := L 1487 5 11 (C p0 (S p219)) (by decide +kernel)
  have p221 := L 8923 2 14 (C p0 (C p1 (S p220))) (by decide +kernel)
  have p222 := L 14223263 5 24 (C p0 (C p218 (S p221))) (by decide +kernel)
  have p223 := L 28446527 5 25 (C p0 (S p222)) (by decide +kernel)
  have p224 := L 682716649 7 30 (C p0 (C p0 (C p0 (C p1 (S p223))))) (by decide +kernel)
  have p225 := L 116203577326098679 6 57 (C p0 (C p1 (C p1 (C p1 (C p16 (C p58 (C p217 (S p224)))))))) (by decide +kernel)
  have p226 := L 618726877101431025124933 5 80 (C p0 (C p0 (C p1 (C p1 (C p1 (C p21 (C p216 (S p225)))))))) (by decide +kernel)
  have p227 : Nat.Prime 157 := by norm_num
  have p228 := L 356077 2 19 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p21 (S p227)))))))) (by decide +kernel)
  have p229 := L 10429 7 14 (C p0 (C p0 (C p1 (C p38 (S p199))))) (by decide +kernel)
  have p230 : Nat.Prime 367 := by norm_num
  have p231 := L 61657 5 16 (C p0 (C p0 (C p0 (C p1 (C p21 (S p230)))))) (by decide +kernel)
  have p232 := L 12578029 2 24 (C p0 (C p0 (C p1 (C p6 (S p231))))) (by decide +kernel)
  have p233 : Nat.Prime 593 := by norm_num
  have p234 := L 2347 3 12 (C p0 (C p1 (C p6 (S p89)))) (by decide +kernel)
  have p235 := L 337969 13 19 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (S p234))))))) (by decide +kernel)
  have p236 := L 1202493703 6 31 (C p0 (C p1 (C p233 (S p235)))) (by decide +kernel)
  have p237 := L 8202408862614996381197 2 73 (C p0 (C p0 (C p16 (C p229 (C p232 (S p236)))))) (by decide +kernel)
  have p238 := L 110986187341787682524244398423 5 97 (C p0 (C p29 (C p228 (S p237)))) (by decide +kernel)
  have p239 := L 665917124050726095145466390539 2 100 (C p0 (C p1 (S p238))) (by decide +kernel)
  have p240 := L 1648083290289088011889886417642157440172918500176835549 2 181 (C p0 (C p0 (C p226 (S p239)))) (by decide +kernel)
  have r31 := row 31 410531 base31 (by decide +kernel) p154 p174 p192 p214 p240
  have p241 : Nat.Prime 691 := by norm_num
  have p242 := L 2591 7 12 (C p0 (C p12 (C p21 (S p58)))) (by decide +kernel)
  have p243 := L 24781 2 15 (C p0 (C p0 (C p1 (C p12 (C p21 (S p207)))))) (by decide +kernel)
  have p244 := L 21143 10 15 (C p0 (C p38 (C p43 (S p43)))) (by decide +kernel)
  have p245 := L 126859 2 17 (C p0 (C p1 (S p244))) (by decide +kernel)
  have p246 := L 376771231 7 29 (C p0 (C p1 (C p1 (C p1 (C p12 (C p38 (S p245))))))) (by decide +kernel)
  have p247 : Nat.Prime 307 := by norm_num
  have p248 := L 69997 2 17 (C p0 (C p0 (C p1 (C p29 (S p247))))) (by decide +kernel)
  have p249 : Nat.Prime 191 := by norm_num
  have p250 := L 21011 2 15 (C p0 (C p12 (C p38 (S p249)))) (by decide +kernel)
  have p251 := L 126067 3 17 (C p0 (C p1 (S p250))) (by decide +kernel)
  have p252 := L 9833227 5 24 (C p0 (C p1 (C p16 (S p251)))) (by decide +kernel)
  have p253 := L 58999363 2 26 (C p0 (C p1 (S p252))) (by decide +kernel)
  have p254 := L 235997453 2 28 (C p0 (C p0 (S p253))) (by decide +kernel)
  have p255 := L 471994907 2 29 (C p0 (S p254)) (by decide +kernel)
  have p256 := L 28477 2 15 (C p0 (C p0 (C p1 (C p1 (C p21 (S p158)))))) (by decide +kernel)
  have p257 : Nat.Prime 197 := by norm_num
  have p258 := L 457829 2 19 (C p0 (C p0 (C p21 (C p17 (S p257))))) (by decide +kernel)
  have p259 := L 209685683 2 28 (C p0 (C p57 (S p258))) (by decide +kernel)
  have p260 := L 27678510157 5 35 (C p0 (C p0 (C p1 (C p38 (S p259))))) (by decide +kernel)
  have p261 := L 1273211467223 5 41 (C p0 (C p89 (S p260))) (by decide +kernel)
  have p262 := L 4785956069678436973 2 63 (C p0 (C p0 (C p1 (C p38 (C p256 (S p261)))))) (by decide +kernel)
  have p263 := L 11926638057860045043836630200683064877 2 124 (C p0 (C p0 (C p131 (C p112 (C p248 (C p255 (S p262))))))) (by decide +kernel)
  have p264 := L 797480464661464811288264391888343945372657383875484637229 2 190 (C p0 (C p0 (C p241 (C p242 (C p243 (C p246 (S p263))))))) (by decide +kernel)
  have p265 : Nat.Prime 953 := by norm_num
  have p266 := L 1907 2 11 (C p0 (S p265)) (by decide +kernel)
  have p267 : Nat.Prime 383 := by norm_num
  have p268 := L 16087 5 14 (C p0 (C p1 (C p21 (S p267)))) (by decide +kernel)
  have p269 := L 588893 5 20 (C p0 (C p0 (C p89 (C p58 (S p112))))) (by decide +kernel)
  have p270 := L 3533359 3 22 (C p0 (C p1 (S p269))) (by decide +kernel)
  have p271 := L 132527 5 18 (C p0 (C p89 (C p140 (S p45)))) (by decide +kernel)
  have p272 := L 7951621 2 23 (C p0 (C p0 (C p1 (C p12 (S p271))))) (by decide +kernel)
  have p273 := L 2989809497 3 32 (C p0 (C p0 (C p0 (C p120 (S p272))))) (by decide +kernel)
  have p274 := L 21128140589020847 5 55 (C p0 (C p270 (S p273))) (by decide +kernel)
  have p275 := L 4153 5 13 (C p0 (C p0 (C p0 (C p1 (S p112))))) (by decide +kernel)
  have p276 : Nat.Prime 607 := by norm_num
  have p277 := L 2531 2 12 (C p0 (C p12 (C p38 (S p89)))) (by decide +kernel)
  have p278 := L 7962527 11 23 (C p0 (C p38 (C p38 (C p16 (S p277))))) (by decide +kernel)
  have p279 := L 4509961 17 23 (C p0 (C p0 (C p0 (C p1 (C p12 (C p21 (C p21 (C p16 (S p207))))))))) (by decide +kernel)
  have p280 := L 234517973 2 28 (C p0 (C p0 (C p16 (S p279)))) (by decide +kernel)
  have p281 := L 24389869193 3 35 (C p0 (C p0 (C p0 (C p16 (S p280))))) (by decide +kernel)
  have p282 := L 48779738387 2 36 (C p0 (S p281)) (by decide +kernel)
  have p283 := L 10875479550863870573 2 64 (C p0 (C p0 (C p21 (C p278 (S p282))))) (by decide +kernel)
  have p284 := L 13202832174748738875623 5 74 (C p0 (C p276 (S p283))) (by decide +kernel)
  have p285 := L 330742775715084483704388708209 3 99 (C p0 (C p0 (C p0 (C p0 (C p16 (C p40 (C p275 (S p284)))))))) (by decide +kernel)
  have p286 := L 12997642547247008652317293907810682562891921422781 6 164 (C p0 (C p0 (C p1 (C p12 (C p43 (C p274 (S p285))))))) (by decide +kernel)
  have p287 := L 797480990557943863916005163260141017784570284486452089859 2 190 (C p0 (C p266 (C p268 (S p286)))) (by decide +kernel)
  have p288 := L 33199 3 16 (C p0 (C p1 (C p38 (S p215)))) (by decide +kernel)
  have p289 := L 20368723 3 25 (C p0 (C p1 (C p38 (C p29 (C p58 (S p168)))))) (by decide +kernel)
  have p290 : Nat.Prime 239 := by norm_num
  have p291 := L 89385113 3 27 (C p0 (C p0 (C p0 (C p66 (C p57 (S p215)))))) (by decide +kernel)
  have p292 := L 178770227 2 28 (C p0 (S p291)) (by decide +kernel)
  have p293 := L 2990825897711 7 42 (C p0 (C p12 (C p21 (C p290 (S p292))))) (by decide +kernel)
  have p294 := L 15351664671428826649357 5 74 (C p0 (C p0 (C p1 (C p1 (C p21 (C p289 (S p293))))))) (by decide +kernel)
  have p295 := L 21961 17 15 (C p0 (C p0 (C p0 (C p1 (C p1 (C p12 (S p68))))))) (by decide +kernel)
  have p296 := L 7741 7 13 (C p0 (C p0 (C p1 (C p1 (C p12 (S p140)))))) (by decide +kernel)
  have p297 := L 46447 3 16 (C p0 (C p1 (S p296))) (by decide +kernel)
  have p298 : Nat.Prime 127 := by norm_num
  have p299 := L 183389 2 18 (C p0 (C p0 (C p29 (C p29 (S p298))))) (by decide +kernel)
  have p300 := L 1549 2 11 (C p0 (C p0 (C p1 (C p1 (S p140))))) (by decide +kernel)
  have p301 := L 99137 3 17 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p300))))))) (by decide +kernel)
  have p302 := L 594823 3 20 (C p0 (C p1 (S p301))) (by decide +kernel)
  have p303 := L 148705751 19 28 (C p0 (C p12 (C p12 (C p12 (S p302))))) (by decide +kernel)
  have p304 := L 46906118228639081 3 56 (C p0 (C p0 (C p0 (C p12 (C p140 (C p299 (S p303))))))) (by decide +kernel)
  have p305 := L 195591582817202922964560109577 3 98 (C p0 (C p0 (C p0 (C p21 (C p5 (C p295 (C p297 (S p304)))))))) (by decide +kernel)
  have p306 := L 797481516454422916543745934631938090196483185097419542489 3 190 (C p0 (C p0 (C p0 (C p288 (C p294 (S p305)))))) (by decide +kernel)
  have p307 := L 1447 3 11 (C p0 (C p1 (S p161))) (by decide +kernel)
  have p308 := L 43411 3 16 (C p0 (C p1 (C p12 (S p307)))) (by decide +kernel)
  have p309 := L 4389807143 10 33 (C p0 (C p21 (C p43 (C p98 (S p308))))) (by decide +kernel)
  have p310 := L 1291 2 11 (C p0 (C p1 (C p12 (S p140)))) (by decide +kernel)
  have p311 := L 543542057 3 30 (C p0 (C p0 (C p0 (C p45 (C p37 (S p296)))))) (by decide +kernel)
  have p312 := L 9461691838984387771 2 64 (C p0 (C p1 (C p1 (C p12 (C p98 (C p7 (C p310 (S p311)))))))) (by decide +kernel)
  have p313 := L 1039 3 11 (C p0 (C p1 (S p112))) (by decide +kernel)
  have p314 := L 1787 2 11 (C p0 (C p29 (S p120))) (by decide +kernel)
  have p315 := L 3433 5 12 (C p0 (C p0 (C p0 (C p1 (C p38 (S p16)))))) (by decide +kernel)
  have p316 := L 72477497 5 27 (C p0 (C p0 (C p0 (C p21 (C p16 (C p40 (S p315))))))) (by decide +kernel)
  have p317 := L 23627664023 5 35 (C p0 (C p78 (S p316))) (by decide +kernel)
  have p318 := L 773380698800837 2 50 (C p0 (C p0 (C p21 (C p21 (C p116 (S p317)))))) (by decide +kernel)
  have p319 := L 196248445843507592099 2 68 (C p0 (C p117 (C p314 (S p318)))) (by decide +kernel)
  have p320 := L 9600120330964981404802117603 2 93 (C p0 (C p1 (C p21 (C p29 (C p207 (C p313 (S p319))))))) (by decide +kernel)
  have p321 := L 797482042350901969171486706003735162608396085708386995119 181 190 (C p0 (C p309 (C p312 (S p320)))) (by decide +kernel)
  have p322 := L 123601 17 17 (C p0 (C p0 (C p0 (C p0 (C p1 (C p12 (C p12 (S p54)))))))) (by decide +kernel)
  have p323 := L 4449637 6 23 (C p0 (C p0 (C p1 (C p1 (S p322))))) (by decide +kernel)
  have p324 := L 1399 13 11 (C p0 (C p1 (S p98))) (by decide +kernel)
  have p325 := L 12439909 6 24 (C p0 (C p0 (C p1 (C p1 (C p16 (C p29 (S p324))))))) (by decide +kernel)
  have p326 := L 25601332723 2 35 (C p0 (C p1 (C p21 (C p21 (C p21 (S p325)))))) (by decide +kernel)
  have p327 := L 92272476240192956311 3 67 (C p0 (C p1 (C p1 (C p1 (C p1 (C p12 (C p323 (S p326)))))))) (by decide +kernel)
  have p328 : Nat.Prime 673 := by norm_num
  have p329 := L 34403 2 16 (C p0 (C p54 (S p116))) (by decide +kernel)
  have p330 := L 3911 13 12 (C p0 (C p12 (C p6 (S p89)))) (by decide +kernel)
  have p331 := L 1321919 7 21 (C p0 (C p16 (C p16 (S p330)))) (by decide +kernel)
  have p332 := L 142767253 2 28 (C p0 (C p0 (C p1 (C p1 (C p1 (S p331)))))) (by decide +kernel)
  have p333 := L 1223 5 11 (C p0 (C p16 (S p120))) (by decide +kernel)
  have p334 := L 9851 2 14 (C p0 (C p12 (C p12 (S p257)))) (by decide +kernel)
  have p335 := L 6947 2 13 (C p0 (C p89 (S p129))) (by decide +kernel)
  have p336 := L 12504601 11 24 (C p0 (C p0 (C p0 (C p1 (C p1 (C p12 (C p12 (S p335)))))))) (by decide +kernel)
  have p337 := L 114797276859322627 2 57 (C p0 (C p1 (C p298 (C p333 (C p334 (S p336)))))) (by decide +kernel)
  have p338 := L 2160672935045840057006612326616228167 3 121 (C p0 (C p1 (C p16 (C p5 (C p328 (C p329 (C p332 (S p337)))))))) (by decide +kernel)
  have p339 := L 797482568247381021799227477375532235020308986319354447749 2 190 (C p0 (C p0 (C p327 (S p338)))) (by decide +kernel)
  have r32 := row 32 1516421 base32 (by decide +kernel) p264 p287 p306 p321 p339
  have p340 := L 6581 14 13 (C p0 (C p0 (C p12 (C p21 (S p120))))) (by decide +kernel)
  have p341 := L 13163 2 14 (C p0 (S p340)) (by decide +kernel)
  have p342 := L 1777 5 11 (C p0 (C p0 (C p0 (C p0 (C p1 (S p58)))))) (by decide +kernel)
  have p343 := L 7109 2 13 (C p0 (C p0 (S p342))) (by decide +kernel)
  have p344 := L 56873 3 16 (C p0 (C p0 (C p0 (S p343)))) (by decide +kernel)
  have p345 : Nat.Prime 397 := by norm_num
  have p346 := L 6859367 5 23 (C p0 (C p11 (C p78 (S p345)))) (by decide +kernel)
  have p347 := L 21061 7 15 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p12 (S p16)))))))) (by decide +kernel)
  have p348 := L 1390027 7 21 (C p0 (C p1 (C p38 (S p347)))) (by decide +kernel)
  have p349 := L 3511 7 12 (C p0 (C p1 (C p1 (C p1 (C p12 (S p16)))))) (by decide +kernel)
  have p350 := L 8513 5 14 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p21 (S p29)))))))) (by decide +kernel)
  have p351 := L 43783 3 16 (C p0 (C p1 (S p142))) (by decide +kernel)
  have p352 := L 6043 5 13 (C p0 (C p1 (C p29 (S p11)))) (by decide +kernel)
  have p353 := L 1032446551 3 30 (C p0 (C p1 (C p12 (C p12 (C p6 (C p45 (S p352))))))) (by decide +kernel)
  have p354 : Nat.Prime 431 := by norm_num
  have p355 := L 90262599967 5 37 (C p0 (C p1 (C p1 (C p1 (C p1 (C p21 (C p38 (C p54 (C p78 (S p354)))))))))) (by decide +kernel)
  have p356 := L 3658606068219300462138160276130191 6 112 (C p0 (C p1 (C p12 (C p349 (C p350 (C p351 (C p353 (S p355)))))))) (by decide +kernel)
  have p357 := L 20342244868754678253938082056593684020629 2 134 (C p0 (C p0 (C p348 (S p356)))) (by decide +kernel)
  have p358 := L 9194694680677114570780013089580345177324309 2 143 (C p0 (C p0 (C p158 (S p357)))) (by decide +kernel)
  have p359 := L 188861033740780750363121658818379897270762853598124014901989 2 197 (C p0 (C p0 (C p341 (C p344 (C p346 (S p358)))))) (by decide +kernel)
  have p360 : Nat.Prime 227 := by norm_num
  have p361 := L 11351 7 14 (C p0 (C p12 (C p12 (S p360)))) (by decide +kernel)
  have p362 := L 72871 6 17 (C p0 (C p1 (C p12 (C p21 (S p201))))) (by decide +kernel)
  have p363 : Nat.Prime 101 := by norm_num
  have p364 : Nat.Prime 991 := by norm_num
  have p365 := L 847570589 2 30 (C p0 (C p0 (C p40 (C p5 (C p363 (S p364)))))) (by decide +kernel)
  have p366 := L 1864825521812637016706551 3 81 (C p0 (C p1 (C p1 (C p12 (C p12 (C p89 (C p25 (C p361 (C p362 (S p365)))))))))) (by decide +kernel)
  have p367 : Nat.Prime 179 := by norm_num
  have p368 : Nat.Prime 977 := by norm_num
  have p369 := L 29311 3 15 (C p0 (C p1 (C p12 (S p368)))) (by decide +kernel)
  have p370 := L 527599 3 20 (C p0 (C p1 (C p1 (S p369)))) (by decide +kernel)
  have p371 := L 144493538131 10 38 (C p0 (C p1 (C p1 (C p12 (C p6 (C p367 (S p370))))))) (by decide +kernel)
  have p372 : Nat.Prime 281 := by norm_num
  have p373 := L 5953 7 13 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p43)))))))) (by decide +kernel)
  have p374 := L 32413 5 15 (C p0 (C p0 (C p1 (C p58 (S p5))))) (by decide +kernel)
  have p375 := L 10890769 11 24 (C p0 (C p0 (C p0 (C p0 (C p1 (C p21 (S p374))))))) (by decide +kernel)
  have p376 := L 184001821692951701 2 58 (C p0 (C p0 (C p12 (C p12 (C p363 (C p372 (C p373 (S p375)))))))) (by decide +kernel)
  have p377 := L 9200091084647585051 2 63 (C p0 (C p12 (C p12 (S p376)))) (by decide +kernel)
  have p378 := L 2658707423896397958527468159363 2 102 (C p0 (C p371 (S p377))) (by decide +kernel)
  have p379 := L 50637741595530795518114158563227699 2 116 (C p0 (C p13 (C p69 (S p378)))) (by decide +kernel)
  have p380 := L 188861105788598380573122144496316096191194920981826555912299 2 197 (C p0 (C p366 (S p379))) (by decide +kernel)
  have p381 := L 1489 14 11 (C p0 (C p0 (C p0 (C p0 (C p1 (S p43)))))) (by decide +kernel)
  have p382 := L 696853 2 20 (C p0 (C p0 (C p1 (C p1 (C p16 (S p381)))))) (by decide +kernel)
  have p383 : Nat.Prime 719 := by norm_num
  have p384 : Nat.Prime 523 := by norm_num
  have p385 := L 5231 7 13 (C p0 (C p12 (S p384))) (by decide +kernel)
  have p386 := L 10463 5 14 (C p0 (S p385)) (by decide +kernel)
  have p387 := L 35323 3 16 (C p0 (C p1 (C p21 (C p40 (S p40))))) (by decide +kernel)
  have p388 := L 205622872767647801 3 58 (C p0 (C p0 (C p0 (C p12 (C p12 (C p11 (C p5 (C p383 (C p386 (S p387)))))))))) (by decide +kernel)
  have p389 : Nat.Prime 709 := by norm_num
  have p390 := L 2837 2 12 (C p0 (C p0 (S p389))) (by decide +kernel)
  have p391 : Nat.Prime 401 := by norm_num
  have p392 := L 1395481 7 21 (C p0 (C p0 (C p0 (C p1 (C p12 (C p40 (S p391))))))) (by decide +kernel)
  have p393 := L 104047063361 3 37 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (C p98 (S p392))))))))) (by decide +kernel)
  have p394 := L 5434001 3 23 (C p0 (C p0 (C p0 (C p0 (C p12 (C p12 (C p12 (C p38 (C p16 (S p29)))))))))) (by decide +kernel)
  have p395 := L 3979253724289 17 42 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p266 (S p394)))))))))) (by decide +kernel)
  have p396 := L 305102910500950931348632449886751 7 108 (C p0 (C p12 (C p12 (C p12 (C p313 (C p390 (C p393 (S p395)))))))) (by decide +kernel)
  have p397 := L 16938756975683538241128565688733159568053358129828771 10 174 (C p0 (C p1 (C p1 (C p1 (C p12 (C p388 (S p396))))))) (by decide +kernel)
  have p398 := L 188861177836416010783122630174252295111626988365529096922609 3 197 (C p0 (C p0 (C p0 (C p0 (C p382 (S p397)))))) (by decide +kernel)
  have p399 := L 1103 5 11 (C p0 (C p29 (S p40))) (by decide +kernel)
  have p400 := L 6619 2 13 (C p0 (C p1 (S p399))) (by decide +kernel)
  have p401 := L 1307 2 11 (C p0 (S p90)) (by decide +kernel)
  have p402 := L 10457 3 14 (C p0 (C p0 (C p0 (S p401)))) (by decide +kernel)
  have p403 : Nat.Prime 499 := by norm_num
  have p404 := L 2887 5 12 (C p0 (C p1 (C p16 (S p58)))) (by decide +kernel)
  have p405 := L 190543 10 18 (C p0 (C p1 (C p38 (S p404)))) (by decide +kernel)
  have p406 := L 4573033 7 23 (C p0 (C p0 (C p0 (C p1 (S p405))))) (by decide +kernel)
  have p407 := L 18292133 2 25 (C p0 (C p0 (S p406))) (by decide +kernel)
  have p408 := L 36584267 2 26 (C p0 (S p407)) (by decide +kernel)
  have p409 := L 453832953932381 2 49 (C p0 (C p0 (C p12 (C p38 (C p158 (C p403 (S p408))))))) (by decide +kernel)
  have p410 := L 477211025122743147435018217 5 89 (C p0 (C p0 (C p0 (C p1 (C p1 (C p76 (C p400 (C p402 (S p409))))))))) (by decide +kernel)
  have p411 : Nat.Prime 683 := by norm_num
  have p412 := L 1367 5 11 (C p0 (S p411)) (by decide +kernel)
  have p413 := L 2269 2 12 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (S p21))))))) (by decide +kernel)
  have p414 := L 1453 2 11 (C p0 (C p0 (C p1 (C p38 (S p38))))) (by decide +kernel)
  have p415 := L 5813 2 13 (C p0 (C p0 (S p414))) (by decide +kernel)
  have p416 : Nat.Prime 373 := by norm_num
  have p417 := L 31333 5 15 (C p0 (C p0 (C p1 (C p21 (S p416))))) (by decide +kernel)
  have p418 := L 5101 6 13 (C p0 (C p0 (C p1 (C p12 (C p12 (S p6)))))) (by decide +kernel)
  have p419 := L 4703123 2 23 (C p0 (C p107 (S p418))) (by decide +kernel)
  have p420 := L 9406247 5 24 (C p0 (S p419)) (by decide +kernel)
  have p421 := L 131687459 2 27 (C p0 (C p21 (S p420))) (by decide +kernel)
  have p422 := L 268596716597728313 3 58 (C p0 (C p0 (C p0 (C p199 (C p54 (C p417 (S p421))))))) (by decide +kernel)
  have p423 := L 435859526054839169645416537831 12 99 (C p0 (C p1 (C p1 (C p12 (C p412 (C p413 (C p415 (S p422)))))))) (by decide +kernel)
  have p424 := L 94430624942116820496561557926094247016029527874615818966459 2 196 (C p0 (C p360 (C p410 (S p423)))) (by decide +kernel)
  have p425 := L 188861249884233640993123115852188494032059055749231637932919 139 197 (C p0 (S p424)) (by decide +kernel)
  have p426 := L 2273 3 12 (C p0 (C p0 (C p0 (C p0 (C p0 (S p117)))))) (by decide +kernel)
  have p427 := L 4001 3 12 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (C p12 (S p12)))))))) (by decide +kernel)
  have p428 := L 2017 5 11 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (S p21)))))))) (by decide +kernel)
  have p429 := L 8069 2 13 (C p0 (C p0 (S p428))) (by decide +kernel)
  have p430 := L 16139 2 14 (C p0 (S p429)) (by decide +kernel)
  have p431 := L 129113 3 17 (C p0 (C p0 (C p0 (S p430)))) (by decide +kernel)
  have p432 := L 774679 6 20 (C p0 (C p1 (S p431))) (by decide +kernel)
  have p433 := L 6198981359 7 33 (C p0 (C p427 (S p432))) (by decide +kernel)
  have p434 := L 63691 15 16 (C p0 (C p1 (C p12 (C p38 (S p134))))) (by decide +kernel)
  have p435 := L 26622839 11 25 (C p0 (C p38 (C p29 (S p434)))) (by decide +kernel)
  have p436 : Nat.Prime 199 := by norm_num
  have p437 := L 1270417 5 21 (C p0 (C p0 (C p0 (C p0 (C p1 (C p21 (C p29 (S p436)))))))) (by decide +kernel)
  have p438 := L 26549174467 2 35 (C p0 (C p1 (C p1 (C p1 (C p1 (C p1 (C p140 (S p437)))))))) (by decide +kernel)
  have p439 := L 1280747688121147485157 2 71 (C p0 (C p0 (C p1 (C p129 (C p435 (S p438)))))) (by decide +kernel)
  have p440 := L 1643027 2 21 (C p0 (C p21 (C p38 (C p120 (S p360))))) (by decide +kernel)
  have p441 := L 16651 2 15 (C p0 (C p1 (C p1 (C p12 (C p12 (S p58)))))) (by decide +kernel)
  have p442 := L 27749 3 15 (C p0 (C p0 (C p21 (S p364)))) (by decide +kernel)
  have p443 := L 4384343 5 23 (C p0 (C p199 (S p442))) (by decide +kernel)
  have p444 := L 51394601486273 3 46 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p38 (C p441 (S p443))))))))) (by decide +kernel)
  have p445 := L 1308186585647723866403533 2 81 (C p0 (C p0 (C p1 (C p310 (C p440 (S p444)))))) (by decide +kernel)
  have p446 := L 20772252742196576243194412838773063457159164444889372959 7 184 (C p0 (C p433 (C p439 (S p445)))) (by decide +kernel)
  have p447 := L 188861321932051271203123601530124692952491123132934178943229 2 197 (C p0 (C p0 (C p426 (S p446)))) (by decide +kernel)
  have r33 := row 33 2621329 base33 (by decide +kernel) p359 p380 p398 p425 p447
  have p448 : Nat.Prime 491 := by norm_num
  have p449 := L 1663 3 11 (C p0 (C p1 (S p186))) (by decide +kernel)
  have p450 := L 34294387 2 26 (C p0 (C p1 (C p21 (C p448 (S p449))))) (by decide +kernel)
  have p451 := L 335171 2 19 (C p0 (C p12 (C p38 (C p38 (S p186))))) (by decide +kernel)
  have p452 := L 1009 11 10 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (S p21))))))) (by decide +kernel)
  have p453 := L 10091 2 14 (C p0 (C p12 (S p452))) (by decide +kernel)
  have p454 := L 2542933 2 22 (C p0 (C p0 (C p1 (C p1 (C p21 (S p453)))))) (by decide +kernel)
  have p455 := L 315323693 2 29 (C p0 (C p0 (C p43 (S p454)))) (by decide +kernel)
  have p456 := L 1669 2 11 (C p0 (C p0 (C p1 (S p177)))) (by decide +kernel)
  have p457 := L 15401 6 14 (C p0 (C p0 (C p0 (C p12 (C p12 (C p21 (S p38))))))) (by decide +kernel)
  have p458 := L 4928321 3 23 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p12 (S p457)))))))) (by decide +kernel)
  have p459 := L 65802941993 3 36 (C p0 (C p0 (C p0 (C p456 (S p458))))) (by decide +kernel)
  have p460 := L 2011 3 11 (C p0 (C p1 (C p12 (S p45)))) (by decide +kernel)
  have p461 : Nat.Prime 311 := by norm_num
  have p462 : Nat.Prime 379 := by norm_num
  have p463 := L 5081 3 13 (C p0 (C p0 (C p0 (C p12 (S p298))))) (by decide +kernel)
  have p464 := L 243889 17 18 (C p0 (C p0 (C p0 (C p0 (C p1 (S p463)))))) (by decide +kernel)
  have p465 := L 374125727 10 29 (C p0 (C p16 (C p207 (S p464)))) (by decide +kernel)
  have p466 := L 462247300737581 2 49 (C p0 (C p0 (C p12 (C p78 (C p462 (S p465)))))) (by decide +kernel)
  have p467 := L 173373246098441555347 2 68 (C p0 (C p1 (C p1 (C p45 (C p461 (S p466)))))) (by decide +kernel)
  have p468 := L 102504157783765994534028199 3 87 (C p0 (C p1 (C p21 (C p21 (C p460 (S p467)))))) (by decide +kernel)
  have p469 := L 1425738337294912339190956776168352751215714932454643 2 170 (C p0 (C p451 (C p455 (C p459 (S p468))))) (by decide +kernel)
  have p470 := L 977896445998565137825798771643797328054128967505567739776821 2 200 (C p0 (C p0 (C p12 (C p450 (S p469))))) (by decide +kernel)
  have p471 := L 7823171567988521102606390173150378624433031740044541918214569 3 203 (C p0 (C p0 (C p0 (S p470)))) (by decide +kernel)
  have p472 : Nat.Prime 317 := by norm_num
  have p473 := L 75347 2 17 (C p0 (C p363 (S p416))) (by decide +kernel)
  have p474 := L 3671 13 12 (C p0 (C p12 (S p230))) (by decide +kernel)
  have p475 := L 22027 3 15 (C p0 (C p1 (S p474))) (by decide +kernel)
  have p476 := L 2599187 2 22 (C p0 (C p207 (S p475))) (by decide +kernel)
  have p477 := L 51983741 2 26 (C p0 (C p0 (C p12 (S p476)))) (by decide +kernel)
  have p478 := L 103967483 2 27 (C p0 (S p477)) (by decide +kernel)
  have p479 := L 207934967 5 28 (C p0 (S p478)) (by decide +kernel)
  have p480 := L 203016561870877943 5 58 (C p0 (C p38 (C p29 (C p43 (C p473 (S p479)))))) (by decide +kernel)
  have p481 := L 5278430608642826519 11 63 (C p0 (C p16 (S p480))) (by decide +kernel)
  have p482 : Nat.Prime 269 := by norm_num
  have p483 := L 12329 3 14 (C p0 (C p0 (C p0 (C p89 (S p45))))) (by decide +kernel)
  have p484 : Nat.Prime 443 := by norm_num
  have p485 := L 11519 7 14 (C p0 (C p16 (S p484))) (by decide +kernel)
  have p486 : Nat.Prime 283 := by norm_num
  have p487 := L 1699 3 11 (C p0 (C p1 (S p486))) (by decide +kernel)
  have p488 : Nat.Prime 149 := by norm_num
  have p489 := L 20563 3 15 (C p0 (C p1 (C p89 (S p488)))) (by decide +kernel)
  have p490 := L 558984593 3 30 (C p0 (C p0 (C p0 (C p0 (C p487 (S p489)))))) (by decide +kernel)
  have p491 := L 25755774107069 2 45 (C p0 (C p0 (C p485 (S p490)))) (by decide +kernel)
  have p492 := L 5821931 2 23 (C p0 (C p12 (C p30 (S p452)))) (by decide +kernel)
  have p493 := L 6869 2 13 (C p0 (C p0 (C p6 (S p363)))) (by decide +kernel)
  have p494 := L 51435073 5 26 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p16 (S p493)))))))))) (by decide +kernel)
  have p495 := L 1748792483 2 31 (C p0 (C p6 (S p494))) (by decide +kernel)
  have p496 := L 1954819040514177217 5 61 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p492 (S p495))))))))) (by decide +kernel)
  have p497 := L 2337703011001120642326330544678981620623 5 131 (C p0 (C p21 (C p482 (C p483 (C p491 (S p496)))))) (by decide +kernel)
  have p498 := L 7823181582635171701796457682383510274373089106379195118647659 2 203 (C p0 (C p472 (C p481 (S p497)))) (by decide +kernel)
  have p499 : Nat.Prime 601 := by norm_num
  have p500 := L 57697 5 16 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p499))))))) (by decide +kernel)
  have p501 := L 123007 3 17 (C p0 (C p1 (C p16 (C p29 (S p17))))) (by decide +kernel)
  have p502 := L 11299 3 14 (C p0 (C p1 (C p21 (S p482)))) (by decide +kernel)
  have p503 := L 57670097 3 26 (C p0 (C p0 (C p0 (C p0 (C p38 (C p40 (S p502))))))) (by decide +kernel)
  have p504 := L 818584913788026527 5 60 (C p0 (C p500 (C p501 (S p503)))) (by decide +kernel)
  have p505 := L 2267 2 12 (C p0 (C p38 (S p54))) (by decide +kernel)
  have p506 := L 3329 3 12 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p16))))))))) (by decide +kernel)
  have p507 := L 6659 2 13 (C p0 (S p506)) (by decide +kernel)
  have p508 := L 1358437 2 21 (C p0 (C p0 (C p1 (C p6 (S p507))))) (by decide +kernel)
  have p509 := L 32869 6 16 (C p0 (C p0 (C p1 (C p1 (C p38 (S p17)))))) (by decide +kernel)
  have p510 := L 390878149 2 29 (C p0 (C p0 (C p1 (C p364 (S p509))))) (by decide +kernel)
  have p511 := L 2333 2 12 (C p0 (C p0 (C p38 (S p11)))) (by decide +kernel)
  have p512 := L 20029 2 15 (C p0 (C p0 (C p1 (S p456)))) (by decide +kernel)
  have p513 := L 41729 3 16 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p78))))))))) (by decide +kernel)
  have p514 := L 139861 6 18 (C p0 (C p0 (C p1 (C p1 (C p1 (C p12 (C p21 (S p58)))))))) (by decide +kernel)
  have p515 := L 99242530165693713251899 3 77 (C p0 (C p1 (C p1 (C p1 (C p89 (C p139 (C p511 (C p512 (C p513 (S p514)))))))))) (by decide +kernel)
  have p516 := L 2389242540850089028723499101379575805754581 2 141 (C p0 (C p0 (C p12 (C p505 (C p508 (C p510 (S p515))))))) (by decide +kernel)
  have p517 := L 7823191597281822300986525191616641924313146472713848319080749 2 203 (C p0 (C p0 (C p504 (S p516)))) (by decide +kernel)
  have p518 := L 48371 2 16 (C p0 (C p12 (C p21 (S p241)))) (by decide +kernel)
  have p519 := L 3192487 6 22 (C p0 (C p1 (C p38 (S p518)))) (by decide +kernel)
  have p520 := L 9133 6 14 (C p0 (C p0 (C p1 (S p52)))) (by decide +kernel)
  have p521 := L 668430205181 2 40 (C p0 (C p0 (C p12 (C p40 (C p25 (C p448 (S p520))))))) (by decide +kernel)
  have p522 : Nat.Prime 599 := by norm_num
  have p523 := L 5895359 7 23 (C p0 (C p21 (C p29 (C p58 (S p522))))) (by decide +kernel)
  have p524 := L 577745183 5 30 (C p0 (C p21 (C p21 (S p523)))) (by decide +kernel)
  have p525 := L 6932942197 6 33 (C p0 (C p0 (C p1 (S p524)))) (by decide +kernel)
  have p526 := L 4297 5 13 (C p0 (C p0 (C p0 (C p1 (S p367))))) (by decide +kernel)
  have p527 := L 30422761 11 25 (C p0 (C p0 (C p0 (C p1 (C p12 (C p207 (S p526))))))) (by decide +kernel)
  have p528 : Nat.Prime 569 := by norm_num
  have p529 := L 8537 3 14 (C p0 (C p0 (C p0 (C p38 (S p66))))) (by decide +kernel)
  have p530 : Nat.Prime 353 := by norm_num
  have p531 := L 1747 2 11 (C p0 (C p1 (C p1 (S p66)))) (by decide +kernel)
  have p532 := L 59399 7 16 (C p0 (C p6 (S p531))) (by decide +kernel)
  have p533 := L 18294893 2 25 (C p0 (C p0 (C p21 (C p38 (S p532))))) (by decide +kernel)
  have p534 := L 253557813404999 11 48 (C p0 (C p45 (C p139 (C p530 (S p533))))) (by decide +kernel)
  have p535 := L 17243387240504503504259 2 74 (C p0 (C p21 (C p528 (C p529 (S p534))))) (by decide +kernel)
  have p536 := L 22032840851629357240416829642159 3 105 (C p0 (C p1 (C p21 (C p527 (S p535))))) (by decide +kernel)
  have p537 := L 1833028944720559044192879745141014495399877 5 141 (C p0 (C p0 (C p1 (C p525 (S p536))))) (by decide +kernel)
  have p538 := L 7823201611928472900176592700849773574253203839048501519513839 151 203 (C p0 (C p519 (C p521 (S p537)))) (by decide +kernel)
  have p539 := L 1321 13 11 (C p0 (C p0 (C p0 (C p1 (C p12 (S p38)))))) (by decide +kernel)
  have p540 := L 7927 3 13 (C p0 (C p1 (S p539))) (by decide +kernel)
  have p541 := L 2007671291 10 31 (C p0 (C p12 (C p29 (C p43 (C p140 (S p540)))))) (by decide +kernel)
  have p542 := L 926467 2 20 (C p0 (C p1 (C p6 (C p43 (S p139))))) (by decide +kernel)
  have p543 := L 67651 11 17 (C p0 (C p1 (C p12 (C p12 (C p38 (S p10)))))) (by decide +kernel)
  have p544 := L 3247249 13 22 (C p0 (C p0 (C p0 (C p0 (C p1 (S p543)))))) (by decide +kernel)
  have p545 := L 33092713 10 25 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p1 (C p40 (S p24)))))))))) (by decide +kernel)
  have p546 := L 398233609945512179117 2 69 (C p0 (C p0 (C p542 (C p544 (S p545))))) (by decide +kernel)
  have p547 := L 2713 5 12 (C p0 (C p0 (C p0 (C p1 (S p158))))) (by decide +kernel)
  have p548 := L 10853 2 14 (C p0 (C p0 (S p547))) (by decide +kernel)
  have p549 := L 1987 2 11 (C p0 (C p1 (S p28))) (by decide +kernel)
  have p550 := L 11923 5 14 (C p0 (C p1 (S p549))) (by decide +kernel)
  have p551 := L 56936140361 3 36 (C p0 (C p0 (C p0 (C p12 (C p38 (C p548 (S p550))))))) (by decide +kernel)
  have p552 := L 7309 6 13 (C p0 (C p0 (C p1 (C p1 (C p21 (S p40)))))) (by decide +kernel)
  have p553 : Nat.Prime 809 := by norm_num
  have p554 := L 1247479 3 21 (C p0 (C p1 (C p25 (S p553)))) (by decide +kernel)
  have p555 := L 4087155791170861 6 52 (C p0 (C p0 (C p1 (C p12 (C p43 (C p161 (C p552 (S p554)))))))) (by decide +kernel)
  have p556 := L 611553669611277768815992317589 2 99 (C p0 (C p0 (C p1 (C p1 (C p5 (C p551 (S p555))))))) (by decide +kernel)
  have p557 := L 7823211626575123499366660210082905224193261205383154719946929 3 203 (C p0 (C p0 (C p0 (C p0 (C p541 (C p546 (S p556))))))) (by decide +kernel)
  have r34 := row 34 781173 base34 (by decide +kernel) p471 p498 p517 p538 p557
  have p558 : Nat.Prime 659 := by norm_num
  have p559 := L 5273 3 13 (C p0 (C p0 (C p0 (S p558)))) (by decide +kernel)
  have p560 := L 5938909 2 23 (C p0 (C p0 (C p1 (C p558 (S p193))))) (by decide +kernel)
  have p561 := L 751580811769 11 40 (C p0 (C p0 (C p0 (C p1 (C p559 (S p560)))))) (by decide +kernel)
  have p562 := L 10133 2 14 (C p0 (C p0 (C p6 (S p488)))) (by decide +kernel)
  have p563 := L 567449 3 20 (C p0 (C p0 (C p0 (C p21 (S p562))))) (by decide +kernel)
  have p564 := L 4271 7 13 (C p0 (C p12 (C p21 (S p68)))) (by decide +kernel)
  have p565 := L 8543 5 14 (C p0 (S p564)) (by decide +kernel)
  have p566 := L 5689639 7 23 (C p0 (C p1 (C p1 (C p58 (S p565))))) (by decide +kernel)
  have p567 := L 56896391 13 26 (C p0 (C p12 (S p566))) (by decide +kernel)
  have p568 := L 129143200706237 2 47 (C p0 (C p0 (C p563 (S p567)))) (by decide +kernel)
  have p569 := L 2473 5 12 (C p0 (C p0 (C p0 (C p1 (S p54))))) (by decide +kernel)
  have p570 := L 4342589 2 23 (C p0 (C p0 (C p168 (S p569)))) (by decide +kernel)
  have p571 := L 95450106221 2 37 (C p0 (C p0 (C p12 (C p21 (C p227 (S p570)))))) (by decide +kernel)
  have p572 := L 4889 3 13 (C p0 (C p0 (C p0 (C p16 (S p120))))) (by decide +kernel)
  have p573 := L 199471201 7 28 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p12 (C p12 (C p6 (S p572)))))))))) (by decide +kernel)
  have p574 : Nat.Prime 617 := by norm_num
  have p575 := L 24821 2 15 (C p0 (C p0 (C p12 (C p6 (S p5))))) (by decide +kernel)
  have p576 : Nat.Prime 877 := by norm_num
  have p577 := L 382373 2 19 (C p0 (C p0 (C p131 (S p576)))) (by decide +kernel)
  have p578 := L 35135238622567 3 45 (C p0 (C p1 (C p574 (C p575 (S p577))))) (by decide +kernel)
  have p579 := L 406491158236971461192087 5 79 (C p0 (C p40 (C p573 (S p578)))) (by decide +kernel)
  have p580 := L 2560775199286672173968598706688432983 3 121 (C p0 (C p1 (C p38 (C p571 (S p579))))) (by decide +kernel)
  have p581 := L 497105628391911512684413862896201293575942088228711649660787399 157 209 (C p0 (C p561 (C p568 (S p580)))) (by decide +kernel)
  have p582 : Nat.Prime 853 := by norm_num
  have p583 := L 1061 2 11 (C p0 (C p0 (C p12 (S p11)))) (by decide +kernel)
  have p584 := L 11701 6 14 (C p0 (C p0 (C p1 (C p1 (C p12 (C p12 (S p16))))))) (by decide +kernel)
  have p585 := L 1021 10 10 (C p0 (C p0 (C p1 (C p12 (S p6))))) (by decide +kernel)
  have p586 := L 12253 2 14 (C p0 (C p0 (C p1 (S p585)))) (by decide +kernel)
  have p587 := L 441109 2 19 (C p0 (C p0 (C p1 (C p1 (S p586))))) (by decide +kernel)
  have p588 := L 1031 14 11 (C p0 (C p12 (S p54))) (by decide +kernel)
  have p589 := L 17041 7 15 (C p0 (C p0 (C p0 (C p0 (C p1 (C p12 (S p117))))))) (by decide +kernel)
  have p590 := L 56327082827 2 36 (C p0 (C p21 (C p57 (C p588 (S p589))))) (by decide +kernel)
  have p591 := L 49692766357470287 5 56 (C p0 (C p587 (S p590))) (by decide +kernel)
  have p592 := L 16792666319341026317168398541 2 94 (C p0 (C p0 (C p12 (C p583 (C p146 (C p584 (S p591))))))) (by decide +kernel)
  have p593 := L 2749 6 12 (C p0 (C p0 (C p1 (S p57)))) (by decide +kernel)
  have p594 := L 175937 3 18 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p593))))))) (by decide +kernel)
  have p595 := L 27446173 2 25 (C p0 (C p0 (C p1 (C p16 (S p594))))) (by decide +kernel)
  have p596 := L 4793 3 13 (C p0 (C p0 (C p0 (S p522)))) (by decide +kernel)
  have p597 := L 104075203 5 27 (C p0 (C p1 (C p21 (C p38 (C p120 (S p596)))))) (by decide +kernel)
  have p598 := L 99245055626387846537 3 67 (C p0 (C p0 (C p0 (C p140 (C p363 (C p595 (S p597))))))) (by decide +kernel)
  have p599 := L 104802778741465565943073 5 77 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p38 (S p598)))))))) (by decide +kernel)
  have p600 := L 468468420974351079765536311 3 89 (C p0 (C p1 (C p12 (C p488 (S p599))))) (by decide +kernel)
  have p601 := L 2169008789111245499314433119931 2 101 (C p0 (C p12 (C p22 (S p600)))) (by decide +kernel)
  have p602 := L 497107120574262451963733921771937909417010635812574976525317809 3 209 (C p0 (C p0 (C p0 (C p0 (C p582 (C p592 (S p601))))))) (by decide +kernel)
  have p603 := L 1621 2 11 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (S p12))))))) (by decide +kernel)
  have p604 : Nat.Prime 941 := by norm_num
  have p605 := L 7529 3 13 (C p0 (C p0 (C p0 (S p604)))) (by decide +kernel)
  have p606 := L 266111 17 19 (C p0 (C p12 (C p16 (C p89 (S p13))))) (by decide +kernel)
  have p607 := L 111540866621473657 5 57 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p11 (C p603 (C p605 (S p606))))))))))) (by decide +kernel)
  have p608 := L 3221 10 12 (C p0 (C p0 (C p12 (C p21 (S p89))))) (by decide +kernel)
  have p609 := L 503231 11 19 (C p0 (C p12 (C p21 (C p21 (C p16 (S p199)))))) (by decide +kernel)
  have p610 := L 1597 11 11 (C p0 (C p0 (C p1 (C p21 (S p29))))) (by decide +kernel)
  have p611 := L 18375083 2 25 (C p0 (C p38 (C p384 (S p610)))) (by decide +kernel)
  have p612 := L 129263868932760411221 2 67 (C p0 (C p0 (C p12 (C p21 (C p43 (C p608 (C p609 (S p611)))))))) (by decide +kernel)
  have p613 := L 2326749640789687401979 2 71 (C p0 (C p1 (C p1 (S p612)))) (by decide +kernel)
  have p614 := L 567607 5 20 (C p0 (C p1 (C p16 (C p29 (S p267))))) (by decide +kernel)
  have p615 := L 5909411 2 23 (C p0 (C p12 (C p16 (C p37 (S p201))))) (by decide +kernel)
  have p616 : Nat.Prime 521 := by norm_num
  have p617 := L 5840411 2 23 (C p0 (C p12 (C p29 (C p207 (S p616))))) (by decide +kernel)
  have p618 := L 210254797 2 28 (C p0 (C p0 (C p1 (C p1 (S p617))))) (by decide +kernel)
  have p619 := L 957717938477569308807503 5 80 (C p0 (C p21 (C p66 (C p614 (C p615 (S p618)))))) (by decide +kernel)
  have p620 := L 497108612756613391243053980647674525258079183396438303389848219 2 209 (C p0 (C p607 (C p613 (S p619)))) (by decide +kernel)
  have p621 := L 3709 2 12 (C p0 (C p0 (C p1 (C p1 (S p54))))) (by decide +kernel)
  have p622 : Nat.Prime 389 := by norm_num
  have p623 := L 12119 7 14 (C p0 (C p5 (S p17))) (by decide +kernel)
  have p624 := L 24239 13 15 (C p0 (S p623)) (by decide +kernel)
  have p625 := L 48479 7 16 (C p0 (S p624)) (by decide +kernel)
  have p626 := L 96959 7 17 (C p0 (S p625)) (by decide +kernel)
  have p627 := L 3673 5 12 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (S p6))))))) (by decide +kernel)
  have p628 := L 22039 6 15 (C p0 (C p1 (S p627))) (by decide +kernel)
  have p629 := L 220391 13 18 (C p0 (C p12 (S p628))) (by decide +kernel)
  have p630 : Nat.Prime 433 := by norm_num
  have p631 := L 107123053 2 27 (C p0 (C p0 (C p1 (C p6 (C p6 (C p6 (C p89 (S p199)))))))) (by decide +kernel)
  have p632 := L 1577065586267 2 41 (C p0 (C p6 (C p630 (S p631)))) (by decide +kernel)
  have p633 := L 34608698407424373500767612081 7 95 (C p0 (C p0 (C p0 (C p0 (C p1 (C p12 (C p38 (C p622 (C p626 (C p629 (S p632))))))))))) (by decide +kernel)
  have p634 : Nat.Prime 271 := by norm_num
  have p635 := L 56369 3 16 (C p0 (C p0 (C p0 (C p0 (C p16 (S p634)))))) (by decide +kernel)
  have p636 := L 9244517 2 24 (C p0 (C p0 (C p10 (S p635)))) (by decide +kernel)
  have p637 := L 27407 5 15 (C p0 (C p117 (S p134))) (by decide +kernel)
  have p638 := L 560417404163 5 40 (C p0 (C p21 (C p38 (C p89 (C p89 (C p159 (S p637))))))) (by decide +kernel)
  have p639 := L 20175026549869 6 45 (C p0 (C p0 (C p1 (C p1 (S p638))))) (by decide +kernel)
  have p640 := L 704390876962126267 3 60 (C p0 (C p1 (C p38 (C p89 (C p89 (S p639)))))) (by decide +kernel)
  have p641 := L 80680625080976716583393403211 7 97 (C p0 (C p1 (C p12 (C p21 (C p207 (C p636 (S p640))))))) (by decide +kernel)
  have p642 := L 968167500971720599000720838533 5 100 (C p0 (C p0 (C p1 (S p641)))) (by decide +kernel)
  have p643 := L 497110104938964330522374039523411141099147730980301630254378629 2 209 (C p0 (C p0 (C p621 (C p633 (S p642))))) (by decide +kernel)
  have p644 := L 46439 7 16 (C p0 (C p21 (C p43 (S p69)))) (by decide +kernel)
  have p645 := L 607951 3 20 (C p0 (C p1 (C p1 (C p12 (C p12 (C p21 (S p134))))))) (by decide +kernel)
  have p646 := L 338791637869 6 39 (C p0 (C p0 (C p1 (C p644 (S p645))))) (by decide +kernel)
  have p647 := L 4065499654429 6 42 (C p0 (C p0 (C p1 (S p646)))) (by decide +kernel)
  have p648 := L 2131 2 12 (C p0 (C p1 (C p12 (S p117)))) (by decide +kernel)
  have p649 := L 96731 2 17 (C p0 (C p12 (C p6 (S p528)))) (by decide +kernel)
  have p650 := L 1237 2 11 (C p0 (C p0 (C p1 (S p54)))) (by decide +kernel)
  have p651 : Nat.Prime 223 := by norm_num
  have p652 := L 27653 2 15 (C p0 (C p0 (C p43 (S p651)))) (by decide +kernel)
  have p653 := L 4866929 3 23 (C p0 (C p0 (C p0 (C p0 (C p38 (S p652)))))) (by decide +kernel)
  have p654 := L 387231560247361 17 49 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p12 (C p45 (C p650 (S p653))))))))))) (by decide +kernel)
  have p655 := L 159642995783373226509443 2 78 (C p0 (C p648 (C p649 (S p654)))) (by decide +kernel)
  have p656 := L 10067 2 14 (C p0 (C p21 (S p383))) (by decide +kernel)
  have p657 := L 98947 3 17 (C p0 (C p1 (C p1 (C p89 (S p290))))) (by decide +kernel)
  have p658 := L 5738927 5 23 (C p0 (C p40 (S p657))) (by decide +kernel)
  have p659 := L 9096968311219 2 44 (C p0 (C p1 (C p1 (C p17 (C p583 (S p658)))))) (by decide +kernel)
  have p660 := L 29994196188370906824307 3 75 (C p0 (C p1 (C p16 (C p16 (C p6 (C p29 (C p656 (S p659)))))))) (by decide +kernel)
  have p661 := L 382965896933119738332751777 5 89 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p21 (C p29 (S p660))))))))) (by decide +kernel)
  have p662 := L 497111597121315269801694098399147756940216278564164957118909039 151 209 (C p0 (C p647 (C p655 (S p661)))) (by decide +kernel)
  have r35 := row 35 333140 base35 (by decide +kernel) p581 p602 p620 p643 p662
  intro n hn hu
  interval_cases n
  · exact r30
  · exact r31
  · exact r32
  · exact r33
  · exact r34
  · exact r35

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
private theorem block40 : ∀ n : ℕ, 36 ≤ n → n ≤ 40 →
    ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (OMA.S_oeis_a277691.primorial n : ℤ) - 1 + (i : ℤ) * (OMA.S_oeis_a277691.primorial n : ℤ))) := by
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 3 := by norm_num
  have p2 : Nat.Prime 11 := by norm_num
  have p3 : Nat.Prime 337 := by norm_num
  have p4 := L 6067 2 13 (C p0 (C p1 (C p1 (S p3)))) (by decide +kernel)
  have p5 : Nat.Prime 5 := by norm_num
  have p6 : Nat.Prime 17 := by norm_num
  have p7 := L 1021 10 10 (C p0 (C p0 (C p1 (C p5 (S p6))))) (by decide +kernel)
  have p8 := L 220537 5 18 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (S p7))))))) (by decide +kernel)
  have p9 : Nat.Prime 7 := by norm_num
  have p10 : Nat.Prime 13 := by norm_num
  have p11 : Nat.Prime 271 := by norm_num
  have p12 := L 2711 7 12 (C p0 (C p5 (S p11))) (by decide +kernel)
  have p13 := L 493403 2 19 (C p0 (C p9 (C p10 (S p12)))) (by decide +kernel)
  have p14 : Nat.Prime 191 := by norm_num
  have p15 : Nat.Prime 293 := by norm_num
  have p16 := L 32794319 17 25 (C p0 (C p14 (C p15 (S p15)))) (by decide +kernel)
  have p17 := L 10100650253 2 34 (C p0 (C p0 (C p9 (C p2 (S p16))))) (by decide +kernel)
  have p18 : Nat.Prime 521 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p20 : Nat.Prime 211 := by norm_num
  have p21 := L 10891 2 14 (C p0 (C p1 (C p1 (C p5 (C p2 (S p2)))))) (by decide +kernel)
  have p22 := L 1746480761 6 31 (C p0 (C p0 (C p0 (C p5 (C p19 (C p20 (S p21))))))) (by decide +kernel)
  have p23 := L 5459498858887 3 43 (C p0 (C p1 (C p18 (S p22)))) (by decide +kernel)
  have p24 : Nat.Prime 653 := by norm_num
  have p25 : Nat.Prime 823 := by norm_num
  have p26 : Nat.Prime 563 := by norm_num
  have p27 : Nat.Prime 29 := by norm_num
  have p28 : Nat.Prime 71 := by norm_num
  have p29 := L 8237 2 14 (C p0 (C p0 (C p27 (S p28)))) (by decide +kernel)
  have p30 : Nat.Prime 367 := by norm_num
  have p31 := L 3671 13 12 (C p0 (C p5 (S p30))) (by decide +kernel)
  have p32 := L 462547 2 19 (C p0 (C p1 (C p1 (C p9 (S p31))))) (by decide +kernel)
  have p33 := L 579158045124391 3 50 (C p0 (C p1 (C p1 (C p1 (C p5 (C p26 (C p29 (S p32)))))))) (by decide +kernel)
  have p34 := L 274522974033285886583179 2 78 (C p0 (C p1 (C p1 (C p9 (C p9 (C p24 (C p25 (S p33)))))))) (by decide +kernel)
  have p35 := L 3517877520110872948893790364507194311088029376201138175756642657 3 212 (C p0 (C p0 (C p0 (C p0 (C p0 (C p2 (C p4 (C p8 (C p13 (C p17 (C p23 (S p34)))))))))))) (by decide +kernel)
  have p36 := L 168858120965321901546901937496345326932225410057654632436318847537 5 217 (C p0 (C p0 (C p0 (C p0 (C p1 (S p35)))))) (by decide +kernel)
  have p37 := L 675432483861287606187607749985381307728901640230618529745275390149 2 219 (C p0 (C p0 (S p36))) (by decide +kernel)
  have p38 : Nat.Prime 179 := by norm_num
  have p39 := L 1433 3 11 (C p0 (C p0 (C p0 (S p38)))) (by decide +kernel)
  have p40 := L 535943 10 20 (C p0 (C p2 (C p6 (S p39)))) (by decide +kernel)
  have p41 : Nat.Prime 929 := by norm_num
  have p42 := L 568549 2 20 (C p0 (C p0 (C p1 (C p1 (C p6 (S p41)))))) (by decide +kernel)
  have p43 := L 12508079 11 24 (C p0 (C p2 (S p42))) (by decide +kernel)
  have p44 : Nat.Prime 43 := by norm_num
  have p45 : Nat.Prime 241 := by norm_num
  have p46 : Nat.Prime 73 := by norm_num
  have p47 := L 1483 2 11 (C p0 (C p1 (C p10 (S p19)))) (by decide +kernel)
  have p48 : Nat.Prime 83 := by norm_num
  have p49 := L 12451 3 14 (C p0 (C p1 (C p5 (C p5 (S p48))))) (by decide +kernel)
  have p50 := L 72788371687 3 37 (C p0 (C p1 (C p1 (C p1 (C p46 (C p47 (S p49))))))) (by decide +kernel)
  have p51 := L 291153486749 2 39 (C p0 (C p0 (S p50))) (by decide +kernel)
  have p52 : Nat.Prime 787 := by norm_num
  have p53 := L 1447 3 11 (C p0 (C p1 (S p45))) (by decide +kernel)
  have p54 : Nat.Prime 53 := by norm_num
  have p55 := L 10601 3 14 (C p0 (C p0 (C p0 (C p5 (C p5 (S p54)))))) (by decide +kernel)
  have p56 : Nat.Prime 23 := by norm_num
  have p57 := L 2531 2 12 (C p0 (C p5 (C p2 (S p56)))) (by decide +kernel)
  have p58 := L 20249 3 15 (C p0 (C p0 (C p0 (S p57)))) (by decide +kernel)
  have p59 := L 5151831577 10 33 (C p0 (C p0 (C p0 (C p1 (C p55 (S p58)))))) (by decide +kernel)
  have p60 := L 4731119 7 23 (C p0 (C p9 (C p27 (C p44 (S p11))))) (by decide +kernel)
  have p61 : Nat.Prime 317 := by norm_num
  have p62 : Nat.Prime 887 := by norm_num
  have p63 : Nat.Prime 907 := by norm_num
  have p64 := L 14481163 2 24 (C p0 (C p1 (C p1 (C p62 (S p63))))) (by decide +kernel)
  have p65 := L 9181057343 5 34 (C p0 (C p61 (S p64))) (by decide +kernel)
  have p66 := L 10164181911520295179 2 64 (C p0 (C p1 (C p1 (C p10 (C p60 (S p65)))))) (by decide +kernel)
  have p67 := L 596317218021244649892876821581402871 19 119 (C p0 (C p5 (C p52 (C p53 (C p59 (S p66)))))) (by decide +kernel)
  have p68 := L 50378226451557806705891512171493616823449777115156157 2 176 (C p0 (C p0 (C p9 (C p44 (C p45 (C p51 (S p67))))))) (by decide +kernel)
  have p69 := L 675432709180822598018785078875617536720902990915781892101819482059 2 219 (C p0 (C p40 (C p43 (S p68)))) (by decide +kernel)
  have p70 : Nat.Prime 41 := by norm_num
  have p71 : Nat.Prime 47 := by norm_num
  have p72 := L 2539 2 12 (C p0 (C p1 (C p1 (C p1 (S p71))))) (by decide +kernel)
  have p73 := L 3041 3 12 (C p0 (C p0 (C p0 (C p0 (C p0 (C p5 (S p19))))))) (by decide +kernel)
  have p74 := L 3798780709 2 32 (C p0 (C p0 (C p1 (C p70 (C p72 (S p73)))))) (by decide +kernel)
  have p75 : Nat.Prime 151 := by norm_num
  have p76 := L 1511 11 11 (C p0 (C p5 (S p75))) (by decide +kernel)
  have p77 := L 22921 7 15 (C p0 (C p0 (C p0 (C p1 (C p5 (S p14)))))) (by decide +kernel)
  have p78 := L 2062891 3 21 (C p0 (C p1 (C p1 (C p5 (S p77))))) (by decide +kernel)
  have p79 := L 6234056603 2 33 (C p0 (C p76 (S p78))) (by decide +kernel)
  have p80 : Nat.Prime 37 := by norm_num
  have p81 : Nat.Prime 139 := by norm_num
  have p82 := L 30859 2 15 (C p0 (C p1 (C p80 (S p81)))) (by decide +kernel)
  have p83 : Nat.Prime 103 := by norm_num
  have p84 := L 8581 6 14 (C p0 (C p0 (C p1 (C p5 (C p2 (S p10)))))) (by decide +kernel)
  have p85 := L 93687359 29 27 (C p0 (C p54 (C p83 (S p84)))) (by decide +kernel)
  have p86 := L 17346589268287 3 44 (C p0 (C p1 (C p82 (S p85)))) (by decide +kernel)
  have p87 := L 3011 2 12 (C p0 (C p5 (C p9 (S p44)))) (by decide +kernel)
  have p88 : Nat.Prime 163 := by norm_num
  have p89 := L 7669 2 13 (C p0 (C p0 (C p1 (C p1 (C p1 (S p28)))))) (by decide +kernel)
  have p90 := L 30677 2 15 (C p0 (C p0 (S p89))) (by decide +kernel)
  have p91 := L 1060074413 2 30 (C p0 (C p0 (C p54 (C p88 (S p90))))) (by decide +kernel)
  have p92 : Nat.Prime 193 := by norm_num
  have p93 := L 1046447 10 20 (C p0 (C p92 (S p12))) (by decide +kernel)
  have p94 : Nat.Prime 277 := by norm_num
  have p95 := L 1109 2 11 (C p0 (C p0 (S p94))) (by decide +kernel)
  have p96 := L 19963 2 15 (C p0 (C p1 (C p1 (S p95)))) (by decide +kernel)
  have p97 := L 26231383 3 25 (C p0 (C p1 (C p1 (C p46 (S p96))))) (by decide +kernel)
  have p98 := L 891867023 5 30 (C p0 (C p6 (S p97))) (by decide +kernel)
  have p99 := L 14932665129876497 3 54 (C p0 (C p0 (C p0 (C p0 (C p93 (S p98)))))) (by decide +kernel)
  have p100 := L 102762151908652370359400211373877 2 107 (C p0 (C p0 (C p9 (C p9 (C p2 (C p87 (C p91 (S p99)))))))) (by decide +kernel)
  have p101 := L 675432934500357589849962407765853765712904341600945254458363573969 3 219 (C p0 (C p0 (C p0 (C p0 (C p74 (C p79 (C p86 (S p100)))))))) (by decide +kernel)
  have p102 : Nat.Prime 131 := by norm_num
  have p103 := L 23581 6 15 (C p0 (C p0 (C p1 (C p1 (C p5 (S p102)))))) (by decide +kernel)
  have p104 := L 235811 2 18 (C p0 (C p5 (S p103))) (by decide +kernel)
  have p105 : Nat.Prime 229 := by norm_num
  have p106 : Nat.Prime 709 := by norm_num
  have p107 : Nat.Prime 31 := by norm_num
  have p108 : Nat.Prime 107 := by norm_num
  have p109 : Nat.Prime 233 := by norm_num
  have p110 := L 8243 2 14 (C p0 (C p10 (S p61))) (by decide +kernel)
  have p111 := L 12741386447 5 34 (C p0 (C p107 (C p108 (C p109 (S p110))))) (by decide +kernel)
  have p112 := L 126471001872923 2 47 (C p0 (C p9 (C p106 (S p111)))) (by decide +kernel)
  have p113 : Nat.Prime 769 := by norm_num
  have p114 : Nat.Prime 61 := by norm_num
  have p115 := L 1498649 3 21 (C p0 (C p0 (C p0 (C p80 (C p114 (S p48)))))) (by decide +kernel)
  have p116 := L 5503 3 13 (C p0 (C p1 (C p9 (S p102)))) (by decide +kernel)
  have p117 := L 121067 2 17 (C p0 (C p2 (S p116))) (by decide +kernel)
  have p118 := L 968537 3 20 (C p0 (C p0 (C p0 (S p117)))) (by decide +kernel)
  have p119 := L 25181963 2 25 (C p0 (C p10 (S p118))) (by decide +kernel)
  have p120 : Nat.Prime 349 := by norm_num
  have p121 := L 13009 7 14 (C p0 (C p0 (C p0 (C p0 (C p1 (S p11)))))) (by decide +kernel)
  have p122 := L 520361 3 19 (C p0 (C p0 (C p0 (C p5 (S p121))))) (by decide +kernel)
  have p123 : Nat.Prime 101 := by norm_num
  have p124 : Nat.Prime 839 := by norm_num
  have p125 := L 39041 3 16 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p5 (S p114))))))))) (by decide +kernel)
  have p126 := L 39699543589 2 36 (C p0 (C p0 (C p1 (C p123 (C p124 (S p125)))))) (by decide +kernel)
  have p127 := L 43258049257973727127 3 66 (C p0 (C p1 (C p120 (C p122 (S p126))))) (by decide +kernel)
  have p128 := L 28322387492528268138589467827 2 95 (C p0 (C p10 (C p119 (S p127)))) (by decide +kernel)
  have p129 := L 47916179581413530748779200231650898968917 2 136 (C p0 (C p0 (C p30 (C p113 (C p115 (S p128)))))) (by decide +kernel)
  have p130 := L 1432149390443814287037372592152380496891378460474932502756249 7 200 (C p0 (C p0 (C p0 (C p1 (C p44 (C p105 (C p112 (S p129)))))))) (by decide +kernel)
  have p131 := L 675433159819892581681139736656089994704905692286108616814907665879 157 219 (C p0 (C p104 (S p130))) (by decide +kernel)
  have p132 : Nat.Prime 449 := by norm_num
  have p133 := L 3527 5 12 (C p0 (C p70 (S p44))) (by decide +kernel)
  have p134 := L 1033 5 11 (C p0 (C p0 (C p0 (C p1 (S p44))))) (by decide +kernel)
  have p135 := L 4133 2 13 (C p0 (C p0 (S p134))) (by decide +kernel)
  have p136 := L 6841 22 13 (C p0 (C p0 (C p0 (C p1 (C p1 (C p5 (S p19))))))) (by decide +kernel)
  have p137 := L 17152163279333 2 44 (C p0 (C p0 (C p44 (C p133 (C p135 (S p136)))))) (by decide +kernel)
  have p138 : Nat.Prime 397 := by norm_num
  have p139 := L 2383 5 12 (C p0 (C p1 (S p138))) (by decide +kernel)
  have p140 := L 16067 2 14 (C p0 (C p27 (S p94))) (by decide +kernel)
  have p141 : Nat.Prime 659 := by norm_num
  have p142 := L 118621 10 17 (C p0 (C p0 (C p1 (C p1 (C p5 (S p141)))))) (by decide +kernel)
  have p143 := L 1873 10 11 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (S p10))))))) (by decide +kernel)
  have p144 := L 1259 2 11 (C p0 (C p6 (S p80))) (by decide +kernel)
  have p145 := L 1339577 3 21 (C p0 (C p0 (C p0 (C p9 (C p19 (S p144)))))) (by decide +kernel)
  have p146 := L 5018055443 2 33 (C p0 (C p143 (S p145))) (by decide +kernel)
  have p147 : Nat.Prime 827 := by norm_num
  have p148 : Nat.Prime 173 := by norm_num
  have p149 := L 1039 3 11 (C p0 (C p1 (S p148))) (by decide +kernel)
  have p150 := L 27478910941 2 35 (C p0 (C p0 (C p1 (C p5 (C p10 (C p70 (C p147 (S p149)))))))) (by decide +kernel)
  have p151 := L 35533 2 16 (C p0 (C p0 (C p1 (C p1 (C p1 (C p9 (S p71))))))) (by decide +kernel)
  have p152 : Nat.Prime 479 := by norm_num
  have p153 := L 3238999 6 22 (C p0 (C p1 (C p9 (C p9 (C p56 (S p152)))))) (by decide +kernel)
  have p154 := L 1167026303875381 7 51 (C p0 (C p0 (C p1 (C p5 (C p10 (C p10 (C p151 (S p153)))))))) (by decide +kernel)
  have p155 := L 21925892900030799633443084502370775821298872357291 2 164 (C p0 (C p1 (C p5 (C p139 (C p140 (C p142 (C p146 (C p150 (S p154))))))))) (by decide +kernel)
  have p156 := L 675433385139427573512317065546326223696907042971271979171451757789 2 219 (C p0 (C p0 (C p132 (C p137 (S p155))))) (by decide +kernel)
  have r36 := row 36 2997665 base36 (by decide +kernel) p37 p69 p101 p131 p156
  have p157 : Nat.Prime 353 := by norm_num
  have p158 : Nat.Prime 421 := by norm_num
  have p159 := L 37049 6 16 (C p0 (C p0 (C p0 (C p2 (S p158))))) (by decide +kernel)
  have p160 := L 74099 2 17 (C p0 (S p159)) (by decide +kernel)
  have p161 := L 156941683 13 28 (C p0 (C p1 (C p157 (S p160)))) (by decide +kernel)
  have p162 := L 6763 2 13 (C p0 (C p1 (C p9 (C p9 (S p56))))) (by decide +kernel)
  have p163 := L 311099 2 19 (C p0 (C p56 (S p162))) (by decide +kernel)
  have p164 := L 3089835269 2 32 (C p0 (C p0 (C p10 (C p14 (S p163))))) (by decide +kernel)
  have p165 : Nat.Prime 773 := by norm_num
  have p166 : Nat.Prime 79 := by norm_num
  have p167 := L 1423 3 11 (C p0 (C p1 (C p1 (S p166)))) (by decide +kernel)
  have p168 := L 69727001 3 27 (C p0 (C p0 (C p0 (C p5 (C p5 (C p5 (C p9 (C p9 (S p167))))))))) (by decide +kernel)
  have p169 := L 215595887093 2 38 (C p0 (C p0 (C p165 (S p168)))) (by decide +kernel)
  have p170 := L 2113 5 12 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p2)))))))) (by decide +kernel)
  have p171 := L 124489 11 17 (C p0 (C p0 (C p0 (C p1 (C p1 (C p9 (C p10 (S p19)))))))) (by decide +kernel)
  have p172 := L 2131 2 12 (C p0 (C p1 (C p5 (S p28)))) (by decide +kernel)
  have p173 := L 460297 7 19 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (S p172))))))) (by decide +kernel)
  have p174 := L 173071673 3 28 (C p0 (C p0 (C p0 (C p71 (S p173))))) (by decide +kernel)
  have p175 := L 91051365407409923 2 57 (C p0 (C p170 (C p171 (S p174)))) (by decide +kernel)
  have p176 : Nat.Prime 541 := by norm_num
  have p177 := L 1171 2 11 (C p0 (C p1 (C p1 (C p5 (S p10))))) (by decide +kernel)
  have p178 : Nat.Prime 157 := by norm_num
  have p179 := L 1571 2 11 (C p0 (C p5 (S p178))) (by decide +kernel)
  have p180 := L 5024059 2 23 (C p0 (C p1 (C p10 (C p70 (S p179))))) (by decide +kernel)
  have p181 := L 542598373 5 30 (C p0 (C p0 (C p1 (C p1 (C p1 (S p180)))))) (by decide +kernel)
  have p182 := L 36699274931964406693 5 65 (C p0 (C p0 (C p1 (C p9 (C p107 (C p70 (C p176 (C p177 (S p181))))))))) (by decide +kernel)
  have p183 := L 80196458208414963240005642748859551337 5 126 (C p0 (C p0 (C p0 (C p1 (C p175 (S p182)))))) (by decide +kernel)
  have p184 := L 33537391693226877266169898351965563148496967795161445205357215823629 2 225 (C p0 (C p0 (C p161 (C p164 (C p169 (S p183)))))) (by decide +kernel)
  have p185 : Nat.Prime 599 := by norm_num
  have p186 : Nat.Prime 67 := by norm_num
  have p187 : Nat.Prime 197 := by norm_num
  have p188 := L 26399 7 15 (C p0 (C p186 (S p187))) (by decide +kernel)
  have p189 := L 2729 3 12 (C p0 (C p0 (C p0 (C p2 (S p107))))) (by decide +kernel)
  have p190 := L 229237 6 18 (C p0 (C p0 (C p1 (C p9 (S p189))))) (by decide +kernel)
  have p191 := L 36249249102371 2 46 (C p0 (C p5 (C p185 (C p188 (S p190))))) (by decide +kernel)
  have p192 : Nat.Prime 809 := by norm_num
  have p193 : Nat.Prime 251 := by norm_num
  have p194 := L 5075221 2 23 (C p0 (C p0 (C p1 (C p5 (C p193 (S p3)))))) (by decide +kernel)
  have p195 := L 30451327 6 25 (C p0 (C p1 (S p194))) (by decide +kernel)
  have p196 := L 2314300853 2 32 (C p0 (C p0 (C p19 (S p195)))) (by decide +kernel)
  have p197 := L 357015560916222823 5 59 (C p0 (C p1 (C p114 (C p18 (C p192 (S p196)))))) (by decide +kernel)
  have p198 : Nat.Prime 137 := by norm_num
  have p199 := L 6451 3 13 (C p0 (C p1 (C p5 (C p5 (S p44))))) (by decide +kernel)
  have p200 := L 103217 3 17 (C p0 (C p0 (C p0 (C p0 (S p199))))) (by decide +kernel)
  have p201 := L 117048079 3 27 (C p0 (C p1 (C p1 (C p1 (C p1 (C p9 (S p200))))))) (by decide +kernel)
  have p202 := L 6133 5 13 (C p0 (C p0 (C p1 (C p9 (S p46))))) (by decide +kernel)
  have p203 := L 1692709 6 21 (C p0 (C p0 (C p1 (C p56 (S p202))))) (by decide +kernel)
  have p204 := L 6770837 2 23 (C p0 (C p0 (S p203))) (by decide +kernel)
  have p205 := L 3087501673 5 32 (C p0 (C p0 (C p0 (C p1 (C p19 (S p204)))))) (by decide +kernel)
  have p206 := L 10487 5 14 (C p0 (C p9 (C p9 (S p108)))) (by decide +kernel)
  have p207 := L 1321 13 11 (C p0 (C p0 (C p0 (C p1 (C p5 (S p2)))))) (by decide +kernel)
  have p208 := L 1807129 31 21 (C p0 (C p0 (C p0 (C p1 (C p1 (C p19 (S p207))))))) (by decide +kernel)
  have p209 := L 126499031 7 27 (C p0 (C p5 (C p9 (S p208)))) (by decide +kernel)
  have p210 := L 363487122638579 2 49 (C p0 (C p198 (C p206 (S p209)))) (by decide +kernel)
  have p211 := L 1295727228632823169216226966595139753 5 120 (C p0 (C p0 (C p0 (C p1 (C p1 (C p198 (C p201 (C p205 (S p210))))))))) (by decide +kernel)
  have p212 := L 33537427068393870983664738987732651100241179852732093095334638253499 2 225 (C p0 (C p191 (C p197 (S p211)))) (by decide +kernel)
  have p213 := L 2053 2 12 (C p0 (C p0 (C p1 (C p1 (C p1 (S p19)))))) (by decide +kernel)
  have p214 := L 3851 2 12 (C p0 (C p5 (C p5 (C p9 (S p2))))) (by decide +kernel)
  have p215 : Nat.Prime 523 := by norm_num
  have p216 := L 100417 5 17 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p215)))))))) (by decide +kernel)
  have p217 := L 1549 2 11 (C p0 (C p0 (C p1 (C p1 (S p44))))) (by decide +kernel)
  have p218 := L 1385964653 2 31 (C p0 (C p0 (C p19 (C p114 (C p92 (S p217)))))) (by decide +kernel)
  have p219 : Nat.Prime 149 := by norm_num
  have p220 : Nat.Prime 59 := by norm_num
  have p221 := L 1889 3 11 (C p0 (C p0 (C p0 (C p0 (C p0 (S p220)))))) (by decide +kernel)
  have p222 : Nat.Prime 613 := by norm_num
  have p223 := L 13487 5 14 (C p0 (C p2 (S p222))) (by decide +kernel)
  have p224 := L 35747 2 16 (C p0 (C p114 (S p15))) (by decide +kernel)
  have p225 := L 542791671726917 2 49 (C p0 (C p0 (C p219 (C p221 (C p223 (S p224)))))) (by decide +kernel)
  have p226 := L 132859 2 18 (C p0 (C p1 (C p1 (C p2 (C p2 (S p114)))))) (by decide +kernel)
  have p227 : Nat.Prime 223 := by norm_num
  have p228 := L 2677 2 12 (C p0 (C p0 (C p1 (S p227)))) (by decide +kernel)
  have p229 := L 1027969 11 20 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p228))))))))) (by decide +kernel)
  have p230 := L 10279691 2 24 (C p0 (C p5 (S p229))) (by decide +kernel)
  have p231 : Nat.Prime 269 := by norm_num
  have p232 := L 4127537 3 22 (C p0 (C p0 (C p0 (C p0 (C p9 (C p198 (S p231))))))) (by decide +kernel)
  have p233 := L 2575583089 11 32 (C p0 (C p0 (C p0 (C p0 (C p1 (C p10 (S p232))))))) (by decide +kernel)
  have p234 := L 10302332357 2 34 (C p0 (C p0 (S p233))) (by decide +kernel)
  have p235 := L 17680504993187206739578626343 5 94 (C p0 (C p1 (C p2 (C p166 (C p45 (C p226 (C p230 (S p234)))))))) (by decide +kernel)
  have p236 := L 33537462443560864701159579623499739051985391910302740985312060683369 3 225 (C p0 (C p0 (C p0 (C p138 (C p213 (C p214 (C p216 (C p218 (C p225 (S p235)))))))))) (by decide +kernel)
  have p237 : Nat.Prime 109 := by norm_num
  have p238 : Nat.Prime 239 := by norm_num
  have p239 := L 781531 2 20 (C p0 (C p1 (C p5 (C p237 (S p238))))) (by decide +kernel)
  have p240 := L 31347208411 2 35 (C p0 (C p1 (C p5 (C p9 (C p14 (S p239)))))) (by decide +kernel)
  have p241 : Nat.Prime 113 := by norm_num
  have p242 := L 615941 2 20 (C p0 (C p0 (C p5 (C p10 (C p56 (S p83)))))) (by decide +kernel)
  have p243 := L 1231883 2 21 (C p0 (S p242)) (by decide +kernel)
  have p244 := L 2463767 5 22 (C p0 (S p243)) (by decide +kernel)
  have p245 : Nat.Prime 919 := by norm_num
  have p246 := L 3087841 17 22 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p5 (C p9 (S p245))))))))) (by decide +kernel)
  have p247 := L 17863 6 15 (C p0 (C p1 (C p10 (S p105)))) (by decide +kernel)
  have p248 := L 71453 2 17 (C p0 (C p0 (S p247))) (by decide +kernel)
  have p249 := L 56590777 7 26 (C p0 (C p0 (C p0 (C p1 (C p1 (C p2 (S p248))))))) (by decide +kernel)
  have p250 : Nat.Prime 457 := by norm_num
  have p251 := L 24271271 13 25 (C p0 (C p5 (C p71 (C p241 (S p250))))) (by decide +kernel)
  have p252 := L 34950630241 11 36 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p5 (S p251))))))))) (by decide +kernel)
  have p253 : Nat.Prime 181 := by norm_num
  have p254 := L 1087 3 11 (C p0 (C p1 (S p253))) (by decide +kernel)
  have p255 := L 1619 2 11 (C p0 (S p192)) (by decide +kernel)
  have p256 := L 553699 2 20 (C p0 (C p1 (C p1 (C p19 (S p255))))) (by decide +kernel)
  have p257 := L 54439215035851 2 46 (C p0 (C p1 (C p1 (C p1 (C p5 (C p5 (C p186 (C p254 (S p256))))))))) (by decide +kernel)
  have p258 := L 48015387661620583 5 56 (C p0 (C p1 (C p1 (C p9 (C p9 (S p257)))))) (by decide +kernel)
  have p259 := L 534935956322019210163065072736738423628200312855497875729 3 189 (C p0 (C p0 (C p0 (C p0 (C p10 (C p6 (C p6 (C p237 (C p241 (C p244 (C p246 (C p249 (C p252 (S p258)))))))))))))) (by decide +kernel)
  have p260 := L 33537497818727858418654420259266827003729603967873388875289483113239 167 225 (C p0 (C p240 (S p259))) (by decide +kernel)
  have p261 := L 1559 19 11 (C p0 (C p19 (S p70))) (by decide +kernel)
  have p262 := L 1601 3 11 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p5 (S p5)))))))) (by decide +kernel)
  have p263 := L 3203 2 12 (C p0 (S p262)) (by decide +kernel)
  have p264 : Nat.Prime 491 := by norm_num
  have p265 := L 23029 2 15 (C p0 (C p0 (C p1 (C p19 (S p123))))) (by decide +kernel)
  have p266 := L 199615373 3 28 (C p0 (C p0 (C p2 (C p187 (S p265))))) (by decide +kernel)
  have p267 := L 588066888859 2 40 (C p0 (C p1 (C p264 (S p266)))) (by decide +kernel)
  have p268 : Nat.Prime 487 := by norm_num
  have p269 := L 24611 13 15 (C p0 (C p5 (C p56 (S p108)))) (by decide +kernel)
  have p270 := L 1459 3 11 (C p0 (C p1 (C p1 (C p1 (C p1 (C p1 (S p1))))))) (by decide +kernel)
  have p271 := L 14591 11 14 (C p0 (C p5 (S p270))) (by decide +kernel)
  have p272 := L 13686359 7 24 (C p0 (C p9 (C p186 (S p271)))) (by decide +kernel)
  have p273 : Nat.Prime 89 := by norm_num
  have p274 := L 50909 2 16 (C p0 (C p0 (C p2 (C p10 (S p273))))) (by decide +kernel)
  have p275 := L 265541 2 19 (C p0 (C p0 (C p5 (C p2 (C p6 (S p28)))))) (by decide +kernel)
  have p276 := L 12421 7 14 (C p0 (C p0 (C p1 (C p1 (C p1 (C p5 (S p56))))))) (by decide +kernel)
  have p277 := L 271573 5 19 (C p0 (C p0 (C p1 (C p9 (C p54 (S p114)))))) (by decide +kernel)
  have p278 := L 20239249399 6 35 (C p0 (C p1 (C p276 (S p277)))) (by decide +kernel)
  have p279 := L 42994804197278873 3 56 (C p0 (C p0 (C p0 (C p275 (S p278))))) (by decide +kernel)
  have p280 := L 466556268368263948606056779 2 89 (C p0 (C p187 (C p176 (C p274 (S p279))))) (by decide +kernel)
  have p281 := L 14929800587784446355393816929 3 94 (C p0 (C p0 (C p0 (C p0 (C p0 (S p280)))))) (by decide +kernel)
  have p282 := L 14493561479514138439235513895336164143651098587 2 154 (C p0 (C p2 (C p231 (C p268 (C p269 (C p272 (S p281))))))) (by decide +kernel)
  have p283 := L 33537533193894852136149260895033914955473816025444036765266905543109 2 225 (C p0 (C p0 (C p187 (C p261 (C p263 (C p267 (S p282))))))) (by decide +kernel)
  have r37 := row 37 948049 base37 (by decide +kernel) p184 p212 p236 p260 p283
  have p284 := L 1279 3 11 (C p0 (C p1 (C p1 (S p28)))) (by decide +kernel)
  have p285 := L 25623487 3 25 (C p0 (C p1 (C p1 (C p1 (C p9 (C p54 (S p284))))))) (by decide +kernel)
  have p286 := L 102493949 2 27 (C p0 (C p0 (S p285))) (by decide +kernel)
  have p287 := L 204987899 2 28 (C p0 (S p286)) (by decide +kernel)
  have p288 := L 2293 2 12 (C p0 (C p0 (C p1 (S p14)))) (by decide +kernel)
  have p289 := L 13759 6 14 (C p0 (C p1 (S p288))) (by decide +kernel)
  have p290 := L 330217 5 19 (C p0 (C p0 (C p0 (C p1 (S p289))))) (by decide +kernel)
  have p291 := L 7925209 13 23 (C p0 (C p0 (C p0 (C p1 (S p290))))) (by decide +kernel)
  have p292 := L 5404992539 2 33 (C p0 (C p2 (C p107 (S p291)))) (by decide +kernel)
  have p293 := L 875608791319 3 40 (C p0 (C p1 (C p1 (C p1 (C p1 (S p292)))))) (by decide +kernel)
  have p294 := L 257428984647787 5 48 (C p0 (C p1 (C p9 (C p9 (S p293))))) (by decide +kernel)
  have p295 := L 2632165030806385473341 2 72 (C p0 (C p0 (C p5 (C p6 (C p6 (C p27 (C p114 (S p294)))))))) (by decide +kernel)
  have p296 := L 315859803696766256800921 7 79 (C p0 (C p0 (C p0 (C p1 (C p5 (S p295)))))) (by decide +kernel)
  have p297 := L 2003 5 11 (C p0 (C p9 (C p2 (S p10)))) (by decide +kernel)
  have p298 := L 6991 6 13 (C p0 (C p1 (C p5 (S p109)))) (by decide +kernel)
  have p299 := L 2551 6 12 (C p0 (C p1 (C p5 (C p5 (S p6))))) (by decide +kernel)
  have p300 := L 413263 3 19 (C p0 (C p1 (C p1 (C p1 (C p1 (S p299)))))) (by decide +kernel)
  have p301 := L 4993 5 13 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (S p10))))))))) (by decide +kernel)
  have p302 := L 19973 2 15 (C p0 (C p0 (S p301))) (by decide +kernel)
  have p303 := L 998651 2 20 (C p0 (C p5 (C p5 (S p302)))) (by decide +kernel)
  have p304 := L 5991907 2 23 (C p0 (C p1 (S p303))) (by decide +kernel)
  have p305 := L 12448441 7 24 (C p0 (C p0 (C p0 (C p1 (C p1 (C p5 (C p75 (S p105)))))))) (by decide +kernel)
  have p306 := L 233743 3 18 (C p0 (C p1 (C p88 (S p238)))) (by decide +kernel)
  have p307 := L 30386591 7 25 (C p0 (C p5 (C p10 (S p306)))) (by decide +kernel)
  have p308 := L 16860134656053342150934992679 3 94 (C p0 (C p1 (C p1 (C p300 (C p304 (C p305 (S p307))))))) (by decide +kernel)
  have p309 := L 13221152580444437255161059125397141353 3 124 (C p0 (C p0 (C p0 (C p9 (C p297 (C p298 (S p308))))))) (by decide +kernel)
  have p310 := L 3424143003549419253436297342033833315939254816907428393051728621786349 2 231 (C p0 (C p0 (C p287 (C p296 (S p309))))) (by decide +kernel)
  have p311 := L 31081 13 15 (C p0 (C p0 (C p0 (C p1 (C p5 (C p9 (S p80))))))) (by decide +kernel)
  have p312 := L 1864861 6 21 (C p0 (C p0 (C p1 (C p5 (S p311))))) (by decide +kernel)
  have p313 := L 1061 2 11 (C p0 (C p0 (C p5 (S p54)))) (by decide +kernel)
  have p314 := L 6367 3 13 (C p0 (C p1 (S p313))) (by decide +kernel)
  have p315 := L 101873 3 17 (C p0 (C p0 (C p0 (C p0 (S p314))))) (by decide +kernel)
  have p316 := L 2648699 2 22 (C p0 (C p10 (S p315))) (by decide +kernel)
  have p317 := L 127137553 5 27 (C p0 (C p0 (C p0 (C p0 (C p1 (S p316)))))) (by decide +kernel)
  have p318 := L 2801 3 12 (C p0 (C p0 (C p0 (C p0 (C p5 (C p5 (S p9))))))) (by decide +kernel)
  have p319 : Nat.Prime 97 := by norm_num
  have p320 := L 76243 3 17 (C p0 (C p1 (C p319 (S p102)))) (by decide +kernel)
  have p321 := L 1228274731 2 31 (C p0 (C p1 (C p1 (C p5 (C p38 (S p320)))))) (by decide +kernel)
  have p322 := L 51587538703 3 36 (C p0 (C p1 (C p9 (S p321)))) (by decide +kernel)
  have p323 := L 1257410247783610307 2 61 (C p0 (C p19 (C p105 (C p318 (S p322))))) (by decide +kernel)
  have p324 := L 13873 5 14 (C p0 (C p0 (C p0 (C p0 (C p1 (C p6 (S p6))))))) (by decide +kernel)
  have p325 := L 22937 3 15 (C p0 (C p0 (C p0 (C p71 (S p114))))) (by decide +kernel)
  have p326 := L 636410003 2 30 (C p0 (C p324 (S p325))) (by decide +kernel)
  have p327 := L 1123 2 11 (C p0 (C p1 (C p2 (S p6)))) (by decide +kernel)
  have p328 := L 8317 6 14 (C p0 (C p0 (C p1 (C p1 (C p1 (C p9 (S p2))))))) (by decide +kernel)
  have p329 := L 56039947 2 26 (C p0 (C p1 (C p327 (S p328)))) (by decide +kernel)
  have p330 := L 8387 2 14 (C p0 (C p9 (S p185))) (by decide +kernel)
  have p331 := L 35531 6 16 (C p0 (C p5 (C p2 (C p6 (S p19))))) (by decide +kernel)
  have p332 := L 109067449903 3 37 (C p0 (C p1 (C p114 (C p330 (S p331))))) (by decide +kernel)
  have p333 := L 1833640233596782542301 2 71 (C p0 (C p0 (C p1 (C p5 (C p5 (C p329 (S p332))))))) (by decide +kernel)
  have p334 := L 5742821520371498878258815674580372109 2 123 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p1 (C p114 (C p48 (C p326 (S p333))))))))))) (by decide +kernel)
  have p335 := L 3424148769701639229387956365663868652073561382291443999118048477855159 173 231 (C p0 (C p312 (C p317 (C p323 (S p334))))) (by decide +kernel)
  have p336 : Nat.Prime 307 := by norm_num
  have p337 := L 16451 7 15 (C p0 (C p5 (C p5 (C p9 (S p71))))) (by decide +kernel)
  have p338 := L 36126397 5 26 (C p0 (C p0 (C p1 (C p1 (C p114 (S p337)))))) (by decide +kernel)
  have p339 := L 1999 3 11 (C p0 (C p1 (C p1 (C p1 (S p80))))) (by decide +kernel)
  have p340 := L 19991 11 15 (C p0 (C p5 (S p339))) (by decide +kernel)
  have p341 := L 209233002761 3 38 (C p0 (C p0 (C p0 (C p5 (C p109 (C p327 (S p340))))))) (by decide +kernel)
  have p342 := L 255261841850016816091091 2 78 (C p0 (C p5 (C p2 (C p336 (C p338 (S p341)))))) (by decide +kernel)
  have p343 := L 270067028677317791424374279 7 88 (C p0 (C p56 (C p56 (S p342)))) (by decide +kernel)
  have p344 : Nat.Prime 761 := by norm_num
  have p345 := L 1063 3 11 (C p0 (C p1 (C p1 (S p220)))) (by decide +kernel)
  have p346 := L 6379 2 13 (C p0 (C p1 (S p345))) (by decide +kernel)
  have p347 := L 67967 5 17 (C p0 (C p6 (S p339))) (by decide +kernel)
  have p348 := L 66169 14 17 (C p0 (C p0 (C p0 (C p1 (C p1 (S p245)))))) (by decide +kernel)
  have p349 := L 24085517 2 25 (C p0 (C p0 (C p9 (C p10 (S p348))))) (by decide +kernel)
  have p350 := L 4567 3 13 (C p0 (C p1 (S p344))) (by decide +kernel)
  have p351 := L 15809 3 14 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p10 (S p19)))))))) (by decide +kernel)
  have p352 := L 221327 5 18 (C p0 (C p9 (S p351))) (by decide +kernel)
  have p353 := L 187685297 3 28 (C p0 (C p0 (C p0 (C p0 (C p54 (S p352)))))) (by decide +kernel)
  have p354 := L 8856164219454469 2 53 (C p0 (C p0 (C p1 (C p1 (C p9 (C p70 (C p350 (S p353)))))))) (by decide +kernel)
  have p355 := L 16678767537693655588401384817 7 94 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (C p253 (C p349 (S p354)))))))))) (by decide +kernel)
  have p356 := L 99053955021370727991243770822237857296139 2 137 (C p0 (C p1 (C p1 (C p344 (C p346 (C p347 (S p355))))))) (by decide +kernel)
  have p357 := L 3424154535853859205339615389293903988207867947675459605184368333923969 3 231 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p343 (S p356))))))))) (by decide +kernel)
  have p358 := L 1129 11 11 (C p0 (C p0 (C p0 (C p1 (S p71))))) (by decide +kernel)
  have p359 : Nat.Prime 593 := by norm_num
  have p360 := L 1187 2 11 (C p0 (S p359)) (by decide +kernel)
  have p361 := L 9497 3 14 (C p0 (C p0 (C p0 (S p360)))) (by decide +kernel)
  have p362 := L 1545461 2 21 (C p0 (C p0 (C p5 (C p9 (C p9 (C p19 (S p48))))))) (by decide +kernel)
  have p363 := L 91591 3 17 (C p0 (C p1 (C p5 (C p44 (S p28))))) (by decide +kernel)
  have p364 := L 9342283 2 24 (C p0 (C p1 (C p6 (S p363)))) (by decide +kernel)
  have p365 := L 11369 3 14 (C p0 (C p0 (C p0 (C p9 (C p9 (S p27)))))) (by decide +kernel)
  have p366 := L 46867 2 16 (C p0 (C p1 (C p46 (S p108)))) (by decide +kernel)
  have p367 := L 13625552362957 2 44 (C p0 (C p0 (C p1 (C p172 (C p365 (S p366)))))) (by decide +kernel)
  have p368 : Nat.Prime 691 := by norm_num
  have p369 := L 10271 7 14 (C p0 (C p5 (C p10 (S p166)))) (by decide +kernel)
  have p370 := L 28463 5 15 (C p0 (C p9 (C p19 (S p108)))) (by decide +kernel)
  have p371 := L 12794463548296249 11 54 (C p0 (C p0 (C p0 (C p1 (C p9 (C p10 (C p27 (C p368 (C p369 (S p370)))))))))) (by decide +kernel)
  have p372 := L 22091 2 15 (C p0 (C p5 (C p71 (S p71)))) (by decide +kernel)
  have p373 := L 706913 3 20 (C p0 (C p0 (C p0 (C p0 (C p0 (S p372)))))) (by decide +kernel)
  have p374 := L 1413827 2 21 (C p0 (S p373)) (by decide +kernel)
  have p375 : Nat.Prime 419 := by norm_num
  have p376 := L 28493 2 15 (C p0 (C p0 (C p6 (S p375)))) (by decide +kernel)
  have p377 := L 46842493 5 26 (C p0 (C p0 (C p1 (C p198 (S p376))))) (by decide +kernel)
  have p378 := L 204641990373696991 15 58 (C p0 (C p1 (C p5 (C p83 (C p374 (S p377)))))) (by decide +kernel)
  have p379 := L 11059427434396906323649762388786363479513339772531 2 163 (C p0 (C p5 (C p107 (C p367 (C p371 (S p378)))))) (by decide +kernel)
  have p380 := L 3424160302006079181291274412923939324342174513059475211250688189992779 2 231 (C p0 (C p358 (C p361 (C p362 (C p364 (S p379)))))) (by decide +kernel)
  have p381 : Nat.Prime 587 := by norm_num
  have p382 : Nat.Prime 331 := by norm_num
  have p383 := L 400735081 7 29 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (C p5 (C p19 (C p220 (S p382)))))))))) (by decide +kernel)
  have p384 := L 54499971017 3 36 (C p0 (C p0 (C p0 (C p6 (S p383))))) (by decide +kernel)
  have p385 := L 66926182408760069 2 56 (C p0 (C p0 (C p215 (C p381 (S p384))))) (by decide +kernel)
  have p386 : Nat.Prime 167 := by norm_num
  have p387 : Nat.Prime 503 := by norm_num
  have p388 := L 2543 5 12 (C p0 (C p107 (S p70))) (by decide +kernel)
  have p389 := L 30517 2 15 (C p0 (C p0 (C p1 (S p388)))) (by decide +kernel)
  have p390 := L 122069 2 17 (C p0 (C p0 (S p389))) (by decide +kernel)
  have p391 := L 10315318777 10 34 (C p0 (C p0 (C p0 (C p1 (C p9 (C p387 (S p390))))))) (by decide +kernel)
  have p392 := L 654610129588421 2 50 (C p0 (C p0 (C p5 (C p19 (C p386 (S p391)))))) (by decide +kernel)
  have p393 : Nat.Prime 673 := by norm_num
  have p394 := L 2693 2 12 (C p0 (C p0 (S p393))) (by decide +kernel)
  have p395 := L 4915153 5 23 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p2 (C p27 (S p108))))))))) (by decide +kernel)
  have p396 := L 1181278833296077 2 51 (C p0 (C p0 (C p1 (C p1 (C p80 (C p186 (C p394 (S p395)))))))) (by decide +kernel)
  have p397 : Nat.Prime 383 := by norm_num
  have p398 := L 11986217839 3 34 (C p0 (C p1 (C p1 (C p1 (C p1 (C p9 (C p56 (C p253 (S p72))))))))) (by decide +kernel)
  have p399 := L 47944871357 2 36 (C p0 (C p0 (S p398))) (by decide +kernel)
  have p400 := L 9230508495535341233 3 64 (C p0 (C p0 (C p0 (C p0 (C p273 (C p157 (C p397 (S p399)))))))) (by decide +kernel)
  have p401 := L 12790831423958917212488202392847217750041776410400513 5 174 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p9 (C p392 (C p396 (S p400)))))))))))) (by decide +kernel)
  have p402 := L 3424166068158299157242933436553974660476481078443490817317008046061589 2 231 (C p0 (C p0 (C p385 (S p401)))) (by decide +kernel)
  have r38 := row 38 593835 base38 (by decide +kernel) p310 p335 p357 p380 p402
  have p403 : Nat.Prime 443 := by norm_num
  have p404 : Nat.Prime 127 := by norm_num
  have p405 : Nat.Prime 971 := by norm_num
  have p406 := L 1049427671 13 30 (C p0 (C p5 (C p56 (C p80 (C p404 (S p405)))))) (by decide +kernel)
  have p407 := L 3907 2 12 (C p0 (C p1 (C p1 (C p9 (S p107))))) (by decide +kernel)
  have p408 : Nat.Prime 569 := by norm_num
  have p409 := L 47797 5 16 (C p0 (C p0 (C p1 (C p9 (S p408))))) (by decide +kernel)
  have p410 := L 35481147011 6 36 (C p0 (C p5 (C p19 (C p407 (S p409))))) (by decide +kernel)
  have p411 := L 1409 3 11 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (S p2)))))))) (by decide +kernel)
  have p412 := L 2819 2 12 (C p0 (S p411)) (by decide +kernel)
  have p413 := L 456679 3 19 (C p0 (C p1 (C p1 (C p1 (C p1 (S p412)))))) (by decide +kernel)
  have p414 := L 24660667 2 25 (C p0 (C p1 (C p1 (C p1 (S p413))))) (by decide +kernel)
  have p415 := L 5167 6 13 (C p0 (C p1 (C p1 (C p9 (S p70))))) (by decide +kernel)
  have p416 := L 2945191 6 22 (C p0 (C p1 (C p5 (C p19 (S p415))))) (by decide +kernel)
  have p417 := L 52919191889 3 36 (C p0 (C p0 (C p0 (C p0 (C p327 (S p416)))))) (by decide +kernel)
  have p418 := L 3313 10 12 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (S p56))))))) (by decide +kernel)
  have p419 : Nat.Prime 347 := by norm_num
  have p420 := L 89527 3 17 (C p0 (C p1 (C p44 (S p419)))) (by decide +kernel)
  have p421 := L 27611 2 15 (C p0 (C p5 (C p2 (S p193)))) (by decide +kernel)
  have p422 := L 6533209 17 23 (C p0 (C p0 (C p0 (C p1 (C p1 (C p2 (C p46 (S p241)))))))) (by decide +kernel)
  have p423 := L 26132837 2 25 (C p0 (C p0 (S p422))) (by decide +kernel)
  have p424 := L 2886215049629 2 42 (C p0 (C p0 (C p421 (S p423)))) (by decide +kernel)
  have p425 := L 3501452194468116157 5 62 (C p0 (C p0 (C p1 (C p1 (C p1 (C p71 (C p238 (S p424)))))))) (by decide +kernel)
  have p426 := L 2106161256831948990726114034597 5 101 (C p0 (C p0 (C p1 (C p10 (C p10 (C p418 (C p420 (S p425)))))))) (by decide +kernel)
  have p427 := L 21988703794363581418087384792224933527548700239289 3 164 (C p0 (C p0 (C p0 (C p414 (C p417 (S p426)))))) (by decide +kernel)
  have p428 := L 1450819916714766503780712731456364682076638901032197899010084314304489149 2 240 (C p0 (C p0 (C p403 (C p406 (C p410 (S p427)))))) (by decide +kernel)
  have p429 : Nat.Prime 557 := by norm_num
  have p430 := L 2441 6 12 (C p0 (C p0 (C p0 (C p5 (S p114))))) (by decide +kernel)
  have p431 := L 6803 2 13 (C p0 (C p19 (S p38))) (by decide +kernel)
  have p432 := L 21977 3 15 (C p0 (C p0 (C p0 (C p70 (S p186))))) (by decide +kernel)
  have p433 := L 18593 3 15 (C p0 (C p0 (C p0 (C p0 (C p0 (C p9 (S p48))))))) (by decide +kernel)
  have p434 := L 1069 6 11 (C p0 (C p0 (C p1 (S p273)))) (by decide +kernel)
  have p435 := L 1597 11 11 (C p0 (C p0 (C p1 (C p9 (S p19))))) (by decide +kernel)
  have p436 := L 159701 2 18 (C p0 (C p0 (C p5 (C p5 (S p435))))) (by decide +kernel)
  have p437 := L 21080533 2 25 (C p0 (C p0 (C p1 (C p2 (S p436))))) (by decide +kernel)
  have p438 := L 540842154649 7 39 (C p0 (C p0 (C p0 (C p1 (C p434 (S p437)))))) (by decide +kernel)
  have p439 := L 9041 3 14 (C p0 (C p0 (C p0 (C p0 (C p5 (S p241)))))) (by decide +kernel)
  have p440 := L 1356151 31 21 (C p0 (C p1 (C p5 (C p5 (S p439))))) (by decide +kernel)
  have p441 := L 13561511 26 24 (C p0 (C p5 (S p440))) (by decide +kernel)
  have p442 := L 1138515971473 5 41 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p2 (C p54 (S p441))))))))) (by decide +kernel)
  have p443 := L 12241 7 14 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p5 (S p6)))))))) (by decide +kernel)
  have p444 := L 5393 3 13 (C p0 (C p0 (C p0 (C p0 (S p3))))) (by decide +kernel)
  have p445 := L 25670681 6 25 (C p0 (C p0 (C p0 (C p5 (C p9 (C p6 (S p444))))))) (by decide +kernel)
  have p446 := L 2772433549 11 32 (C p0 (C p0 (C p1 (C p1 (C p1 (S p445)))))) (by decide +kernel)
  have p447 := L 1425369081078979 2 51 (C p0 (C p1 (C p9 (C p443 (S p446))))) (by decide +kernel)
  have p448 := L 45204155037338740007 5 66 (C p0 (C p123 (C p178 (S p447)))) (by decide +kernel)
  have p449 := L 36495344983355660284797730878400082119241067748294987 2 175 (C p0 (C p1 (C p9 (C p56 (C p46 (C p433 (C p438 (C p442 (S p448))))))))) (by decide +kernel)
  have p450 := L 1450820879662187239764639788402580583211068097451328505223159730267980419 2 240 (C p0 (C p94 (C p157 (C p429 (C p430 (C p431 (C p432 (S p449)))))))) (by decide +kernel)
  have p451 := L 4423 3 13 (C p0 (C p1 (C p2 (S p186)))) (by decide +kernel)
  have p452 := L 3075301 2 22 (C p0 (C p0 (C p1 (C p1 (C p1 (C p5 (C p5 (C p6 (S p186))))))))) (by decide +kernel)
  have p453 := L 9631 3 14 (C p0 (C p1 (C p1 (C p5 (S p108))))) (by decide +kernel)
  have p454 := L 20063 5 15 (C p0 (C p9 (S p39))) (by decide +kernel)
  have p455 := L 6139279 3 23 (C p0 (C p1 (C p1 (C p6 (S p454))))) (by decide +kernel)
  have p456 := L 86562507815737 5 47 (C p0 (C p0 (C p0 (C p1 (C p114 (C p453 (S p455))))))) (by decide +kernel)
  have p457 : Nat.Prime 743 := by norm_num
  have p458 := L 1487 5 11 (C p0 (S p457)) (by decide +kernel)
  have p459 := L 21683 2 15 (C p0 (C p80 (S p15))) (by decide +kernel)
  have p460 : Nat.Prime 373 := by norm_num
  have p461 := L 136519 6 18 (C p0 (C p1 (C p114 (S p460)))) (by decide +kernel)
  have p462 := L 3767 5 12 (C p0 (C p9 (S p231))) (by decide +kernel)
  have p463 := L 1243111 6 21 (C p0 (C p1 (C p5 (C p2 (S p462))))) (by decide +kernel)
  have p464 := L 287023185665965867 2 58 (C p0 (C p1 (C p10 (C p459 (C p461 (S p463)))))) (by decide +kernel)
  have p465 := L 2311 3 12 (C p0 (C p1 (C p5 (C p9 (S p2))))) (by decide +kernel)
  have p466 := L 40813 2 16 (C p0 (C p0 (C p1 (C p19 (S p38))))) (by decide +kernel)
  have p467 := L 15461 2 14 (C p0 (C p0 (C p5 (S p165)))) (by decide +kernel)
  have p468 := L 185533 5 18 (C p0 (C p0 (C p1 (S p467)))) (by decide +kernel)
  have p469 := L 944959926509227 2 50 (C p0 (C p1 (C p1 (C p1 (C p465 (C p466 (S p468))))))) (by decide +kernel)
  have p470 := L 1483587084619486391 23 61 (C p0 (C p5 (C p178 (S p469)))) (by decide +kernel)
  have p471 := L 2967174169238972783 5 62 (C p0 (S p470)) (by decide +kernel)
  have p472 := L 31190934867040081894897 5 75 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p46 (S p471)))))))) (by decide +kernel)
  have p473 := L 154024461691961411618317620856823360541199208411 2 157 (C p0 (C p5 (C p10 (C p273 (C p458 (C p464 (S p472))))))) (by decide +kernel)
  have p474 := L 1450821842609607975748566845348796484345497293870459111436235146231471689 3 240 (C p0 (C p0 (C p0 (C p451 (C p452 (C p456 (S p473))))))) (by decide +kernel)
  have p475 : Nat.Prime 313 := by norm_num
  have p476 := L 355753 13 19 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (C p1 (C p1 (C p1 (S p114)))))))))) (by decide +kernel)
  have p477 := L 2134519 6 22 (C p0 (C p1 (S p476))) (by decide +kernel)
  have p478 := L 459343 5 19 (C p0 (C p1 (C p1 (C p10 (C p10 (S p75)))))) (by decide +kernel)
  have p479 := L 4593431 23 23 (C p0 (C p5 (S p478))) (by decide +kernel)
  have p480 := L 1013 3 10 (C p0 (C p0 (C p2 (S p56)))) (by decide +kernel)
  have p481 := L 2027 2 11 (C p0 (S p480)) (by decide +kernel)
  have p482 := L 2560465861 2 32 (C p0 (C p0 (C p1 (C p5 (C p80 (C p408 (S p481))))))) (by decide +kernel)
  have p483 := L 56330248943 5 36 (C p0 (C p2 (S p482))) (by decide +kernel)
  have p484 := L 4003 2 12 (C p0 (C p1 (C p56 (S p27)))) (by decide +kernel)
  have p485 := L 24019 2 15 (C p0 (C p1 (S p484))) (by decide +kernel)
  have p486 := L 54319 3 16 (C p0 (C p1 (C p2 (S p25)))) (by decide +kernel)
  have p487 := L 14519 13 14 (C p0 (C p9 (C p6 (S p114)))) (by decide +kernel)
  have p488 := L 53865491 2 26 (C p0 (C p5 (C p9 (C p54 (S p487))))) (by decide +kernel)
  have p489 : Nat.Prime 937 := by norm_num
  have p490 : Nat.Prime 433 := by norm_num
  have p491 := L 1838519 7 21 (C p0 (C p2 (C p92 (S p490)))) (by decide +kernel)
  have p492 := L 62016922909 2 36 (C p0 (C p0 (C p1 (C p1 (C p489 (S p491)))))) (by decide +kernel)
  have p493 : Nat.Prime 967 := by norm_num
  have p494 := L 12343 7 14 (C p0 (C p1 (C p2 (C p2 (S p6))))) (by decide +kernel)
  have p495 := L 12675693223 3 34 (C p0 (C p1 (C p1 (C p220 (C p493 (S p494)))))) (by decide +kernel)
  have p496 := L 16884023373037 2 44 (C p0 (C p0 (C p1 (C p1 (C p80 (S p495)))))) (by decide +kernel)
  have p497 := L 303912420714667 2 49 (C p0 (C p1 (C p1 (S p496)))) (by decide +kernel)
  have p498 := L 233124889251354710375271431063801962816026929 3 148 (C p0 (C p0 (C p0 (C p0 (C p2 (C p485 (C p486 (C p488 (C p492 (S p497)))))))))) (by decide +kernel)
  have p499 := L 236375694834086083237824683934356901866618871973712148847 3 188 (C p0 (C p1 (C p1 (C p483 (S p498))))) (by decide +kernel)
  have p500 := L 1450822805557028711732493902295012385479926490289589717649310562194962959 181 240 (C p0 (C p475 (C p477 (C p479 (S p499))))) (by decide +kernel)
  have p501 := L 45631 12 16 (C p0 (C p1 (C p1 (C p1 (C p5 (C p10 (S p10))))))) (by decide +kernel)
  have p502 : Nat.Prime 757 := by norm_num
  have p503 := L 16759 3 15 (C p0 (C p1 (C p1 (C p9 (C p9 (S p19)))))) (by decide +kernel)
  have p504 := L 243101 2 18 (C p0 (C p0 (C p5 (C p5 (C p2 (C p10 (S p6))))))) (by decide +kernel)
  have p505 := L 486203 2 19 (C p0 (S p504)) (by decide +kernel)
  have p506 := L 47809 7 16 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (S p48))))))))) (by decide +kernel)
  have p507 := L 145434979 3 28 (C p0 (C p1 (C p1 (C p10 (C p10 (S p506)))))) (by decide +kernel)
  have p508 := L 1794157161259071837863 5 71 (C p0 (C p502 (C p503 (C p505 (S p507))))) (by decide +kernel)
  have p509 := L 6037 5 13 (C p0 (C p0 (C p1 (S p387)))) (by decide +kernel)
  have p510 := L 6883 2 13 (C p0 (C p1 (C p107 (S p80)))) (by decide +kernel)
  have p511 : Nat.Prime 283 := by norm_num
  have p512 := L 9491 2 14 (C p0 (C p5 (C p10 (S p46)))) (by decide +kernel)
  have p513 := L 569461 2 20 (C p0 (C p0 (C p1 (C p5 (S p512))))) (by decide +kernel)
  have p514 := L 1933889557 2 31 (C p0 (C p0 (C p1 (C p511 (S p513))))) (by decide +kernel)
  have p515 := L 33174307292596235864011 2 75 (C p0 (C p1 (C p1 (C p1 (C p5 (C p2 (C p81 (C p509 (C p510 (S p514)))))))))) (by decide +kernel)
  have p516 : Nat.Prime 727 := by norm_num
  have p517 := L 2909 2 12 (C p0 (C p0 (S p516))) (by decide +kernel)
  have p518 := L 96997 2 17 (C p0 (C p0 (C p1 (C p220 (S p198))))) (by decide +kernel)
  have p519 := L 214169377 10 28 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p56 (S p518)))))))) (by decide +kernel)
  have p520 := L 856677509 2 30 (C p0 (C p0 (S p519))) (by decide +kernel)
  have p521 := L 1713355019 2 31 (C p0 (S p520)) (by decide +kernel)
  have p522 := L 719609107981 10 40 (C p0 (C p0 (C p1 (C p5 (C p9 (S p521)))))) (by decide +kernel)
  have p523 := L 133546446988115707837079 17 77 (C p0 (C p54 (C p26 (C p434 (C p517 (S p522)))))) (by decide +kernel)
  have p524 := L 1450823768504449447716420959241228286614355686708720323862385978158454229 2 240 (C p0 (C p0 (C p501 (C p508 (C p515 (S p523)))))) (by decide +kernel)
  have r39 := row 39 1506645 base39 (by decide +kernel) p428 p450 p474 p500 p524
  have p525 := L 84319 6 17 (C p0 (C p1 (C p10 (C p56 (S p71))))) (by decide +kernel)
  have p526 := L 2357 2 12 (C p0 (C p0 (C p19 (S p107)))) (by decide +kernel)
  have p527 := L 32999 7 16 (C p0 (C p9 (S p526))) (by decide +kernel)
  have p528 := L 3391 3 12 (C p0 (C p1 (C p5 (S p241)))) (by decide +kernel)
  have p529 := L 160346827 3 28 (C p0 (C p1 (C p1 (C p80 (C p28 (S p528)))))) (by decide +kernel)
  have p530 := L 641387309 2 30 (C p0 (C p0 (S p529))) (by decide +kernel)
  have p531 := L 260331219659199301 10 58 (C p0 (C p0 (C p1 (C p5 (C p5 (C p70 (C p527 (S p530)))))))) (by decide +kernel)
  have p532 := L 4831 3 13 (C p0 (C p1 (C p5 (C p9 (S p56))))) (by decide +kernel)
  have p533 := L 7478389 10 23 (C p0 (C p0 (C p1 (C p1 (C p44 (S p532)))))) (by decide +kernel)
  have p534 := L 89740669 10 27 (C p0 (C p0 (C p1 (S p533)))) (by decide +kernel)
  have p535 := L 1693 2 11 (C p0 (C p0 (C p1 (C p1 (S p71))))) (by decide +kernel)
  have p536 := L 5573357 2 23 (C p0 (C p0 (C p25 (S p535)))) (by decide +kernel)
  have p537 := L 3991694016971 2 42 (C p0 (C p5 (C p2 (C p6 (C p397 (S p536)))))) (by decide +kernel)
  have p538 := L 3421867 3 22 (C p0 (C p1 (C p9 (C p9 (C p83 (S p241)))))) (by decide +kernel)
  have p539 := L 3217 5 12 (C p0 (C p0 (C p0 (C p0 (C p1 (S p186)))))) (by decide +kernel)
  have p540 := L 77047151 11 27 (C p0 (C p5 (C p5 (C p152 (S p539))))) (by decide +kernel)
  have p541 := L 17720844731 2 35 (C p0 (C p5 (C p56 (S p540)))) (by decide +kernel)
  have p542 := L 992367304937 3 40 (C p0 (C p0 (C p0 (C p9 (S p541))))) (by decide +kernel)
  have p543 := L 119084076592441 17 47 (C p0 (C p0 (C p0 (C p1 (C p5 (S p542)))))) (by decide +kernel)
  have p544 := L 18744534108188730137963 2 74 (C p0 (C p56 (C p538 (S p543)))) (by decide +kernel)
  have p545 := L 188009254696402874562828347933611267636767437 2 148 (C p0 (C p0 (C p9 (C p534 (C p537 (S p544)))))) (by decide +kernel)
  have p546 := L 4010651933679854656594004565572827369242355768496612303780602542052268249 3 242 (C p0 (C p0 (C p0 (C p382 (C p30 (C p525 (C p531 (S p545)))))))) (by decide +kernel)
  have p547 := L 23071 3 15 (C p0 (C p1 (C p5 (S p113)))) (by decide +kernel)
  have p548 : Nat.Prime 947 := by norm_num
  have p549 : Nat.Prime 811 := by norm_num
  have p550 := L 9733 2 14 (C p0 (C p0 (C p1 (S p549)))) (by decide +kernel)
  have p551 := L 2697638886077 2 42 (C p0 (C p0 (C p19 (C p548 (C p214 (S p550)))))) (by decide +kernel)
  have p552 := L 1453 2 11 (C p0 (C p0 (C p1 (C p2 (S p2))))) (by decide +kernel)
  have p553 := L 926843 2 20 (C p0 (C p9 (C p238 (S p94)))) (by decide +kernel)
  have p554 := L 29411 2 15 (C p0 (C p5 (C p6 (S p148)))) (by decide +kernel)
  have p555 := L 2117593 35 22 (C p0 (C p0 (C p0 (C p1 (C p1 (S p554)))))) (by decide +kernel)
  have p556 := L 3797 2 12 (C p0 (C p0 (C p10 (S p46)))) (by decide +kernel)
  have p557 := L 417671 7 19 (C p0 (C p5 (C p2 (S p556)))) (by decide +kernel)
  have p558 := L 5012053 2 23 (C p0 (C p0 (C p1 (S p557)))) (by decide +kernel)
  have p559 := L 30072319 3 25 (C p0 (C p1 (S p558))) (by decide +kernel)
  have p560 := L 128950103873 3 37 (C p0 (C p0 (C p0 (C p0 (C p0 (C p0 (C p186 (S p559)))))))) (by decide +kernel)
  have p561 := L 1805301454223 5 41 (C p0 (C p9 (S p560))) (by decide +kernel)
  have p562 := L 21523 2 15 (C p0 (C p1 (C p6 (S p20)))) (by decide +kernel)
  have p563 := L 5641 14 13 (C p0 (C p0 (C p0 (C p1 (C p5 (S p71)))))) (by decide +kernel)
  have p564 := L 165601 22 18 (C p0 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p5 (C p5 (S p56)))))))))) (by decide +kernel)
  have p565 := L 319133586672349 2 49 (C p0 (C p0 (C p1 (C p9 (C p9 (C p9 (C p48 (C p563 (S p564))))))))) (by decide +kernel)
  have p566 := L 852228595759432196944999 3 80 (C p0 (C p1 (C p1 (C p114 (C p241 (C p562 (S p565))))))) (by decide +kernel)
  have p567 := L 32222021558697596372360357458476201323678862507335693137 5 185 (C p0 (C p0 (C p0 (C p0 (C p1 (C p1 (C p1 (C p6 (C p552 (C p553 (C p555 (C p561 (S p566))))))))))))) (by decide +kernel)
  have p568 := L 4010818523583641981813385417268178265498606749006207178642649503736257959 179 242 (C p0 (C p547 (C p551 (S p567)))) (by decide +kernel)
  have p569 := L 44571379 12 26 (C p0 (C p1 (C p19 (C p56 (C p273 (S p14)))))) (by decide +kernel)
  have p570 := L 11238077 2 24 (C p0 (C p0 (C p56 (C p56 (C p71 (S p241)))))) (by decide +kernel)
  have p571 := L 1101331547 2 31 (C p0 (C p9 (C p9 (S p570)))) (by decide +kernel)
  have p572 := L 20747 5 15 (C p0 (C p2 (C p56 (S p70)))) (by decide +kernel)
  have p573 := L 30109 2 15 (C p0 (C p0 (C p1 (C p10 (S p92))))) (by decide +kernel)
  have p574 := L 3822989108761 23 42 (C p0 (C p0 (C p0 (C p1 (C p1 (C p5 (C p6 (C p572 (S p573))))))))) (by decide +kernel)
  have p575 := L 8204134627401107 2 53 (C p0 (C p27 (C p80 (S p574)))) (by decide +kernel)
  have p576 := L 3469659800081966568013 5 72 (C p0 (C p0 (C p1 (C p10 (C p12 (S p575)))))) (by decide +kernel)
  have p577 : Nat.Prime 829 := by norm_num
  have p578 : Nat.Prime 571 := by norm_num
  have p579 := L 12043 2 14 (C p0 (C p1 (C p1 (C p1 (S p227))))) (by decide +kernel)
  have p580 := L 7451 2 13 (C p0 (C p5 (C p5 (S p219)))) (by decide +kernel)
  have p581 := L 596081 3 20 (C p0 (C p0 (C p0 (C p0 (C p5 (S p580)))))) (by decide +kernel)
  have p582 := L 115257029999 11 37 (C p0 (C p2 (C p2 (C p6 (C p71 (S p581)))))) (by decide +kernel)
  have p583 := L 1368607846506065603 2 61 (C p0 (C p6 (C p27 (C p579 (S p582))))) (by decide +kernel)
  have p584 := L 1562950160709926918627 2 71 (C p0 (C p578 (S p583))) (by decide +kernel)
  have p585 := L 5887487715500912802353311740300593 3 113 (C p0 (C p0 (C p0 (C p0 (C p10 (C p220 (C p152 (C p165 (C p577 (S p584)))))))))) (by decide +kernel)
  have p586 := L 4010985113487429307032766268963529161754857729515802053504696465420247669 2 242 (C p0 (C p0 (C p569 (C p571 (C p576 (S p585)))))) (by decide +kernel)
  have p587 := L 2713 5 12 (C p0 (C p0 (C p0 (C p1 (S p241))))) (by decide +kernel)
  have p588 := L 4733 5 13 (C p0 (C p0 (C p9 (C p10 (S p10))))) (by decide +kernel)
  have p589 := L 9467 2 14 (C p0 (S p588)) (by decide +kernel)
  have p590 := L 11321 3 14 (C p0 (C p0 (C p0 (C p5 (S p511))))) (by decide +kernel)
  have p591 := L 22643 2 15 (C p0 (S p590)) (by decide +kernel)
  have p592 := L 7743907 3 23 (C p0 (C p1 (C p1 (C p19 (S p591))))) (by decide +kernel)
  have p593 := L 48371 2 16 (C p0 (C p5 (C p9 (S p368)))) (by decide +kernel)
  have p594 := L 15962431 3 24 (C p0 (C p1 (C p5 (C p2 (S p593))))) (by decide +kernel)
  have p595 : Nat.Prime 953 := by norm_num
  have p596 := L 9233449273 5 34 (C p0 (C p0 (C p0 (C p1 (C p1 (C p54 (C p595 (S p72)))))))) (by decide +kernel)
  have p597 := L 95504545141270403087047077517 2 97 (C p0 (C p0 (C p1 (C p19 (C p30 (C p592 (C p594 (S p596)))))))) (by decide +kernel)
  have p598 := L 1193 3 11 (C p0 (C p0 (C p0 (S p219)))) (by decide +kernel)
  have p599 := L 131231 7 18 (C p0 (C p5 (C p2 (S p598)))) (by decide +kernel)
  have p600 : Nat.Prime 227 := by norm_num
  have p601 := L 4759 3 13 (C p0 (C p1 (C p10 (S p114)))) (by decide +kernel)
  have p602 := L 47591 11 16 (C p0 (C p5 (S p601))) (by decide +kernel)
  have p603 := L 43212629 2 26 (C p0 (C p0 (C p600 (S p602)))) (by decide +kernel)
  have p604 : Nat.Prime 263 := by norm_num
  have p605 := L 1579 3 11 (C p0 (C p1 (S p604))) (by decide +kernel)
  have p606 := L 265273 5 19 (C p0 (C p0 (C p0 (C p1 (C p9 (S p605)))))) (by decide +kernel)
  have p607 := L 48810233 3 26 (C p0 (C p0 (C p0 (C p56 (S p606))))) (by decide +kernel)
  have p608 := L 2333 2 12 (C p0 (C p0 (C p2 (S p54)))) (by decide +kernel)
  have p609 := L 1031 14 11 (C p0 (C p5 (S p83))) (by decide +kernel)
  have p610 := L 12373 2 14 (C p0 (C p0 (C p1 (S p609)))) (by decide +kernel)
  have p611 := L 57732419 2 26 (C p0 (C p608 (S p610))) (by decide +kernel)
  have p612 := L 56473448472892021741377819255583 7 106 (C p0 (C p1 (C p19 (C p107 (C p599 (C p603 (C p607 (S p611)))))))) (by decide +kernel)
  have p613 := L 78086673267759425367910342225874652677561205586655523952404856459 3 216 (C p0 (C p1 (C p19 (C p404 (C p597 (S p612)))))) (by decide +kernel)
  have p614 := L 4011151703391216632252147120658880058011108710025396928366743427104237379 2 242 (C p0 (C p587 (C p589 (S p613)))) (by decide +kernel)
  have p615 := L 1871 14 11 (C p0 (C p5 (C p2 (S p6)))) (by decide +kernel)
  have p616 := L 14969 3 14 (C p0 (C p0 (C p0 (S p615)))) (by decide +kernel)
  have p617 := L 142787 2 18 (C p0 (C p9 (C p9 (C p107 (S p71))))) (by decide +kernel)
  have p618 := L 3257 3 12 (C p0 (C p0 (C p0 (C p2 (S p80))))) (by decide +kernel)
  have p619 := L 55382029 2 26 (C p0 (C p0 (C p1 (C p10 (C p237 (S p618)))))) (by decide +kernel)
  have p620 := L 13721 3 14 (C p0 (C p0 (C p0 (C p5 (C p9 (C p9 (S p9))))))) (by decide +kernel)
  have p621 := L 54539 2 16 (C p0 (C p2 (C p80 (S p186)))) (by decide +kernel)
  have p622 := L 460854551 11 29 (C p0 (C p5 (C p5 (C p10 (C p10 (S p621)))))) (by decide +kernel)
  have p623 := L 50460614648282581 10 56 (C p0 (C p0 (C p1 (C p5 (C p9 (C p19 (C p620 (S p622)))))))) (by decide +kernel)
  have p624 : Nat.Prime 281 := by norm_num
  have p625 := L 1709 3 11 (C p0 (C p0 (C p9 (S p114)))) (by decide +kernel)
  have p626 := L 3617 3 12 (C p0 (C p0 (C p0 (C p0 (C p0 (S p241)))))) (by decide +kernel)
  have p627 := L 379443881 3 29 (C p0 (C p0 (C p0 (C p5 (C p56 (C p80 (C p28 (S p178)))))))) (by decide +kernel)
  have p628 := L 16832130561161 3 44 (C p0 (C p0 (C p0 (C p5 (C p95 (S p627)))))) (by decide +kernel)
  have p629 := L 41156107778050271813 2 66 (C p0 (C p0 (C p10 (C p10 (C p626 (S p628)))))) (by decide +kernel)
  have p630 := L 4664388129786291739866501773 2 92 (C p0 (C p0 (C p220 (C p624 (C p625 (S p629)))))) (by decide +kernel)
  have p631 := L 12717397939850744884639549020655663049020798617617 3 164 (C p0 (C p0 (C p0 (C p0 (C p2 (C p336 (C p623 (S p630)))))))) (by decide +kernel)
  have p632 := L 22124755170455555072907654972380121440030221917761435076948494021 2 214 (C p0 (C p0 (C p5 (C p2 (C p617 (C p619 (S p631))))))) (by decide +kernel)
  have p633 := L 4011318293295003957471527972354230954267359690534991803228790388788227089 3 242 (C p0 (C p0 (C p0 (C p0 (C p502 (C p616 (S p632))))))) (by decide +kernel)
  have r40 := row 40 24075 base40 (by decide +kernel) p546 p568 p586 p614 p633
  intro n hn hu
  interval_cases n
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277691.main := by
  intro h1 h2 n hn
  by_cases h20 : n ≤ 20
  · exact block20 n (by omega) h20
  by_cases h29 : n ≤ 29
  · exact block29 n (by omega) h29
  by_cases h35 : n ≤ 35
  · exact block35 n (by omega) h35
  by_cases h40 : n ≤ 40
  · exact block40 n (by omega) h40
  exact sifted h1 h2 n (by omega) (six_le_primorial (n := n) (by omega))

end OMA.R_oeis_a277691_R1
