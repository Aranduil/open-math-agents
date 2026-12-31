import OMAReductions.R_mo_315828_R1_H2_R1

-- Reduction mo-315828.R1.H2.R1.H2.R1 of step mo-315828.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
Write E for Euler's pentagonal series and p for the partition function.
We prove unconditionally that for every positive k congruent to 1 modulo 5
there is an m from k through k(3k−1)/2 for which 5 divides p(5m+4) exactly
once. In particular, this excludes every exponent on an unbounded set of
indices. The pointwise test used below is the coefficient of E^19 modulo 5.

For the remaining indices, reduce to prime exponents and use divisibility
of valuations and Fermat's theorem. We test valuations at the first six
primes and unit residues up to the larger of 13 and the exponent squared.
The two remaining assertions ask for individual witnesses. Neither asks
for a search over possible bases.

* For squares, Frobenius gives p(n) modulo r as a coefficient of a
  nonnegative integer power of E. Seek a quadratic nonresidue among
  these coefficients as r varies.
* For odd q, the weighted partition bound limits q and the number of bits
  of the base. Raising the odd part of p(n) to an inverse exponent modulo
  a power of two recovers any odd root at that precision. Seek a set bit
  beyond the bound. At the upper end of the window the modulus exceeds
  every qth power of a candidate base.
-/

namespace OMA.R_mo_315828_R1_H2_R1_H2_R1

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-- A nonsquare certificate after the small valuation and residue tests.
Only a coefficient of a finite power of Euler's series over a prime field
is needed for the witness. The auxiliary prime and precision may depend on n. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    (n%5 = 4 → coeff (n/5) ((pentagonalSeries (ZMod 5))^19) = 0) →
    let M := Fintype.card (Nat.Partition n)
    (∀ p : ℕ, p.Prime → p ≤ 13 → 2 ∣ M.factorization p) →
    (M / 2^(M.factorization 2)) % 8 = 1 →
    (∀ r : ℕ, r.Prime → r ≤ 13 → 2 ∣ r-1 → ¬ r ∣ M → M^((r-1)/2) ≡ 1 [MOD r]) →
    ∃ r d : ℕ, r.Prime ∧ 13 < r ∧ n < r^d ∧
      let w := coeff n ((pentagonalSeries (ZMod r))^(r^d - 1))
      w ≠ 0 ∧ w^((r-1)/2) ≠ 1

/-- A digit test for odd prime exponents. Removing the twos gives a unit u.
Inverse powering modulo a power of two recovers low bits of any putative
odd root. One high set bit in this finite window suffices. -/
def H2 : Prop :=
  ∀ n q : ℕ, 100 < n → q.Prime → 2 < q → q^2 < 14*n →
    (n%5 = 4 → coeff (n/5) ((pentagonalSeries (ZMod 5))^19) = 0) →
    let M := Fintype.card (Nat.Partition n)
    (∀ p : ℕ, p.Prime → p ≤ 13 → q ∣ M.factorization p) →
    (∀ r : ℕ, r.Prime → r ≤ max 13 (q^2) → q ∣ r-1 → ¬ r ∣ M → M^((r-1)/q) ≡ 1 [MOD r]) →
    let u := M / 2^(M.factorization 2)
    let B := Nat.sqrt (14*n) / q + 1
    ∃ k c : ℕ, B ≤ k ∧ k < q*B ∧ c < 2^k ∧ q*c ≡ 1 [MOD 2^k] ∧
      2^B ≤ u^c % 2^(k+1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/proofs/oeis-a000041.R1.H1.R1.H1.lean#L11-L27 (via LTS Wiki)
lemma pentagonalSeries_mul_genFun :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hfactor : ∀ i : ℕ,
      (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1))) = 1 := fun i => by
    have h0 : (X ^ (i + 1) : ℤ⟦X⟧).constantCoeff = 0 := by simp
    refine Eq.trans ?_ (WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero h0)
    rw [(WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0).tsum_eq_zero_add]
    simp [pow_mul]
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hmul : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧))
      (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))) :=
    (h1.mul h2).congr fun s => Finset.prod_congr rfl fun i _ => hfactor i
  exact hmul.unique hasProd_one

/-
Split E as A+B+C according to degrees 0, 1 and 2 modulo 5. The key
identity AC+B²=0 comes from a reflection. On the line 2i+4j=1 modulo 5,
subtract t(1,2) from (i,j) with 5t=2i+4j−1. This preserves the total
pentagonal degree and reverses the sign. Symmetrizing over the two
coordinates counts the off-diagonal and diagonal residue classes.
-/
lemma pent_mod_five (k : ℤ) :
    pentagonal k % 5 = if k%5 = 1 then 1 else if k%5 = 0 ∨ k%5 = 2 then 0 else 2 := by
  have h := Int.mod_modEq k 5
  have hx := h.mul ((h.mul_left 3).sub_right 1)
  rw [← two_mul_natCast_pentagonal k] at hx
  unfold Int.ModEq at hx
  have hk : k%5 = 0 ∨ k%5 = 1 ∨ k%5 = 2 ∨ k%5 = 3 ∨ k%5 = 4 := by omega
  rcases hk with hk|hk|hk|hk|hk <;> rw [hk] at hx ⊢ <;> norm_num at hx ⊢ <;> omega

lemma pent_mod_twentyfive (k : ℤ) (h : pentagonal k % 5 = 1) :
    pentagonal k % 25 = 1 := by
  rw [pent_mod_five] at h
  have hk : k%5 = 1 := by split_ifs at h <;> omega
  have hw : k = 5*(k/5)+1 := by omega
  have hx := two_mul_natCast_pentagonal k
  have hy : (2:ℤ) * pentagonal k = 25*(3*(k/5)^2 + k/5) + 2 := by
    rw [hx]
    conv_lhs => rw [hw]
    ring
  omega

lemma reflected_pair (i j t : ℤ) (h : 5*t = 2*i+4*j-1) :
    pentagonal (i-t) + pentagonal (j-2*t) = pentagonal i + pentagonal j ∧
    ((i-t)+(j-2*t)).negOnePow = -(i+j).negOnePow := by
  constructor
  · have aux : 2 * (pentagonal (i-t) : ℤ) + 2 * (pentagonal (j-2*t) : ℤ) =
        2 * (pentagonal i : ℤ) + 2 * (pentagonal j : ℤ) := by
      simp only [two_mul_natCast_pentagonal]
      linear_combination 3*t*h
    omega
  · have hs : (3*t).negOnePow = -1 := (Int.negOnePow_eq_neg_one_iff _).mpr
      ⟨(3*t)/2, by omega⟩
    rw [show i-t+(j-2*t) = (i+j)-3*t by ring, Int.negOnePow_sub, hs, mul_neg_one]

lemma reflect_sum (n : ℕ) (s : Finset (ℤ × ℤ))
    (hs : ∀ a : ℤ × ℤ, a ∈ s ↔ pentagonal a.1 + pentagonal a.2 = n) :
    ∑ a ∈ s, (if (2*a.1+4*a.2-1)%5 = 0 then ((a.1+a.2).negOnePow : ℤ) else 0) = 0 := by
  rw [← sum_filter]
  let t (a : ℤ × ℤ) := (2*a.1+4*a.2-1)/5
  let r (a : ℤ × ℤ) := (a.1-t a,a.2-2*t a)
  refine sum_involution (fun a _ => r a) ?_ ?_ ?_ ?_
  · intro a ha
    have hp := (mem_filter.mp ha).2
    have hr := (reflected_pair a.1 a.2 (t a) (by unfold t; omega)).2
    simp [r, hr]
  · intro a ha _
    have hp := (mem_filter.mp ha).2
    intro he
    have h1 : a.1-t a = a.1 := congrArg Prod.fst he
    unfold t at h1
    omega
  · intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨(hs _).mpr ?_, ?_⟩
    · exact (reflected_pair a.1 a.2 (t a) (by unfold t; omega)).1.trans ((hs a).mp ha)
    · simp only [r,t]
      omega
  · intro a ha
    have hp := (mem_filter.mp ha).2
    apply Prod.ext <;> simp only [r,t] <;> omega

lemma pair_count (i j : ℤ) :
    (if pentagonal i % 5 = 0 ∧ pentagonal j % 5 = 2 ∨
       pentagonal i % 5 = 1 ∧ pentagonal j % 5 = 1 then (1:ℤ) else 0) +
    (if pentagonal j % 5 = 0 ∧ pentagonal i % 5 = 2 ∨
       pentagonal j % 5 = 1 ∧ pentagonal i % 5 = 1 then (1:ℤ) else 0) =
    (if (2*i+4*j-1)%5 = 0 then (1:ℤ) else 0) + (if (2*j+4*i-1)%5 = 0 then (1:ℤ) else 0) := by
  have hh : ∀ x y : Fin 5,
      let f (k : ℕ) : ℕ := if k = 1 then 1 else if k = 0 ∨ k = 2 then 0 else 2
      (if f x = 0 ∧ f y = 2 ∨ f x = 1 ∧ f y = 1 then (1:ℤ) else 0) +
      (if f y = 0 ∧ f x = 2 ∨ f y = 1 ∧ f x = 1 then (1:ℤ) else 0) =
      (if (2*(x.val:ℤ)+4*y.val-1)%5 = 0 then (1:ℤ) else 0) +
      (if (2*(y.val:ℤ)+4*x.val-1)%5 = 0 then (1:ℤ) else 0) := by decide
  have hi (z : ℤ) : ((z%5).toNat:ℤ) = z%5 := by omega
  have hr (x y : ℤ) : (2*x+4*y-1)%5 = (2*(x%5)+4*(y%5)-1)%5 := by omega
  have h := hh ⟨(i%5).toNat, by omega⟩ ⟨(j%5).toNat, by omega⟩
  simp only [hi, ← hr] at h
  rw [pent_mod_five, pent_mod_five]
  simpa only [show ∀ z : ℤ, (z%5).toNat = 1 ↔ z%5 = 1 from fun _ => by omega,
    show ∀ z : ℤ, (z%5).toNat = 0 ↔ z%5 = 0 from fun _ => by omega,
    show ∀ z : ℤ, (z%5).toNat = 2 ↔ z%5 = 2 from fun _ => by omega] using h

lemma section_product (A B C : ℤ⟦X⟧)
    (ha : ∀ r, coeff r A = if r%5 = 0 then coeff r (pentagonalSeries ℤ) else 0)
    (hb : ∀ r, coeff r B = if r%5 = 1 then coeff r (pentagonalSeries ℤ) else 0)
    (hc : ∀ r, coeff r C = if r%5 = 2 then coeff r (pentagonalSeries ℤ) else 0) :
    A * C + B^2 = 0 := by
  ext n
  let f := Prod.map pentagonal pentagonal
  let s := (HasAntidiagonal.antidiagonal n).preimage f
    (pentagonal_injective.prodMap pentagonal_injective).injOn
  have hs : ∀ a : ℤ × ℤ, a ∈ s ↔ pentagonal a.1 + pentagonal a.2 = n :=
    fun _ => mem_preimage.trans HasAntidiagonal.mem_antidiagonal
  let W (p : ℕ × ℕ) := coeff p.1 A * coeff p.2 C + coeff p.1 B * coeff p.2 B
  let L (a : ℤ × ℤ) := if (2*a.1+4*a.2-1)%5 = 0 then ((a.1+a.2).negOnePow : ℤ) else 0
  have hL : ∑ a ∈ s, L a = 0 := reflect_sum n _ hs
  have swap (T : ℤ × ℤ → ℤ) : ∑ a ∈ s, T a.swap = ∑ a ∈ s, T a := by
    have mem (a : ℤ × ℤ) (h : a ∈ s) : a.swap ∈ s :=
      (hs _).mpr ((add_comm _ _).trans ((hs _).mp h))
    exact sum_nbij' Prod.swap Prod.swap mem mem (by simp) (by simp) (fun _ _ => rfl)
  have pair (i j : ℤ) : W (f (i,j)) =
      (if pentagonal i % 5 = 0 ∧ pentagonal j % 5 = 2 ∨
          pentagonal i % 5 = 1 ∧ pentagonal j % 5 = 1 then (1:ℤ) else 0) *
      ((i+j).negOnePow : ℤ) := by
    simp only [W, f, Prod.map_apply, ha, hb, hc, coeff_pentagonalSeries_pentagonal,
      Int.cast_id, Int.negOnePow_add, Units.val_mul]
    split_ifs <;> first | ring1 | omega
  have eq (a : ℤ × ℤ) : W (f a) + W (f a.swap) = L a + L a.swap := by
    obtain ⟨i,j⟩ := a
    change W (f (i,j)) + W (f (j,i)) = _
    rw [pair, pair, add_comm j i, ← add_mul, pair_count, add_mul]
    simp only [L, Prod.swap_prod_mk, add_comm j i, ite_mul, one_mul, zero_mul]
  have hw : ∑ a ∈ s, W (f a) = 0 := by
    have h := sum_congr (s₁:=s) rfl (fun a _ => eq a)
    rw [sum_add_distrib, sum_add_distrib (f:=L) (g:=fun a => L a.swap), swap (fun a => W (f a)), swap L, hL] at h
    omega
  rw [map_add, sq, coeff_mul, coeff_mul, ← sum_add_distrib, map_zero]
  refine (sum_preimage f _ (pentagonal_injective.prodMap pentagonal_injective).injOn W ?_).symm.trans hw
  intro a _ h
  by_cases hl : a.1 ∈ Set.range pentagonal
  · have hr : a.2 ∉ Set.range pentagonal := by
      rintro ⟨j,hj⟩
      obtain ⟨i,hi⟩ := hl
      exact h ⟨(i,j), Prod.ext hi hj⟩
    simp [W, hb, hc, coeff_pentagonalSeries_eq_zero ℤ hr]
  · simp [W, ha, hb, coeff_pentagonalSeries_eq_zero ℤ hl]

lemma euler_sections (A B C : ℤ⟦X⟧)
    (ha : ∀ r, coeff r A = if r%5 = 0 then coeff r (pentagonalSeries ℤ) else 0)
    (hb : ∀ r, coeff r B = if r%5 = 1 then coeff r (pentagonalSeries ℤ) else 0)
    (hc : ∀ r, coeff r C = if r%5 = 2 then coeff r (pentagonalSeries ℤ) else 0) :
    A+B+C = pentagonalSeries ℤ := by
  ext n
  rw [map_add, map_add, ha, hb, hc]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i,rfl⟩ := h
    have hx : pentagonal i % 5 = 0 ∨ pentagonal i % 5 = 1 ∨ pentagonal i % 5 = 2 := by
      rw [pent_mod_five]
      split_ifs <;> decide
    rcases hx with hx|hx|hx <;> simp [hx]
  · simp [coeff_pentagonalSeries_eq_zero ℤ h]

lemma frobenius_five (F : (ZMod 5)⟦X⟧) :
    F^5 = expand 5 (by decide) F := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := MvPowerSeries.map_frobenius_expand 5 (by decide) (f:=F)
  rw [ZMod.frobenius_zmod] at h
  exact h.symm.trans (congrFun (PowerSeries.map_id (R:=ZMod 5)) _)

lemma support_prod {m r s : ℕ} {F G : ℤ⟦X⟧}
    (hf : ∀ i, coeff i F ≠ 0 → i ≡ r [MOD m])
    (hg : ∀ i, coeff i G ≠ 0 → i ≡ s [MOD m]) :
    ∀ i, coeff i (F*G) ≠ 0 → i ≡ r+s [MOD m] := by
  intro i h
  rw [coeff_mul] at h
  obtain ⟨⟨a,b⟩,hab,hne⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← HasAntidiagonal.mem_antidiagonal.mp hab]
  exact (hf a (left_ne_zero_of_mul hne)).add (hg b (right_ne_zero_of_mul hne))

lemma support_pow {m r : ℕ} {F : ℤ⟦X⟧}
    (hf : ∀ i, coeff i F ≠ 0 → i ≡ r [MOD m]) (k : ℕ) :
    ∀ i, coeff i (F^k) ≠ 0 → i ≡ k*r [MOD m] := by
  induction k with
  | zero =>
    intro i h
    simp [coeff_one] at h
    subst i
    simp [Nat.ModEq]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact support_prod ih hf

/-- Clearing the denominator of the five sections of 1/E.
Only the central numerator term 5 B^4 has degree 4 modulo 5. -/
lemma decompose_product {A B C P : ℤ⟦X⟧} (hp : (A+B+C)*P = 1) (he : A*C+B^2=0) :
    (A^5 + 11*B^5 + C^5)*P =
      A^4 - A^3*B + 2*(A^2*B^2) - 3*(A*B^3) + 5*B^4
        - 3*(C*B^3) + 2*(C^2*B^2) - C^3*B + C^4 := by
  let Q := A^4 - A^3*B + 2*(A^2*B^2) - 3*(A*B^3) + 5*B^4
            - 3*(C*B^3) + 2*(C^2*B^2) - C^3*B + C^4
  have eq : Q*(A+B+C) = A^5 + 11*B^5 + C^5 := by
    unfold Q
    linear_combination (A^3 - A^2*B + 2*A*B^2 - 6*B^3 + 2*B^2*C - B*C^2 + C^3) * he
  rw [← eq, mul_assoc, hp, mul_one]

lemma coeff_scalar (n k : ℕ) (F : ℤ⟦X⟧) :
    coeff n ((k:ℤ⟦X⟧)*F) = k * coeff n F := by
  simpa only [map_natCast] using coeff_C_mul n F (k:ℤ)

lemma keep_section {D P U : ℤ⟦X⟧}
    (hd : ∀ i, coeff i D ≠ 0 → i ≡ 0 [MOD 5])
    (hu : ∀ i, coeff i U = if i%5=4 then coeff i P else 0) (n : ℕ) :
    coeff n (D*U) = if n%5 = 4 then coeff n (D*P) else 0 := by
  rw [coeff_mul, coeff_mul]
  by_cases h : n%5=4
  · rw [if_pos h]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have he : i+j=n := HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : coeff i D = 0
    · simp [hi]
    have hh := hd i hi
    unfold Nat.ModEq at hh
    rw [hu, if_pos (show j%5=4 by omega)]
  · rw [if_neg h]
    apply sum_eq_zero
    rintro ⟨i,j⟩ hij
    have he : i+j=n := HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : coeff i D = 0
    · simp [hi]
    have hh := hd i hi
    unfold Nat.ModEq at hh
    rw [hu, if_neg (show j%5≠4 by omega), mul_zero]

lemma penta_gap (k : ℤ) (hk : 0 < k) (i : ℕ) (hi : i < pentagonal k)
    (hc : coeff i (pentagonalSeries ℤ) ≠ 0) : (i:ℤ)+k ≤ pentagonal k := by
  have hin : i ∈ Set.range pentagonal := by
    by_contra h
    exact hc (coeff_pentagonalSeries_eq_zero ℤ h)
  obtain ⟨j,rfl⟩ := hin
  have e := two_mul_natCast_pentagonal j
  have d := two_mul_natCast_pentagonal k
  have hj : j ≤ k-1 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ j-k by omega) (show 0 ≤ 3*(j+k)-1 by omega)]
  have hj' : 1-k ≤ j := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ -k-j by omega) (show 0 ≤ 1-3*(j+k) by omega)]
  nlinarith [mul_nonneg (show 0 ≤ k-1-j by omega) (show 0 ≤ 3*(j+k)-2 by omega)]

lemma support_dissection {A B C P U : ℤ⟦X⟧}
    (ha : ∀ i, coeff i A ≠ 0 → i ≡ 0 [MOD 5])
    (hb : ∀ i, coeff i B ≠ 0 → i ≡ 1 [MOD 5])
    (hc : ∀ i, coeff i C ≠ 0 → i ≡ 2 [MOD 5])
    (hu : ∀ i, coeff i U = if i%5=4 then coeff i P else 0)
    (hp : (A+B+C)*P = 1) (he : A*C+B^2=0) :
    (A^5 + 11*B^5 + C^5)*U = 5*B^4 := by
  have cs (n : ℕ) (F : ℤ⟦X⟧) (k : ℕ) := coeff_scalar n k F
  have hd : ∀ i, coeff i (A^5 + 11*B^5 + C^5) ≠ 0 → i ≡ 0 [MOD 5] := by
    intro i h
    by_contra hn
    have a := mt (support_pow ha 5 i) hn
    have b := mt (support_pow hb 5 i) (fun v => hn (v.trans (by decide)))
    have c := mt (support_pow hc 5 i) (fun v => hn (v.trans (by decide)))
    rw [map_add, map_add, show (11:ℤ⟦X⟧) = ↑(11:ℕ) by norm_num, cs] at h
    exact h (by simp [not_not.mp a, not_not.mp b, not_not.mp c])
  ext n
  rw [keep_section hd hu, decompose_product hp he]
  split
  next hn =>
    have z {F : ℤ⟦X⟧} {r : ℕ} (h : ∀ i, coeff i F ≠ 0 → i ≡ r [MOD 5])
        (hr : r%5 ≠ 4) : coeff n F = 0 := by
      by_contra hne
      exact hr ((h _ hne).symm.trans (show n ≡ 4 [MOD 5] from hn))
    have c2 (F : ℤ⟦X⟧) : coeff n (2*F) = 2*coeff n F := by simpa using cs n F 2
    have c3 (F : ℤ⟦X⟧) : coeff n (3*F) = 3*coeff n F := by simpa using cs n F 3
    simp only [map_add, map_sub, c2, c3, z (support_pow ha 4) (by decide),
      z (support_prod (support_pow ha 3) hb) (by decide),
      z (support_prod (support_pow ha 2) (support_pow hb 2)) (by decide),
      z (support_prod ha (support_pow hb 3)) (by decide),
      z (support_prod hc (support_pow hb 3)) (by decide),
      z (support_prod (support_pow hc 2) (support_pow hb 2)) (by decide),
      z (support_prod (support_pow hc 3) hb) (by decide),
      z (support_pow hc 4) (by decide), mul_zero, add_zero, zero_add, sub_zero]
  next hn =>
    have h0 : coeff n (B^4) = 0 := by
      by_contra hne
      exact hn (support_pow hb 4 n hne)
    have hs : coeff n (5*B^4) = 5*coeff n (B^4) := by simpa using cs n (B^4) 5
    rw [hs, h0, mul_zero]

lemma five_dissection :
    ∃ B T : ℤ⟦X⟧,
      (∀ i, coeff i B = if i%5 = 1 then coeff i (pentagonalSeries ℤ) else 0) ∧
      (∀ m, (Fintype.card (Nat.Partition (5*m+4)):ℤ) = 5*coeff (5*m+4) T) ∧
      expand 5 (by decide) (PowerSeries.map (Int.castRingHom (ZMod 5)) (pentagonalSeries ℤ)) *
        PowerSeries.map (Int.castRingHom (ZMod 5)) T =
        PowerSeries.map (Int.castRingHom (ZMod 5)) (B^4) := by
  let H (r : ℕ) := PowerSeries.mk (fun n => if n%5=r then coeff n (pentagonalSeries ℤ) else 0)
  let A := H 0
  let B := H 1
  let C := H 2
  let D := A^5+11*B^5+C^5
  let P := Nat.Partition.genFun (fun _ _ => (1:ℤ))
  let U := PowerSeries.mk (fun n => if n%5=4 then coeff n P else 0)
  have h (r i : ℕ) : coeff i (H r) = if i%5=r then coeff i (pentagonalSeries ℤ) else 0 :=
    coeff_mk _ _
  have supp (r i : ℕ) (hi : coeff i (H r) ≠ 0) : i ≡ r [MOD 5] := by
    rw [h] at hi
    split at hi
    next e => rw [← e]; exact (Nat.mod_modEq _ _).symm
    next => contradiction
  have hs : A+B+C = pentagonalSeries ℤ := euler_sections A B C (h 0) (h 1) (h 2)
  have hP : (A+B+C)*P = 1 := by rw [hs]; exact pentagonalSeries_mul_genFun
  have hDU : D*U=5*B^4 := support_dissection (supp 0) (supp 1) (supp 2)
    (fun n => coeff_mk _ _) hP (section_product A B C (h 0) (h 1) (h 2))
  have ha : constantCoeff A = 1 := by
    have h0 := coeff_pentagonalSeries_pentagonal ℤ 0
    rw [show pentagonal 0 = 0 by decide] at h0
    rw [← coeff_zero_eq_constantCoeff, h]
    simpa using h0
  have hd : constantCoeff D = 1 := by
    have hb : constantCoeff B = 0 := by rw [← coeff_zero_eq_constantCoeff, h]; simp
    have hc : constantCoeff C = 0 := by rw [← coeff_zero_eq_constantCoeff, h]; simp
    simp [D, ha, hb, hc]
  let T := invOfUnit D 1 * B^4
  have ht : D*T = B^4 := by
    unfold T
    rw [← mul_assoc, mul_invOfUnit D 1 hd, one_mul]
  have hu : U = 5*T := by
    have hunit : IsUnit D := isUnit_iff_constantCoeff.mpr (by rw [hd]; exact isUnit_one)
    apply hunit.mul_right_inj.mp
    rw [hDU, mul_left_comm D, ht]
  refine ⟨B,T,h 1,?_,?_⟩
  · intro m
    have he := congrArg (coeff (5*m+4)) hu
    have h5 : coeff (5*m+4) (5*T) = 5*coeff (5*m+4) T := by
      simpa using coeff_scalar (5*m+4) 5 T
    rw [h5] at he
    simpa [U, P, show (5*m+4)%5=4 by omega, Nat.Partition.coeff_genFun] using he
  · let φ := PowerSeries.map (Int.castRingHom (ZMod 5))
    have he : φ D = (φ (pentagonalSeries ℤ))^5 := by
      rw [← hs]
      unfold D
      simp only [map_add, map_mul, map_pow, map_ofNat, frobenius_five]
      have hc : (11 : (ZMod 5)⟦X⟧) = 1 := by
        have hx : (11 : ZMod 5) = 1 := by decide
        simpa only [map_ofNat, map_one] using congrArg (PowerSeries.C (R:=ZMod 5)) hx
      rw [hc, one_mul]
    rw [← frobenius_five, ← he, ← map_mul, ht]

lemma euler_map (r : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod r)) (pentagonalSeries ℤ) =
      pentagonalSeries (ZMod r) := by
  ext i
  rw [coeff_map]
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := h
    simp only [coeff_pentagonalSeries_pentagonal, Int.cast_id, Int.coe_castRingHom]
  · simp [coeff_pentagonalSeries_eq_zero _ h]

lemma penta_five (i : ℤ) : pentagonal (1-5*i) = 25 * pentagonal i + 1 := by
  have h := two_mul_natCast_pentagonal i
  have h' := two_mul_natCast_pentagonal (1-5*i)
  have eq : 2*(pentagonal (1-5*i):ℤ) = 25*(2*pentagonal i:ℤ)+2 := by
    rw [h,h']
    ring
  omega

lemma pen_sign (i : ℤ) :
    coeff (25 * pentagonal i + 1) (pentagonalSeries ℤ) =
      -coeff (pentagonal i) (pentagonalSeries ℤ) := by
  rw [← penta_five, coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]
  have h : (1-5*i).negOnePow = -i.negOnePow := by
    rw [show 1-5*i = (1-6*i)+i by ring, Int.negOnePow_add,
      (Int.negOnePow_eq_neg_one_iff (1-6*i)).mpr ⟨-3*i, by ring⟩, neg_one_mul]
  simp [h]

lemma fifth_section (B : ℤ⟦X⟧)
    (hb : ∀ n, coeff n B = if n%5 = 1 then coeff n (pentagonalSeries ℤ) else 0) :
    PowerSeries.map (Int.castRingHom (ZMod 5)) B =
      -(expand 25 (by decide) (pentagonalSeries (ZMod 5)) * X) := by
  ext n
  rw [coeff_map, hb, map_neg, ← euler_map]
  by_cases h : n%25 = 1
  · let j := n / 25
    have hn : n = 25*j+1 := by unfold j; omega
    rw [if_pos (show n%5=1 by omega), hn, ← pow_one (X : (ZMod 5)⟦X⟧), coeff_mul_X_pow,
      coeff_expand_mul, coeff_map]
    by_cases hj : j ∈ Set.range pentagonal
    · obtain ⟨i,hi⟩ := hj
      rw [← hi, pen_sign, map_neg]
    · have hne : 25*j+1 ∉ Set.range pentagonal := by
        rintro ⟨i,hi⟩
        have hm : pentagonal i % 5 = 1 := by omega
        rw [pent_mod_five] at hm
        have hi' : i%5 = 1 := by split_ifs at hm <;> omega
        have hx : 1-5*(-(i/5)) = i := by omega
        have eq := penta_five (-(i/5))
        rw [hx,hi] at eq
        exact hj ⟨-(i/5),by omega⟩
      rw [coeff_pentagonalSeries_eq_zero ℤ hj, coeff_pentagonalSeries_eq_zero ℤ hne]
      simp
  · have hh : (if n%5 = 1 then coeff n (pentagonalSeries ℤ) else 0) = 0 := by
      split
      next hm =>
        apply coeff_pentagonalSeries_eq_zero
        rintro ⟨i,rfl⟩
        exact h (pent_mod_twentyfive i hm)
      next => rfl
    rw [hh, map_zero]
    cases n with
    | zero => simp
    | succ k =>
      rw [← pow_one (X : (ZMod 5)⟦X⟧), coeff_mul_X_pow, coeff_expand, if_neg (by omega),
        neg_zero]

/-- Modulo 5, the numerator after division by 5 is X^4 E(X^25)^4,
and the denominator is E(X^5). Thus the quotient is X^4 E(X^5)^19. -/
lemma fifth_test (m : ℕ) :
    5 ∣ Fintype.card (Nat.Partition (5*m+4)) ∧
    (25 ∣ Fintype.card (Nat.Partition (5*m+4)) ↔
      coeff m (pentagonalSeries (ZMod 5) ^ 19) = 0) := by
  obtain ⟨B,T,hB,hT,h⟩ := five_dissection
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let E := pentagonalSeries (ZMod 5)
  let Y := expand 5 (by decide) (R:=ZMod 5)
  let φ := PowerSeries.map (Int.castRingHom (ZMod 5))
  have he : Y E * φ T = Y E * (Y (E^19)*X^4) := by
    have h25 : expand 25 (by decide) E = Y (E^5) := by
      rw [frobenius_five]
      exact expand_mul 5 (by decide) 5 (by decide) E
    rw [euler_map, map_pow, fifth_section B hB] at h
    refine h.trans ?_
    change (-(expand 25 (by decide) E * X))^4 = _
    rw [h25, map_pow, map_pow]
    ring
  have hy : Y E ≠ 0 := by
    have h0 : coeff 0 E = 1 := by
      simpa [E,show pentagonal 0 = 0 by decide] using coeff_pentagonalSeries_pentagonal (ZMod 5) 0
    intro heq
    have hh := congrArg (coeff 0) heq
    simp [Y,coeff_expand,h0] at hh
  have hh := congrArg (coeff (5*m+4)) (mul_left_cancel₀ hy he)
  rw [coeff_mul_X_pow, coeff_expand_mul, coeff_map] at hh
  change ((coeff (5*m+4) T : ℤ) : ZMod 5) = _ at hh
  constructor
  · rw [← Int.natCast_dvd_natCast,hT]
    exact dvd_mul_right _ _
  · rw [← Int.natCast_dvd_natCast,hT, ← hh,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega

/-- Euler's isolated pentagonal coefficients force successes of the test
modulo 5 arbitrarily far out. The gap is used only on the earlier pentagonal indices. -/
lemma simple_five_blocks (k : ℕ) (hk : k%5 = 1) :
    ∃ m, k ≤ m ∧ m ≤ pentagonal (k:ℤ) ∧ 5 ∣ Fintype.card (Nat.Partition (5*m+4)) ∧
      ¬ 5^2 ∣ Fintype.card (Nat.Partition (5*m+4)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let N := pentagonal (k:ℤ)
  let E := pentagonalSeries (ZMod 5)
  have hp : (0:ℤ)<k := by omega
  have hn : ¬5 ∣ N := by
    have h : N%5 ≠ 0 := by
      unfold N
      rw [pent_mod_five, if_pos (show (k:ℤ)%5 = 1 by omega)]
      decide
    omega
  have h0 : coeff 0 E = 1 := by
    simpa [E,show pentagonal 0 = 0 by decide] using coeff_pentagonalSeries_pentagonal (ZMod 5) 0
  have ht : E * E^19 = expand 5 (by decide) (E^4) := by
    rw [map_pow, ← frobenius_five]
    ring
  have hh : coeff N (E * E^19) = 0 := by
    rw [ht, coeff_expand, if_neg hn]
  by_contra! hc
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_eq_single N] at hh
  · have h1 : coeff 0 (E^19) = 1 := by
      rw [coeff_zero_eq_constantCoeff,map_pow]
      rw [coeff_zero_eq_constantCoeff] at h0
      rw [h0,one_pow]
    rw [Nat.sub_self,h1,mul_one] at hh
    exact (coeff_pentagonalSeries_eq_zero_iff _).mp hh ⟨k,rfl⟩
  · intro i hi hil
    have hi' : i < N := by have := mem_range.mp hi; omega
    by_cases h : coeff i (pentagonalSeries ℤ) = 0
    · have hz : coeff i E = 0 := by
        unfold E
        rw [← euler_map, coeff_map, h, map_zero]
      rw [hz,zero_mul]
    have hgap : (i:ℤ)+k ≤ N := penta_gap k hp i hi' h
    obtain ⟨hd,he⟩ := fifth_test (N-i)
    have hd' := hc (N-i) (by omega) (by omega) hd
    rw [he.mp hd',mul_zero]
  · simp
lemma prime_exponent (b e : ℕ) (hb : 2 ≤ b) (he : 2 ≤ e) : ∃ a q : ℕ, 2 ≤ a ∧ q.Prime ∧ b^e = a^q := by
  obtain ⟨q,hq,k,hk⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  refine ⟨b^k, q, hb.trans ?_, hq, ?_⟩
  · simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ k by omega)
  · rw [← pow_mul, mul_comm k, ← hk]

lemma simple_factor (m p a q : ℕ) (hp : p.Prime) (hd : p ∣ m) (hs : ¬ p^2 ∣ m) (hq : 2 ≤ q) : m ≠ a^q := by
  rintro rfl
  exact hs (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2) (pow_dvd_pow a hq))

lemma infinite_nonpowers (L : ℕ) :
    ∃ n : ℕ, L < n ∧ 100 < n ∧ ∀ b e : ℕ, 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b^e := by
  obtain ⟨m,hm,_,hd,hs⟩ := simple_five_blocks (5*L+21) (by omega)
  exact ⟨5*m+4,by omega,by omega,fun b e he => simple_factor _ 5 b e (by decide) hd hs he⟩

lemma power_test {m q a r : ℕ} (h : m = a^q) (hr : r.Prime) (hd : q ∣ r-1)
    (hcop : ¬ r ∣ m) : m ^ ((r-1)/q) ≡ 1 [MOD r] := by
  have ha : ¬ r ∣ a := by
    intro hd'
    have hq : q ≠ 0 := by rintro rfl; simp at hd; have := hr.two_le; omega
    exact hcop (h ▸ dvd_pow hd' hq)
  rw [h, ← pow_mul, Nat.mul_div_cancel' hd, ← Nat.totient_prime hr]
  exact Nat.ModEq.pow_totient (hr.coprime_iff_not_dvd.mpr ha).symm

lemma frobenius_prime (r : ℕ) (hr : r.Prime) (F : (ZMod r)⟦X⟧) :
    F^r = expand r hr.ne_zero F := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h := MvPowerSeries.map_frobenius_expand r hr.ne_zero (f:=F)
  rw [ZMod.frobenius_zmod] at h
  exact h.symm.trans (congrFun (PowerSeries.map_id (R:=ZMod r)) _)

lemma frobenius_power (r : ℕ) (hr : r.Prime) (F : (ZMod r)⟦X⟧) (d : ℕ) :
    F^(r^d) = expand (r^d) (pow_ne_zero _ hr.ne_zero) F := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [pow_succ r d]
    rw [pow_mul, ih, PowerSeries.expand_mul _ (pow_ne_zero d hr.ne_zero)
      _ hr.ne_zero, ← frobenius_prime _ hr F, map_pow]

/-- E^(r^d) has no positive terms through degree n in characteristic r.
Consequently E^(r^d-1) agrees with the generating series there. -/
lemma euler_residue (n r d : ℕ) (hr : r.Prime) (hn : n < r^d) :
    coeff n ((pentagonalSeries (ZMod r))^(r^d - 1)) =
      (Fintype.card (Nat.Partition n) : ZMod r) := by
  let φ := PowerSeries.map (Int.castRingHom (ZMod r))
  let P := φ (Nat.Partition.genFun (fun _ _ => (1:ℤ)))
  let F := pentagonalSeries (ZMod r)
  have hprod : F*P=1 := by
    unfold F P
    rw [← euler_map, ← map_mul, pentagonalSeries_mul_genFun, map_one]
  have hφ (i : ℕ) : coeff i P = (Fintype.card (Nat.Partition i) : ZMod r) := by
    simp [P,φ,coeff_map,Nat.Partition.coeff_genFun]
  have h0 : coeff 0 F = 1 := by
    simpa [show pentagonal 0 = 0 by decide] using coeff_pentagonalSeries_pentagonal (ZMod r) 0
  have hp : F^(r^d-1) = F^(r^d)*P := by
    conv_rhs => arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ r^d by omega),pow_succ]
    rw [mul_assoc,hprod,mul_one]
  change coeff n (F^(r^d-1)) = _
  rw [hp, frobenius_power _ hr, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_eq_single 0]
  · simp [coeff_expand, h0, hφ]
  · intro i hi hi0
    have hlt := mem_range.mp hi
    have hd : ¬ r^d ∣ i := fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)
    rw [coeff_expand, if_neg hd, zero_mul]
  · simp

lemma no_sparse_witness {n a q r d : ℕ} (h : Fintype.card (Nat.Partition n) = a^q)
    (hr : r.Prime) (hn : n < r^d) (hd : q ∣ r - 1) :
    let w := coeff n ((pentagonalSeries (ZMod r))^(r^d - 1))
    w = 0 ∨ w^((r-1)/q) = 1 := by
  rw [euler_residue n r d hr hn]
  dsimp only
  by_cases he : r ∣ Fintype.card (Nat.Partition n)
  · exact Or.inl ((ZMod.natCast_eq_zero_iff _ _).mpr he)
  · right
    rw [← Nat.cast_pow, ← Nat.cast_one (R:=ZMod r)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (power_test h hr hd he)

/- The following weighted estimate adapts the cited PartitionGrowth lemmas
to the cardinality in the present statement. -/
open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L51-L73 (via LTS Wiki)
lemma count_size {n : ℕ} (p : Nat.Partition n) :
    ∑ i : Fin n, (p.parts.count (i.val+1)) * (i.val+1) = n := by
  have sub : p.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    have hv := Multiset.mem_toFinset.mp hi
    exact mem_Icc.mpr ⟨p.parts_pos hv,Nat.Partition.le_of_mem_parts hv⟩
  calc
    _ = ∑ i ∈ Icc 1 n, p.parts.count i * i := by
      apply sum_bij (fun i _ => i.val+1)
      · intro i _
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro i hi j hj e
        exact Fin.ext (by omega)
      · intro i hi
        obtain ⟨l,r⟩ := mem_Icc.mp hi
        exact ⟨⟨i-1,by omega⟩,mem_univ _,Nat.sub_add_cancel l⟩
      exact fun _ _ => rfl
    _ = _ := by
      convert! ← p.parts_sum
      rw [Finset.sum_multiset_count]
      apply sum_subset sub
      intro i _ hi
      simp [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L75-L95 (via LTS Wiki)
lemma encode (n : ℕ) :
    ∃ code : Nat.Partition n → Fin n → Fin (n+1), Function.Injective code ∧
      ∀ p, ∑ i : Fin n, (code p i).val * (i.val+1) = n := by
  have ub (p : Nat.Partition n) (i : Fin n) : p.parts.count (i.val+1) < n+1 := by
    have k := single_le_sum (s:=univ) (f:=fun j : Fin n =>
      p.parts.count (j.val+1) * (j.val+1)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [count_size] at k
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans k)
  let c (p : Nat.Partition n) (i : Fin n) : Fin (n+1) := ⟨_,ub p i⟩
  refine ⟨c,?_,fun p => count_size p⟩
  intro p q eq
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro i
  by_cases h : 1 ≤ i ∧ i ≤ n
  · have a : p.parts.count (i-1+1) = q.parts.count (i-1+1) :=
      congrArg Fin.val (congrFun eq (⟨i-1,by omega⟩ : Fin n))
    rwa [Nat.sub_add_cancel h.1] at a
  have miss (x : Nat.Partition n) : i ∉ x.parts :=
    fun m => h ⟨x.parts_pos m,Nat.Partition.le_of_mem_parts m⟩
  simp [Multiset.count_eq_zero.mpr (miss p),Multiset.count_eq_zero.mpr (miss q)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L97-L99 (via LTS Wiki)
lemma decay_one {t : ℝ} (ht : 0 < t) (i : ℕ) :
    Real.exp (-(t*(i+1:ℝ))) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L101-L103 (via LTS Wiki)
lemma geometric_bound {x : ℝ} (hx : 0 ≤ x) (small : x < 1) (n : ℕ) :
    (∑ i ∈ range n, x^i) ≤ 1/(1-x) := by
  simpa using (geom_sum_Ico_le_of_lt_one (m:=0) (n:=n) hx small)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L105-L132 (via LTS Wiki)
lemma exponential_sum (n k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ range n, Real.exp (-(t*(i+1:ℝ)))^(k+1) / (k+1:ℝ))
      ≤ (1/(k+1:ℝ)^2) / t := by
  let u := t*(k+1:ℝ)
  let x := Real.exp (-u)
  have up : 0 < u := by unfold u;positivity
  have xp : 0 < x := Real.exp_pos _
  have small : x < 1 := decay_one ht k
  have swap (i : ℕ) : Real.exp (-(t*(i+1:ℝ)))^(k+1) = x*x^i := by
    unfold x u
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    congr 1
    ring
  have step : x * (1/(1-x)) ≤ 1/u := by
    have le : x * (u+1) ≤ 1 := by
      unfold x
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
      exact Real.add_one_le_exp _
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) up]
    linarith
  simp_rw [swap]
  rw [← sum_div,← mul_sum]
  calc
    _ ≤ (1/u) / (k+1:ℝ) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left (geometric_bound xp.le small n) xp.le).trans step
    _ = _ := by unfold u;rw [div_div,div_div];congr 1;ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L134-L143 (via LTS Wiki)
lemma log_product_bound (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ range n, -Real.log (1-Real.exp (-(t*(i+1:ℝ))))) ≤ (π^2/6)/t := by
  let f (i k : ℕ) := Real.exp (-(t*(i+1:ℝ)))^(k+1) / (k+1:ℝ)
  have term (i : ℕ) (_ : i ∈ range n) :
      HasSum (f i) (-Real.log (1-Real.exp (-(t*(i+1:ℝ))))) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (Real.exp_pos _)]; exact decay_one ht i)
  have series : HasSum (fun k : ℕ => (1:ℝ)/(k+1:ℝ)^2) (π^2/6) := by
    simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two)
  exact hasSum_le (fun k => exponential_sum n k t ht)
    (hasSum_sum (f:=f) term) (series.div_const t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L145-L158 (via LTS Wiki)
lemma weight_count {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (c : α → β → γ) (inj : Function.Injective c)
    (w : β → γ → ℝ) (nw : ∀ i j, 0 ≤ w i j)
    (q : ℝ) (same : ∀ a, (∏ i, w i (c a i)) = q) :
    (Fintype.card α : ℝ) * q ≤ ∏ i, ∑ j, w i j := by
  classical
  let W (x : β → γ) := ∏ i, w i (x i)
  calc
    _ = ∑ a : α, W (c a) := by
      simp only [W,same,sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ x ∈ univ.image c, W x := (sum_image inj.injOn).symm
    _ ≤ ∑ x, W x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => prod_nonneg (fun i _ => nw _ _))
    _ = _ := (Fintype.prod_sum (κ:=fun _ : β => γ) w).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L160-L169 (via LTS Wiki)
lemma fixed_mass {n : ℕ} (t : ℝ) (f : Fin n → Fin (n+1))
    (size : ∑ i, (f i).val * (i.val+1) = n) :
    (∏ i, Real.exp (-(t*(i.val+1:ℝ)))^(f i).val) = Real.exp (-(t*n)) := by
  have mass : (∑ i : Fin n, ((f i).val:ℝ)*(i.val+1:ℝ)) = n := by
    exact_mod_cast size
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  rw [← mass,← neg_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L171-L177 (via LTS Wiki)
lemma row_le (n : ℕ) (t : ℝ) (ht : 0 < t) (i : ℕ) :
    (∑ j : Fin (n+1), Real.exp (-(t*(i+1:ℝ)))^j.val) ≤
      Real.exp (-Real.log (1-Real.exp (-(t*(i+1:ℝ))))) := by
  have small := decay_one ht i
  rw [Real.exp_neg (Real.log _),Real.exp_log (by linarith),
    Fin.sum_univ_eq_sum_range (fun j => Real.exp (-(t*(i+1:ℝ)))^j) (n+1)]
  simpa only [one_div] using geometric_bound (Real.exp_pos _).le small (n+1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L179-L184 (via LTS Wiki)
lemma total_le (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∏ i : Fin n, Real.exp (-Real.log (1-Real.exp (-(t*(i.val+1:ℝ)))))) ≤
      Real.exp ((π^2/6)/t) := by
  let f (i : ℕ) := -Real.log (1-Real.exp (-(t*(i+1:ℝ))))
  rw [← Real.exp_sum,Fin.sum_univ_eq_sum_range f n]
  exact Real.exp_le_exp.mpr (log_product_bound n t ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L186-L207 (via LTS Wiki)
lemma partition_weight_bound (n : ℕ) (t : ℝ) (ht : 0 < t)
    (α : Type) [Fintype α] (code : α → Fin n → Fin (n+1)) (inj : Function.Injective code)
    (size : ∀ p, ∑ i : Fin n, (code p i).val * (i.val+1) = n) :
    (Fintype.card α : ℝ) * Real.exp (-(t*n)) ≤ Real.exp ((π^2/6)/t) := by
  let w (i : Fin n) (j : Fin (n+1)) :=
    Real.exp (-(t*(i.val+1:ℝ)))^j.val
  have exact_weight (p) : (∏ i, w i (code p i)) = Real.exp (-(t*n)) := fixed_mass t _ (size p)
  let term (i : ℕ) := -Real.log (1-Real.exp (-(t*(i+1:ℝ))))
  calc
    _ ≤ ∏ i, ∑ j, w i j :=
      weight_count code inj w (fun i j => pow_nonneg (Real.exp_pos (-(t*(i.val+1:ℝ)))).le j.val) (Real.exp (-(t*n))) exact_weight
    _ ≤ ∏ i : Fin n, Real.exp (term i.val) := by
      apply Finset.prod_le_prod
      · intro i _
        apply Finset.sum_nonneg
        intro j _
        unfold w
        positivity
      · intro i _
        unfold w term
        exact row_le n t ht i.val
    _ ≤ _ := total_le n t ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L209-L228 (via LTS Wiki)
lemma bound (n : ℕ) (pos : 0 < n) :
    (Fintype.card (Nat.Partition n):ℝ) ≤ Real.exp (π * Real.sqrt (2*(n:ℝ)/3)) := by
  have hn : (0:ℝ)<n := by exact_mod_cast pos
  let u := Real.sqrt (2*(n:ℝ)/3)
  have up : 0 < u := by unfold u; positivity
  have us : u^2 = 2*(n:ℝ)/3 := Real.sq_sqrt (by positivity)
  let t := π*u / (2*n)
  have tp : 0 < t := by unfold t; positivity
  have eq : (π^2/6)/t = π*u - t*n := by
    unfold t
    have hp := Real.pi_pos
    field_simp
    nlinarith
  obtain ⟨code,inj,size⟩ := encode n
  have h := partition_weight_bound n t tp (Nat.Partition n) code inj size
  rw [eq,Real.exp_sub,Real.exp_neg] at h
  rw [div_eq_mul_inv] at h
  exact le_of_mul_le_mul_right h
    (inv_pos.mpr (Real.exp_pos (t*n)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/OeisA41.noPowerPartitionNumber.R1.H3.R2.lean#L232-L254 (via LTS Wiki)
lemma power_bound (n b p r : ℕ) (hn : 0 < n)
    (lower : 2^r ≤ b) (power : b^p = Fintype.card (Nat.Partition n)) :
    (r*p)^2 < 14*n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lower' : (2:ℝ)^(r*p) ≤ (Fintype.card (Nat.Partition n):ℝ) := by
    rw [pow_mul,← power]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast lower) _
  have ex : Real.exp (((r*p:ℕ):ℝ) * Real.log 2) ≤ Real.exp (π * Real.sqrt (2*(n:ℝ)/3)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact lower'.trans (bound n hn)
  have root := Real.exp_le_exp.mp ex
  have sqr := pow_le_pow_left₀ (show 0 ≤ ((r*p:ℕ):ℝ) * Real.log 2 by positivity) root 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at sqr
  have c : π^2 * (2/3) < 14 * (Real.log 2)^2 := by
    have pi := Real.pi_lt_d4
    have lg := Real.log_two_gt_d9
    nlinarith [Real.pi_pos]
  have res : (((r*p:ℕ):ℝ))^2 < 14*(n:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (Real.log 2))
    nlinarith only [sqr,mul_lt_mul_of_pos_right c hn']
  exact_mod_cast res
lemma base_size (n b q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (poweq : Fintype.card (Nat.Partition n) = b^q) :
    b < 2^(Nat.sqrt (14*n) / q + 1) := by
  by_contra! h
  have hh := power_bound n b q _ hn h poweq.symm
  rw [sq] at hh
  have h1 := Nat.le_sqrt.mpr (le_of_lt hh)
  have h2 := (Nat.le_div_iff_mul_le hq).mpr h1
  omega

lemma exponent_size (n b q : ℕ) (hn : 0 < n) (hb : 2 ≤ b)
    (poweq : Fintype.card (Nat.Partition n) = b^q) : q^2 < 14*n := by
  simpa using power_bound n b q 1 hn (by simpa using hb) poweq.symm

lemma valuation_test {m q a : ℕ} (h : m = a^q) (p : ℕ) :
    q ∣ m.factorization p := by
  rw [h, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

lemma unit_part_pow (a q : ℕ) :
    a^q / 2^((a^q).factorization 2) = (a / 2^(a.factorization 2))^q := by
  rw [Nat.div_pow (Nat.ordProj_dvd _ _), Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    mul_comm q, pow_mul]

/-- The odd part of a base is a unit modulo each power of two. -/
lemma digit_rule (x q c h : ℕ) (hx : x.Coprime 2) (he : q*c ≡ 1 [MOD 2^h]) :
    (x^q)^c ≡ x [MOD 2^(h+1)] := by
  have hp : x^(2^h) ≡ 1 [MOD 2^(h+1)] := by
    simpa [Nat.totient_prime_pow_succ Nat.prime_two] using
      Nat.ModEq.pow_totient (hx.pow_right (h+1))
  have reduce (v : ℕ) : x^v ≡ x^(v % 2^h) [MOD 2^(h+1)] := by
    conv_lhs => arg 2; rw [← Nat.mod_add_div v (2^h)]
    rw [pow_add x, pow_mul x]
    simpa using (hp.pow (v / 2^h)).mul_left (x^(v%2^h))
  rw [← pow_mul]
  apply (reduce (q*c)).trans
  rw [show q*c%2^h = 1%2^h from he]
  simpa only [pow_one] using (reduce 1).symm

lemma low_digits {n q a : ℕ} (hpos : 0 < n) (ha : 2 ≤ a) (hq : 0 < q)
    (h : Fintype.card (Nat.Partition n) = a^q) (k c : ℕ)
    (he : q*c ≡ 1 [MOD 2^k]) :
    let M := Fintype.card (Nat.Partition n)
    let u := M / 2 ^ M.factorization 2
    u^c % 2^(k+1) < 2^(Nat.sqrt (14*n) / q + 1) := by
  have hbound := base_size n a q hpos hq h
  dsimp only
  rw [h, unit_part_pow]
  have hu := (Nat.coprime_ordCompl Nat.prime_two (show a ≠ 0 by omega)).symm
  have hres := digit_rule _ q c k hu he
  unfold Nat.ModEq at hres
  rw [hres]
  exact lt_of_le_of_lt (Nat.mod_le _ _) ((Nat.ordCompl_le _ _).trans_lt hbound)

lemma fifth_filter {n a q : ℕ} (he : Fintype.card (Nat.Partition n) = a^q)
    (hq : 2 ≤ q) (hn : n%5 = 4) :
    coeff (n/5) ((pentagonalSeries (ZMod 5))^19) = 0 := by
  obtain ⟨hd,h⟩ := fifth_test (n/5)
  rw [show 5*(n/5)+4 = n by omega] at h hd
  apply h.mp
  by_contra hbad
  exact simple_factor _ _ a q (by decide : Nat.Prime 5) hd hbad hq he

lemma square_unit {n a : ℕ} (ha : 2 ≤ a) (h : n = a^2) :
    (n / 2^(n.factorization 2)) % 8 = 1 := by
  rw [h,unit_part_pow, Nat.pow_mod]
  let u := a / 2 ^ a.factorization 2
  have ho : Odd u := Nat.coprime_two_right.mp
    (Nat.coprime_ordCompl Nat.prime_two (by omega : a ≠ 0)).symm
  obtain ⟨j,hj⟩ := ho
  change (u % 8)^2 % 8 = 1
  have hr : u%8 = 1 ∨ u%8 = 3 ∨ u%8 = 5 ∨ u%8 = 7 := by omega
  rcases hr with hr|hr|hr|hr <;> rw [hr]

theorem main : H1 → H2 → OMA.R_mo_315828_R1_H2_R1.H2 := by
  intro h1 h2 n b e hn hb he hpow
  obtain ⟨a,q,ha,hq,heq⟩ := prime_exponent b e hb he
  have hp := hpow.trans heq
  have hv := fifth_filter hp hq.two_le
  rcases eq_or_lt_of_le hq.two_le with hq2|hq2
  · subst q
    obtain ⟨r,d,hr,h13,hd,hw,hne⟩ := h1 n hn hv
      (fun p _ _ => valuation_test hp p) (square_unit ha hp)
      (fun _ hr _ hdiv hcop => power_test hp hr hdiv hcop)
    have hr2 : 2 ∣ r-1 := by
      obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by omega)
      omega
    exact hne ((no_sparse_witness hp hr hd hr2).resolve_left hw)
  · obtain ⟨k,c,_,_,_,hc,hbit⟩ := h2 n q hn hq hq2
      (exponent_size n a q (by omega) ha hp) hv (fun p _ _ => valuation_test hp p)
      (fun _ hr _ hdiv hcop => power_test hp hr hdiv hcop)
    exact (low_digits (by omega) ha hq.pos hp k c hc).not_ge hbit

end OMA.R_mo_315828_R1_H2_R1_H2_R1
