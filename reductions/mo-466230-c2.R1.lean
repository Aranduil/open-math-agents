import OMAStatements.S_mo_466230_c2

-- Reduction mo-466230-c2.R1 of Bateman-Horn-type generalization of the Goldbach conjecture
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_466230_c2_R1

open Finset
open scoped Pointwise Classical
open OMA.S_mo_466230_c2 (good)

-- We use the second moment approach to the Schnirelmann basis theorem.
-- The lower estimate concerns a single input. The upper estimate concerns
-- a box of triples and contains no hypothesis about prime values.
-- Local variance controls the difference between the exact survival
-- probability for a triple and the fourth power of the single-input density.
-- The common-divisor condition only enters when removing the shift.
-- For the classical prime case see Nathanson, A Generalization of the
-- Goldbach-Shnirel'man Theorem, https://www.theoryofnumbers.com/melnathanson/pdfs/nath1987-60.pdf

-- The one-variable lower estimate on prime values. P contains the primes up to √t.
-- The extra residue condition on W omits prime values equal to small sieving primes.
def H1 : Prop :=
  ∀ S : Finset (Polynomial ℤ), S.Nonempty →
    (∀ a : ℤ, S ≠ {Polynomial.X + Polynomial.C a}) →
    (∀ f ∈ S, 0 < f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ f ∈ S, ¬ (p : ℤ) ∣ f.eval a) →
    (∀ d : ℕ, 1 < d → ∃ n : ℕ, good S n ∧ ¬ d ∣ n) →
    ∃ C M : ℕ, ∀ t : ℕ, M ≤ t →
      let P := (range (t+1)).filter (fun p => p.Prime ∧ p^2 ≤ t)
      ∀ R : (p : ℕ) → Finset (ZMod p),
        (∀ p ∈ P, ∀ a : ZMod p, a ∈ R p ↔
          ∀ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval a ≠ 0) →
        let W := (Ioc 0 t).filter (fun n => good S n ∧ ∀ p ∈ P, (n : ZMod p) ∈ R p)
        t * (∏ p ∈ P, (R p).card) ≤ C * W.card * ∏ p ∈ P, p

-- A three-dimensional upper sieve for boundedly many forbidden residues.
-- The fourth form is a+b-c, so the exact count of surviving triples mod p is E(R p).
def H2 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ C M : ℕ, ∀ t : ℕ, M ≤ t →
    let P := (range (t+1)).filter (fun p => p.Prime ∧ p^2 ≤ t)
    ∀ R : (p : ℕ) → Finset (ZMod p),
      (∀ p ∈ P, 0 < (R p).card ∧ p ≤ (R p).card + D) →
      ∀ W : Finset ℕ, W ⊆ Ioc 0 t →
        (∀ n ∈ W, ∀ p ∈ P, (n : ZMod p) ∈ R p) →
        W.addEnergy W * (∏ p ∈ P, p)^3 ≤
          C * t^3 * ∏ p ∈ P, (R p).addEnergy (R p)

-- Finite Euler bound. Split off the multiples of one prime at a time.
lemma harmonic_product (m : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    let A := (Icc 1 m).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → q ∈ P)
    (∑ n ∈ A, (n : ℝ)⁻¹) * (∏ p ∈ P, ((p : ℝ)-1)) ≤ ∏ p ∈ P, (p : ℝ) := by
  induction P using Finset.induction_on with
  | empty =>
    intro A
    have hsub : A ⊆ {1} := by
      intro n hn
      by_contra h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by simpa using h)
      have := (mem_filter.mp hn).2 p hp hd
      simp at this
    have hl := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹)
      hsub (by intros; positivity)
    simpa using hl
  | @insert p P hnp ih =>
    intro A
    let B := (Icc 1 m).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → q ∈ P)
    let U := A.filter (fun n => p ∣ n)
    let V := A.filter (fun n => ¬ p ∣ n)
    let w := fun n : ℕ => (n : ℝ)⁻¹
    have hp' := hp p (mem_insert_self _ _)
    have hpos := hp'.pos
    have hV : V ⊆ B := by
      intro n hn
      obtain ⟨hn,hno⟩ := mem_filter.mp hn
      obtain ⟨hn,hq⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hn, fun q hqr hqd => ?_⟩
      exact (mem_insert.mp (hq q hqr hqd)).resolve_left (by rintro rfl; contradiction)
    have hu : U.image (fun n => n/p) ⊆ A := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      obtain ⟨hn,hpn⟩ := mem_filter.mp hn
      obtain ⟨hn,hq⟩ := mem_filter.mp hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      have he : n/p*p = n := Nat.div_mul_cancel hpn
      have hd : n/p ∣ n := ⟨p,he.symm⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans h2⟩,
        fun q hqr hqd => hq q hqr (dvd_trans hqd hd)⟩
      exact Nat.div_pos (Nat.le_of_dvd h1 hpn) hpos
    have hinj : Set.InjOn (fun n => n/p) (U : Set ℕ) := by
      intro x hx y hy h
      have ex := Nat.div_mul_cancel (show p ∣ x from (mem_filter.mp hx).2)
      have ey := Nat.div_mul_cancel (show p ∣ y from (mem_filter.mp hy).2)
      exact ex.symm.trans ((congrArg (· * p) h).trans ey)
    have hU : (p : ℝ) * (∑ n ∈ U, w n) ≤ ∑ n ∈ A, w n := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := w) hu (by intros; unfold w; positivity))
      rw [sum_image hinj, mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro x hx
      have he := Nat.div_mul_cancel (show p ∣ x from (mem_filter.mp hx).2)
      have hcast : (x : ℝ) = ((x/p : ℕ) : ℝ) * p := by exact_mod_cast he.symm
      unfold w
      rw [hcast, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hV' := sum_le_sum_of_subset_of_nonneg (f := w) hV (by intros; unfold w; positivity)
    have hsplit : ∑ n ∈ U, w n + ∑ n ∈ V, w n = ∑ n ∈ A, w n :=
      sum_filter_add_sum_filter_not A (fun n => p ∣ n) w
    have hstep : (∑ n ∈ A, w n) * (p-1 : ℝ) ≤ p * ∑ n ∈ B, w n := by
      nlinarith only [hU, mul_le_mul_of_nonneg_left hV' (Nat.cast_nonneg p : (0:ℝ) ≤ p),
        congrArg (fun z : ℝ => p*z) hsplit]
    have hpP : ∀ q ∈ P, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    have hposP : 0 ≤ ∏ q ∈ P, ((q : ℝ)-1) :=
      prod_nonneg fun q h => sub_nonneg.mpr (by exact_mod_cast (hpP q h).pos)
    rw [prod_insert hnp, prod_insert hnp, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hstep hposP).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hpP) (by positivity)

lemma density_log (m : ℕ) :
    Real.log m * ∏ p ∈ m.primesLE, ((p : ℝ)-1) ≤ ∏ p ∈ m.primesLE, (p : ℝ) := by
  have hp : ∀ p ∈ m.primesLE, Nat.Prime p := fun p h => (Nat.mem_primesLE.mp h).2
  have h := harmonic_product m m.primesLE hp
  have hf : ((Icc 1 m).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → q ∈ m.primesLE)) =
      Icc 1 m := by
    apply filter_true_of_mem
    intro n hn q hq hd
    obtain ⟨hn,h⟩ := mem_Icc.mp hn
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans h, hq⟩
  dsimp only at h
  rw [hf] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right
  · simpa [harmonic_eq_sum_Icc] using log_le_harmonic_floor (m : ℝ) (Nat.cast_nonneg _)
  · exact prod_nonneg fun p h => sub_nonneg.mpr (by exact_mod_cast (hp p h).pos)

-- Chebyshev on (sqrt(t), t/2] suffices for any fixed translate of X.
-- Related prime count estimate in the proof library
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a064337.R1.H2.R1.H2.lean#L34
lemma count_interval {t w : ℕ} (hm : 65536 ≤ t.sqrt)
    (hw : (t/2).primeCounting ≤ w + t.sqrt) :
    (t : ℝ) ≤ 64 * w * Real.log t.sqrt := by
  let n := t/2
  let m := t.sqrt
  change 65536 ≤ m at hm
  have hm2 : m^2 ≤ t := Nat.le_sqrt'.mp le_rfl
  have ht : 4 ≤ t := by nlinarith
  have hn : 1 < n := by unfold n; omega
  have htn : t ≤ 3*n := by unfold n; omega
  have hnm : n+1 ≤ m^3 := by
    have hm' : t < (m+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    apply le_trans (show n+1 ≤ t by unfold n; omega)
    exact hm'.le.trans (by nlinarith [Nat.mul_le_mul_right (m^2) (show 4 ≤ m by omega)])
  have hm' : (65536 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hmn : (m : ℝ)^2 ≤ t := by exact_mod_cast hm2
  have hlog : Real.log m ≤ m / 128 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ)/256 by positivity)
    rw [Real.log_div hmpos.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 by norm_num)]
  have hl : Real.log ((n : ℝ)+1) ≤ 3 * Real.log m := by
    have he : (n : ℝ)+1 ≤ (m : ℝ)^3 := by exact_mod_cast hnm
    simpa [Real.log_pow] using Real.log_le_log (by positivity) he
  have hnl : Real.log n ≤ 3 * Real.log m :=
    (Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hn)) (by linarith :
      (n : ℝ) ≤ (n : ℝ)+1)).trans hl
  have hc := (div_le_iff₀ (Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n))).mp
    (Chebyshev.pi_ge n)
  have hw' : (n.primeCounting : ℝ) ≤ (w : ℝ) + m := by exact_mod_cast hw
  have hsmall : 3 * Real.log m * ((m : ℝ)+1) ≤ (t : ℝ) / 16 := by
    nlinarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (m : ℝ)+1 by positivity)]
  have hmul := mul_le_mul hw' hnl (Real.log_natCast_nonneg n) (by positivity)
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htn' : (t : ℝ) ≤ 3 * n := by exact_mod_cast htn
  change (t : ℝ) ≤ 64 * w * Real.log m
  linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma shift_bound (a : ℤ) (t : ℕ) (ht : (65536+a.natAbs)^2 ≤ t)
    (R : ∀ p : ℕ, Finset (ZMod p))
    (hR : ∀ p ∈ t.sqrt.primesLE, ∀ x : ZMod p, x ∈ R p ↔ x + (a : ZMod p) ≠ 0) :
    let W := (Ioc 0 t).filter (fun n => good {Polynomial.X + Polynomial.C a} n ∧
      ∀ p ∈ t.sqrt.primesLE, (n : ZMod p) ∈ R p)
    t * (∏ p ∈ t.sqrt.primesLE, (R p).card) ≤
      64 * W.card * ∏ p ∈ t.sqrt.primesLE, p := by
  intro W
  let m := t.sqrt
  have hm : 65536 + a.natAbs ≤ m := Nat.le_sqrt'.mpr ht
  have hm2 : m^2 ≤ t := Nat.le_sqrt'.mp le_rfl
  have hmt : 2*m ≤ t := by nlinarith [show 2 ≤ m by omega]
  have hinj : ((t/2).primesLE.filter (fun q => m < q)).card ≤ W.card := by
    refine card_le_card_of_injOn (fun q : ℕ => ((q : ℤ)-a).toNat) ?_ ?_
    · intro q hq
      obtain ⟨hq, hmq⟩ := mem_filter.mp hq
      obtain ⟨hqt, hprime⟩ := Nat.mem_primesLE.mp hq
      let n := ((q : ℤ)-a).toNat
      have hn : 0 < n ∧ n ≤ t := by unfold n; omega
      have he : (n : ℤ) + a = q := by unfold n; omega
      refine mem_filter.mpr ⟨mem_Ioc.mpr hn, ⟨hn.1, ?_⟩, ?_⟩
      · intro f hf
        rw [mem_singleton.mp hf]
        exact ⟨q, hprime, by simpa [n] using he⟩
      · intro p hp
        rw [hR p hp]
        have he' : (n : ZMod p) + (a : ZMod p) = (q : ℤ) := by
          simpa using congrArg (fun u : ℤ => (u : ZMod p)) he
        change (n : ZMod p) + (a : ZMod p) ≠ 0
        rw [he']
        intro hz
        have hpd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
        have hpd' : p ∣ q := by exact_mod_cast hpd
        obtain ⟨hpm,hpp⟩ := Nat.mem_primesLE.mp hp
        have := (Nat.dvd_prime hprime).mp hpd'
        have := hpp.two_le
        change p ≤ m at hpm
        omega
    · intro q hq r hr he
      have hq' : m < q := (mem_filter.mp hq).2
      have hr' : m < r := (mem_filter.mp hr).2
      change ((q : ℤ)-a).toNat = ((r : ℤ)-a).toNat at he
      omega
  have hcount : (t/2).primeCounting ≤ W.card + m := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← card_filter_add_card_filter_not (fun q => m < q)]
    apply Nat.add_le_add hinj
    have hsub : ((t/2).primesLE.filter (fun q => ¬m < q)) ⊆ Ioc 0 m := by
      intro q hq
      obtain ⟨hq,h⟩ := mem_filter.mp hq
      exact mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hq).2.pos, le_of_not_gt h⟩
    simpa using card_le_card hsub
  have hlog := count_interval (by unfold m at hm; omega) hcount
  have hres : ∀ p ∈ m.primesLE, ((R p).card : ℝ) = p - 1 := by
    intro p hp
    let _ : NeZero p := ⟨(Nat.mem_primesLE.mp hp).2.ne_zero⟩
    have he : R p = univ.erase (- (a : ZMod p)) := by
      ext x
      simp [hR p hp, ← eq_neg_iff_add_eq_zero]
    rw [he, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      Nat.cast_sub (Nat.mem_primesLE.mp hp).2.pos, Nat.cast_one]
  have he := prod_congr (s₁ := m.primesLE) rfl hres
  have hbound : (t : ℝ) * ∏ p ∈ m.primesLE, ((R p).card : ℝ) ≤
      64 * (W.card : ℝ) * ∏ p ∈ m.primesLE, (p : ℝ) := by
    apply (mul_le_mul_of_nonneg_right hlog (prod_nonneg (fun _ _ => Nat.cast_nonneg _))).trans
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (density_log m) (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact hbound

lemma all_counts (h : H1) (S : Finset (Polynomial ℤ)) (hs : S.Nonempty)
    (hf : ∀ f ∈ S, 0 < f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff)
    (ha : ∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ f ∈ S, ¬ (p : ℤ) ∣ f.eval a)
    (hg : ∀ d : ℕ, 1 < d → ∃ n : ℕ, good S n ∧ ¬ d ∣ n) :
    ∃ C M : ℕ, ∀ t : ℕ, M ≤ t →
      let P := (range (t+1)).filter (fun p => p.Prime ∧ p^2 ≤ t)
      ∀ R : (p : ℕ) → Finset (ZMod p),
        (∀ p ∈ P, ∀ a : ZMod p, a ∈ R p ↔
          ∀ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval a ≠ 0) →
        let W := (Ioc 0 t).filter (fun n => good S n ∧ ∀ p ∈ P, (n : ZMod p) ∈ R p)
        t * (∏ p ∈ P, (R p).card) ≤ C * W.card * ∏ p ∈ P, p := by
  by_cases hshift : ∃ a : ℤ, S = {Polynomial.X + Polynomial.C a}
  · obtain ⟨a,rfl⟩ := hshift
    refine ⟨64, (65536 + a.natAbs)^2, ?_⟩
    intro t ht
    have hP : (range (t+1)).filter (fun p => p.Prime ∧ p^2 ≤ t) = t.sqrt.primesLE := by
      ext p
      simp only [mem_filter, mem_range, Nat.mem_primesLE, Nat.le_sqrt']
      constructor
      · exact fun h => ⟨h.2.2,h.2.1⟩
      · intro h
        exact ⟨by nlinarith [h.1, h.2.two_le], h.2, h.1⟩
    rw [hP]
    intro P R hR
    apply shift_bound a t ht R
    intro p hp x
    simpa using hR p hp x
  · exact h S hs (fun a he => hshift ⟨a,he⟩) hf ha hg

-- An integral version of the Bernoulli inequality used to majorize
-- the local correction by a power of p²/(p²-1).
lemma geom_bound (q B : ℕ) :
    q ^ B * (q+1+B) ≤ (q+1)^B * (q+1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    calc
      q^(B+1) * (q+1+(B+1)) ≤ (q+1) * (q^B * (q+1+B)) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (q^B * (B+1))]
      _ ≤ (q+1) * ((q+1)^B * (q+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

-- For fixed sum s, at most D of the possible first entries fail.
lemma local_fiber {p D : ℕ} [NeZero p] {R : Finset (ZMod p)}
    (hD : p ≤ R.card + D) (s : ZMod p) :
    let m := ((R ×ˢ R).filter (fun z => z.1 + z.2 = s)).card
    m ≤ R.card ∧ R.card ≤ m + D := by
  let V := (R ×ˢ R).filter (fun z => z.1 + z.2 = s)
  let G := R.filter (fun a => s-a ∈ R)
  change V.card ≤ R.card ∧ R.card ≤ V.card + D
  constructor
  · refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      exact (mem_product.mp (mem_filter.mp hx).1).1
    · intro x hx y hy he
      have h1 : x.1 + x.2 = s := (mem_filter.mp hx).2
      have h2 : y.1 + y.2 = s := (mem_filter.mp hy).2
      rw [he] at h1
      exact Prod.ext he (add_left_cancel (h1.trans h2.symm))
  have hg : G.card ≤ V.card := by
    refine card_le_card_of_injOn (fun a => (a,s-a)) ?_ ?_
    · intro a ha
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, by simp⟩
    · exact fun _ _ _ _ h => congrArg Prod.fst h
  have hb : (R \ G).card ≤ (univ \ R).card := by
    refine card_le_card_of_injOn (fun a => s-a) ?_ ?_
    · intro a ha
      obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => hna (mem_filter.mpr ⟨ha,h⟩)⟩
    · exact fun _ _ _ _ h => sub_right_injective h
  have eq₁ := card_sdiff_add_card_eq_card (show G ⊆ R from filter_subset _ _)
  have eq₂ := card_sdiff_add_card_eq_card (subset_univ R)
  rw [card_univ, ZMod.card] at eq₂
  omega

-- Each fiber size differs from |R| by at most D. Sum the squared
-- deviations and recenter at the mean to bound the additive energy.
lemma local_variance {p D : ℕ} [NeZero p] {R : Finset (ZMod p)}
    (hD : p ≤ R.card + D) :
    p * R.addEnergy R ≤ R.card ^ 4 + p^2 * D^2 := by
  let m := fun s : ZMod p => ((R ×ˢ R).filter (fun z => z.1 + z.2 = s)).card
  have sum_m : ∑ s, m s = R.card * R.card := by
    simpa [m] using sum_card_fiberwise_eq_card_filter (R ×ˢ R) univ
      (fun z => z.1 + z.2)
  have sum_m2 : ∑ s, (m s)^2 = R.addEnergy R := (addEnergy_eq_sum_sq R R).symm
  have hv : ∑ s, ((m s)^2 + R.card^2) ≤ ∑ s, (2*R.card*(m s) + D^2) := by
    apply sum_le_sum
    intro s _
    obtain ⟨h1,h2⟩ := local_fiber hD s
    change m s ≤ R.card at h1
    change R.card ≤ m s + D at h2
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le h1
    have hed : e ≤ D := by omega
    rw [he]
    nlinarith [Nat.pow_le_pow_left hed 2]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_m, sum_m2, sum_const,
      sum_const, card_univ, ZMod.card, smul_eq_mul, smul_eq_mul] at hv
  have hsq : 2*p*R.card^3 ≤ R.card^4 + p^2*R.card^2 := by
    nlinarith [Nat.mul_le_mul_right (R.card^2) (show 2*p*R.card ≤ R.card^2 + p^2 by
      nlinarith [sq_nonneg ((R.card : ℤ) - p)])]
  nlinarith [Nat.mul_le_mul_left p hv]

lemma local_factor {p D : ℕ} [NeZero p] {R : Finset (ZMod p)}
    (hr : 0 < R.card) (hD : p ≤ R.card + D) :
    let B := (D+1)^4 * D^2
    (p^2-1)^B * (p * R.addEnergy R) ≤ (p^2)^B * R.card^4 := by
  let B := (D+1)^4 * D^2
  have h : p ≤ (D+1)*R.card := by
    have := Nat.le_mul_of_pos_right D hr
    rw [Nat.add_mul, one_mul]
    omega
  have h1 : p^2 * (p * R.addEnergy R) ≤ (p^2+B)*R.card^4 := by
    calc
      _ ≤ p^2 * (R.card^4 + p^2 * D^2) := Nat.mul_le_mul_left _ (local_variance hD)
      _ = p^2 * R.card^4 + p^4 * D^2 := by ring
      _ ≤ p^2 * R.card^4 + ((D+1)*R.card)^4 * D^2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 4)) _
      _ = _ := by unfold B; ring
  have hpos : 0 < p^2 := pow_pos (NeZero.pos p) _
  have hg := geom_bound (p^2-1) B
  rw [Nat.sub_add_cancel hpos] at hg
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = (p^2-1)^B * (p^2 * (p * R.addEnergy R)) := by ring
    _ ≤ (p^2-1)^B * ((p^2+B)*R.card^4) := Nat.mul_le_mul_left _ h1
    _ = ((p^2-1)^B * (p^2+B))*R.card^4 := by ring
    _ ≤ ((p^2)^B * p^2)*R.card^4 := Nat.mul_le_mul_right _ hg
    _ = _ := by ring

-- The product of p²/(p²-1) over any finite set of integers ≥ 2 is at most 2.
lemma telescoping (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p^2) ≤ 2 * ∏ p ∈ s, (p^2-1) := by
  have h : ∀ n : ℕ, 1 ≤ n → ∀ u : Finset ℕ, (∀ p ∈ u, 2 ≤ p ∧ p ≤ n) →
      (n+1) * (∏ p ∈ u, p^2) ≤ 2 * n * ∏ p ∈ u, (p^2-1) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro _ u hu
      by_cases hn : n = 0
      · have hempty : u = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have := hu x hx
          omega
        simp [hempty, hn]
      by_cases hmem : n+1 ∈ u
      · have hprev := ih (by omega) (u.erase (n+1)) (by
          intro p hp
          obtain ⟨hne,hp⟩ := mem_erase.mp hp
          have := hu p hp
          omega)
        rw [← mul_prod_erase u (fun p => p^2) hmem,
            ← mul_prod_erase u (fun p => p^2-1) hmem]
        rw [show (n+1)^2-1 = n*(n+2) by
          rw [show (n+1)^2 = n*(n+2)+1 by ring, Nat.add_sub_cancel]]
        nlinarith only [Nat.mul_le_mul_left ((n+1)*(n+2)) hprev]
      · have hprev := ih (by omega) u (by
          intro p hp
          have hne : p ≠ n+1 := by rintro rfl; contradiction
          have := hu p hp
          omega)
        apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
        have hn' : (n+1+1)*n ≤ (n+1)*(n+1) := by nlinarith
        nlinarith only [Nat.mul_le_mul_left (n+1+1) hprev,
          Nat.mul_le_mul_right (2 * ∏ p ∈ u, (p^2-1)) hn']
  let n := s.sup id + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hh := h n hn s (fun p hp => ⟨hs p hp, Nat.le_succ_of_le (le_sup (f := id) hp)⟩)
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith [Nat.zero_le (∏ p ∈ s, p^2)]

lemma energy_product {D : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (R : ∀ p : ℕ, Finset (ZMod p))
    (hR : ∀ p ∈ P, 0 < (R p).card ∧ p ≤ (R p).card + D) :
    (∏ p ∈ P, p) * (∏ p ∈ P, (R p).addEnergy (R p)) ≤
      2^((D+1)^4 * D^2) * (∏ p ∈ P, (R p).card)^4 := by
  let B := (D+1)^4 * D^2
  have hpos : 0 < (∏ p ∈ P, (p^2-1))^B := by
    apply pow_pos
    apply prod_pos
    intro p h
    have := (hp p h).two_le
    have : 1 < p^2 := by nlinarith
    omega
  have hcomp :
      (∏ p ∈ P, (p^2-1)^B * (p * (R p).addEnergy (R p))) ≤
       ∏ p ∈ P, (p^2)^B * (R p).card^4 := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p h
    let _ : NeZero p := ⟨(hp p h).ne_zero⟩
    exact local_factor (hR p h).1 (hR p h).2
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow P 4 (fun p => (R p).card), prod_pow, prod_pow] at hcomp
  apply Nat.le_of_mul_le_mul_left _ hpos
  apply hcomp.trans
  have ht := Nat.pow_le_pow_left (telescoping P (fun p h => (hp p h).two_le)) B
  rw [mul_pow] at ht
  apply (Nat.mul_le_mul_right _ ht).trans_eq
  rw [Nat.mul_comm (2^B), Nat.mul_assoc]

lemma residue_bounds (S : Finset (Polynomial ℤ)) (p : ℕ) (hp : p.Prime)
    (h : ∃ a : ℤ, ∀ f ∈ S, ¬ (p : ℤ) ∣ f.eval a) :
    ∃ R : Finset (ZMod p),
      (∀ a : ZMod p, a ∈ R ↔ ∀ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval a ≠ 0) ∧
      0 < R.card ∧ p ≤ R.card + ∑ f ∈ S, f.natDegree := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let valid := fun a : ZMod p => ∀ f ∈ S, (f.map φ).eval a ≠ 0
  let R := univ.filter valid
  obtain ⟨a,ha⟩ := h
  have hgood : valid (φ a) := by
    intro f hf
    rw [Polynomial.eval_map_apply]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (ha f hf)
  refine ⟨R, fun x => ?_, card_pos.mpr ⟨φ a, mem_filter.mpr ⟨mem_univ _,hgood⟩⟩, ?_⟩
  · simp [R, valid, φ]
  let Z := fun f : Polynomial ℤ => univ.filter fun x : ZMod p => (f.map φ).eval x = 0
  have hz : ∀ f ∈ S, (Z f).card ≤ f.natDegree := by
    intro f hf
    have hne : f.map φ ≠ 0 := by
      intro he
      apply hgood f hf
      simp [he]
    apply le_trans _ (Polynomial.natDegree_map_le (p := f) (f := φ))
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    exact (Polynomial.mem_roots hne).mpr (mem_filter.mp hx).2
  have hs : univ \ R ⊆ S.biUnion Z := by
    intro x hx
    have hbad : ¬valid x := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold valid at hbad
    push Not at hbad
    obtain ⟨f,hf,hx⟩ := hbad
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hbound := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum hz))
  have he := card_sdiff_add_card_eq_card (subset_univ R)
  rw [card_univ, ZMod.card] at he
  omega

lemma check_residues (S : Finset (Polynomial ℤ))
    (hadm : ∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ f ∈ S, ¬ (p : ℤ) ∣ f.eval a)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∃ R : ∀ p : ℕ, Finset (ZMod p),
      (∀ p ∈ P, ∀ a : ZMod p, a ∈ R p ↔ ∀ f ∈ S,
        (f.map (Int.castRingHom (ZMod p))).eval a ≠ 0) ∧
      ∀ p ∈ P, 0 < (R p).card ∧ p ≤ (R p).card + ∑ f ∈ S, f.natDegree := by
  choose! R h₁ h₂ using fun p h => residue_bounds S p (hp p h) (hadm p (hp p h))
  exact ⟨R,h₁,h₂⟩

-- Combine the lower count, upper sieve and local product comparison
-- with Cauchy-Schwarz. Positivity of the local factors permits cancellation.
lemma sumset_bound {W : Finset ℕ} {t V Q Y C F G : ℕ}
    (ht : 0 < t) (hv : 0 < V)
    (hcount : t * V ≤ C * W.card * Q)
    (hsieve : W.addEnergy W * Q^3 ≤ F * t^3 * Y)
    (hlocal : Q * Y ≤ G * V^4) :
    t ≤ (C^4 * F * G) * (W+W).card := by
  have he : W.card^4 ≤ (W+W).card * W.addEnergy W := by
    simpa only [show W.card^4 = W.card^2 * W.card^2 by ring]
      using le_card_add_mul_addEnergy W W
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^3 * V^4 by positivity)
  calc
    _ = (t*V)^4 := by ring
    _ ≤ (C*W.card*Q)^4 := Nat.pow_le_pow_left hcount 4
    _ = C^4 * W.card^4 * Q^4 := by ring
    _ ≤ C^4 * ((W+W).card * W.addEnergy W) * Q^4 := by gcongr
    _ = (C^4 * (W+W).card * Q) * (W.addEnergy W * Q^3) := by ring
    _ ≤ (C^4 * (W+W).card * Q) * (F * t^3 * Y) := Nat.mul_le_mul_left _ hsieve
    _ = (C^4 * (W+W).card * F * t^3) * (Q * Y) := by ring
    _ ≤ (C^4 * (W+W).card * F * t^3) * (G * V^4) := Nat.mul_le_mul_left _ hlocal
    _ = _ := by ring

lemma rep_append {P : ℕ → Prop} {a b k l : ℕ}
    (ha : ∃ w : List ℕ, w.length ≤ k ∧ w.sum = a ∧ ∀ i ∈ w, P i)
    (hb : ∃ w : List ℕ, w.length ≤ l ∧ w.sum = b ∧ ∀ i ∈ w, P i) :
    ∃ w : List ℕ, w.length ≤ k+l ∧ w.sum = a+b ∧ ∀ i ∈ w, P i := by
  obtain ⟨v, hv, ev, pv⟩ := ha
  obtain ⟨w, hw, ew, pw⟩ := hb
  refine ⟨v ++ w, by simpa using Nat.add_le_add hv hw, by simp [ev,ew], ?_⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (pv i) (pw i)

lemma first_diff {P : ℕ → Prop}
    (hp : ∀ d : ℕ, 1 < d → ∃ n : ℕ, P n ∧ ¬ d ∣ n) :
    ∃ d : ℕ, 0 < d ∧ ∃ a b : List ℕ, a.sum + d = b.sum ∧
      (∀ x ∈ a, P x) ∧ (∀ x ∈ b, P x) := by
  obtain ⟨n, hn, h⟩ := hp 2 (by decide)
  have hn0 : n ≠ 0 := fun he => h (he ▸ dvd_zero _)
  exact ⟨n, Nat.pos_of_ne_zero hn0, [], [n], by simp, by simp, by simpa using hn⟩

lemma scale_list {P : ℕ → Prop} {a : List ℕ} (ha : ∀ x ∈ a, P x) (u : ℕ) :
    ∃ w : List ℕ, w.sum = a.sum * u ∧ ∀ x ∈ w, P x := by
  induction u with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ u ih =>
    obtain ⟨w, ew, pw⟩ := ih
    refine ⟨w ++ a, by simp [ew, Nat.mul_succ], ?_⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (pw i) (ha i)

-- If d is the least positive difference of list sums, every input
-- is a multiple of d, since its remainder would be another difference.
lemma adjacent_sums {P : ℕ → Prop}
    (hp : ∀ d : ℕ, 1 < d → ∃ n : ℕ, P n ∧ ¬ d ∣ n) :
    ∃ a b : List ℕ, a.sum + 1 = b.sum ∧
      (∀ x ∈ a, P x) ∧ (∀ x ∈ b, P x) := by
  have ex := first_diff hp
  let d := Nat.find ex
  obtain ⟨hd, a, b, e, ha, hb⟩ := Nat.find_spec ex
  change a.sum + d = b.sum at e
  change 0 < d at hd
  suffices d = 1 by exact ⟨a, b, by omega, ha, hb⟩
  by_contra h
  obtain ⟨n, hn, hnd⟩ := hp d (by omega)
  obtain ⟨v, ev, pv⟩ := scale_list hb (n / d)
  obtain ⟨w, ew, pw⟩ := scale_list ha (n / d)
  have lt : d ≤ n % d := by
    refine Nat.find_min' ex ⟨Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hnd),
      v, n :: w, ?_, pv, ?_⟩
    · rw [List.sum_cons, ev, ew, ← e, Nat.add_mul]
      have := Nat.div_add_mod n d
      omega
    · simpa using And.intro hn pw
  exact (Nat.mod_lt n hd).not_ge lt

-- Related Schnirelmann basis statement in the proof library
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/mo-405241.lean#L403
-- Here all density inequalities use natural numbers and a finite number of additions.
-- Cut at a member a of T and count the translate of B in the final gap.
lemma tail_count {T B : ℕ → Prop} {a n : ℕ} (ha : 0 < a) (han : a ≤ n)
    (ht : T a) (h : ∀ y, B y → T (a+y)) :
    ((Ioc 0 (a-1)).filter T).card + 1 + ((Ioc 0 (n-a)).filter B).card ≤
      ((Ioc 0 n).filter T).card := by
  let U := insert a ((Ioc 0 (a-1)).filter T)
  let V := ((Ioc 0 (n-a)).filter B).image (fun x => a+x)
  have hU : ∀ x ∈ U, (0 < x ∧ x ≤ a) ∧ T x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨⟨ha, le_rfl⟩, ht⟩
    obtain ⟨hx, htx⟩ := mem_filter.mp hx
    obtain ⟨hx, hy⟩ := mem_Ioc.mp hx
    exact ⟨⟨hx, by omega⟩, htx⟩
  have hV : ∀ x ∈ V, (a < x ∧ x ≤ n) ∧ T x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hy, hby⟩ := mem_filter.mp hy
    obtain ⟨hy, hny⟩ := mem_Ioc.mp hy
    exact ⟨by constructor <;> omega, h y hby⟩
  have hd : Disjoint U V := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (hV x hy).1.1.not_ge (hU x hx).1.2
  have hsub : U ∪ V ⊆ (Ioc 0 n).filter T := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨⟨p,q⟩,r⟩ := hU x hx
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p, q.trans han⟩, r⟩
    · obtain ⟨⟨p,q⟩,r⟩ := hV x hx
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.trans p, q⟩, r⟩
  have hc := card_le_card hsub
  have hn : a ∉ (Ioc 0 (a-1)).filter T := by
    intro hh
    have := (mem_Ioc.mp (mem_filter.mp hh).1).2
    omega
  rw [card_union_of_disjoint hd, show U.card = _ from card_insert_of_notMem hn,
      show V.card = _ from card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)] at hc
  exact hc

-- Each gap of length r contributes at least r/K new elements.
lemma grow_count {S B T : ℕ → Prop} {K : ℕ} (hS : S 0) (hB : B 0)
    (hadd : ∀ x, S x → ∀ y, B y → T (x+y))
    (hden : ∀ n, n ≤ K * ((Ioc 0 n).filter B).card) (n : ℕ) :
    n + K * ((Ioc 0 n).filter S).card ≤
      K * ((Ioc 0 n).filter T).card + ((Ioc 0 n).filter S).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let s := (Ioc 0 n).filter S
    by_cases hs : s.Nonempty
    · let a := s.max' hs
      obtain ⟨ha, hsa⟩ := mem_filter.mp (show a ∈ s from max'_mem _ _)
      obtain ⟨hp, hn⟩ := mem_Ioc.mp ha
      have hs' : s = insert a ((Ioc 0 (a-1)).filter S) := by
        ext x
        constructor
        · intro hx
          have hxa : x ≤ a := le_max' s x hx
          obtain ⟨hx, hsx⟩ := mem_filter.mp hx
          have hx0 := (mem_Ioc.mp hx).1
          by_cases he : x = a
          · exact mem_insert.mpr (.inl he)
          · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx0, by omega⟩, hsx⟩))
        · intro hx
          rcases mem_insert.mp hx with rfl | hx
          · exact max'_mem _ _
          obtain ⟨hx, hsx⟩ := mem_filter.mp hx
          obtain ⟨hx, hx'⟩ := mem_Ioc.mp hx
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx, by omega⟩, hsx⟩
      have hna : a ∉ (Ioc 0 (a-1)).filter S := by
        intro hh
        have := (mem_Ioc.mp (mem_filter.mp hh).1).2
        omega
      have hcard : ((Ioc 0 n).filter S).card = ((Ioc 0 (a-1)).filter S).card + 1 := by
        change s.card = _
        rw [hs', card_insert_of_notMem hna]
      have ht : T a := by simpa using hadd a hsa 0 hB
      have htail := Nat.mul_le_mul_left K (tail_count hp hn ht (hadd a hsa))
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at htail
      have hpre := ih (a-1) (by omega)
      have hlast := hden (n-a)
      rw [hcard, Nat.mul_add, Nat.mul_one]
      omega
    · have he : (Ioc 0 n).filter S = ∅ := not_nonempty_iff_eq_empty.mp hs
      have hsub : (Ioc 0 n).filter B ⊆ (Ioc 0 n).filter T := by
        intro x hx
        obtain ⟨hx, hbx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, by simpa using hadd 0 hS x hbx⟩
      rw [he, card_empty, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
      exact (hden n).trans (Nat.mul_le_mul_left K (card_le_card hsub))

-- Up to density one half, every addition gains at least n/(2K).
lemma half_full {R : ℕ → ℕ → Prop} {K : ℕ} (hK : 0 < K)
    (h0 : ∀ i, R i 0)
    (hs : ∀ i x, R i x → ∀ y, R 1 y → R (i+1) (x+y))
    (hden : ∀ n, n ≤ K * ((Ioc 0 n).filter (R 1)).card) (n : ℕ) :
    n ≤ 2 * ((Ioc 0 n).filter (R K)).card := by
  let c := fun i => ((Ioc 0 n).filter (R i)).card
  have h : ∀ i ≤ K, i * n ≤ 2 * (K * c i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hg : n + K * c i ≤ K * c (i+1) + c i :=
        grow_count (h0 i) (h0 1) (hs i) hden n
      have hsub : c i ≤ c (i+1) := by
        apply card_le_card
        intro x hx
        obtain ⟨hx,hr⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, by simpa using hs i x hr 0 (h0 1)⟩
      by_cases he : n ≤ 2 * c i
      · calc
          (i+1) * n ≤ K * (2 * c (i+1)) := Nat.mul_le_mul hi (by omega)
          _ = 2 * (K * c (i+1)) := by ring
      · have hprev := ih (by omega)
        rw [Nat.succ_mul]
        omega
  have hh := h K le_rfl
  rw [← Nat.mul_left_comm] at hh
  exact Nat.le_of_mul_le_mul_left hh hK

lemma reflect_sum {S : ℕ → Prop} {n : ℕ} (h0 : S 0)
    (h : n ≤ 2 * ((Ioc 0 n).filter S).card) :
    ∃ a b, S a ∧ S b ∧ a+b = n := by
  let U := insert 0 ((Ioc 0 n).filter S)
  let V := U.image (fun x => n-x)
  have hu : ∀ x ∈ U, x ≤ n ∧ S x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨Nat.zero_le _, h0⟩
    obtain ⟨hx, hs⟩ := mem_filter.mp hx
    exact ⟨(mem_Ioc.mp hx).2, hs⟩
  have hv : V.card = U.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have h1 := (hu x hx).1
    have h2 := (hu y hy).1
    change n-x = n-y at he
    omega
  have hsub : U ∪ V ⊆ range (n+1) := by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with hx | hx
    · exact Nat.lt_succ_of_le (hu x hx).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      omega
  have hle := card_le_card hsub
  rw [card_range] at hle
  have hcard : U.card = ((Ioc 0 n).filter S).card + 1 :=
    card_insert_of_notMem (by simp)
  have hi := card_union_add_card_inter U V
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U ∩ V).card by omega)
  obtain ⟨hx, hvx⟩ := mem_inter.mp hx
  obtain ⟨y, hy, he⟩ := mem_image.mp hvx
  have := (hu y hy).1
  exact ⟨x, y, (hu x hx).2, (hu y hy).2, by omega⟩

-- Use a fixed offset per summand, provided by two adjacent list sums.
lemma basis_of_pairs {P : ℕ → Prop}
    (hp : ∀ d : ℕ, 1 < d → ∃ n : ℕ, P n ∧ ¬ d ∣ n)
    (hpos : ∀ n, P n → 0 < n)
    (hpair : ∃ C M : ℕ, ∀ t : ℕ, M ≤ t →
      let A := (Ioc 0 t).filter P
      t ≤ C * (A + A).card) :
    ∃ k N : ℕ, ∀ m : ℕ, N < m → ∃ parts : List ℕ,
      parts.length ≤ k ∧ parts.sum = m ∧ ∀ n ∈ parts, P n := by
  obtain ⟨C, M, hc⟩ := hpair
  obtain ⟨v, w, e, pv, pw⟩ := adjacent_sums hp
  let L := v.length + w.length + 2
  let D := v.sum
  let R : ℕ → ℕ → Prop := fun i n => ∃ u : List ℕ,
    u.length ≤ i * L ∧ u.sum = n + i * D ∧ ∀ x ∈ u, P x
  have h01 : R 1 0 := ⟨v, by simp [L]; omega, by simp [D], pv⟩
  have h11 : R 1 1 := ⟨w, by simp [L]; omega, by simp [D, Nat.add_comm, e], pw⟩
  have hplus : ∀ i j x, R i x → ∀ y, R j y → R (i+j) (x+y) := by
    intro i j x hx y hy
    unfold R at hx hy ⊢
    rw [Nat.add_mul, Nat.add_mul, show x+y+(i*D+j*D) = x+i*D+(y+j*D) by ring]
    exact rep_append hx hy
  have h0 : ∀ i, R i 0 := by
    intro i
    induction i with
    | zero => exact ⟨[], by simp, by simp, by simp⟩
    | succ i ih => exact hplus i 1 0 ih 0 h01
  let K := 3*C + 2*M + 2
  have hk : 0 < K := by unfold K; omega
  have hden : ∀ n, n ≤ K * ((Ioc 0 n).filter (R 1)).card := by
    intro n
    by_cases hsmall : n ≤ K
    · by_cases hn : n = 0
      · simp [hn]
      have hmem : 1 ∈ (Ioc 0 n).filter (R 1) :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide, by omega⟩, h11⟩
      exact hsmall.trans (Nat.le_mul_of_pos_right K (card_pos.mpr ⟨1,hmem⟩))
    let t := n/2
    have ht : M ≤ t := by unfold K at hsmall; unfold t; omega
    let A := (Ioc 0 t).filter P
    have hsub : A + A ⊆ (Ioc 0 n).filter (R 1) := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      obtain ⟨ha, pa⟩ := mem_filter.mp ha
      obtain ⟨hb, pb⟩ := mem_filter.mp hb
      have hta := (mem_Ioc.mp ha).2
      have htb := (mem_Ioc.mp hb).2
      have hpa := hpos a pa
      refine mem_filter.mpr ⟨mem_Ioc.mpr (by unfold t at hta htb; constructor <;> omega), ?_⟩
      refine ⟨a :: b :: v, by simp [L], by simp [D, Nat.add_assoc], ?_⟩
      simpa using And.intro pa (And.intro pb pv)
    calc
      n ≤ 3 * t := by unfold t; omega
      _ ≤ 3 * (C * (A + A).card) := Nat.mul_le_mul_left 3 (hc t ht)
      _ = (3*C) * (A + A).card := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul (by unfold K; omega) (card_le_card hsub)
  refine ⟨(K+K)*L, (K+K)*D, ?_⟩
  intro m hm
  obtain ⟨a,b,ha,hb,he⟩ := reflect_sum (h0 K)
    (half_full hk h0 (fun i => hplus i 1) hden (m-(K+K)*D))
  have hr := hplus K K a ha b hb
  unfold R at hr
  rw [he, Nat.sub_add_cancel hm.le] at hr
  exact hr

theorem main : H1 → H2 → type_of% @OMA.S_mo_466230_c2.main := by
  intro h₁ h₂ S hf ha hg
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    refine ⟨1, 0, fun m hm => ⟨[m], by simp, by simp, ?_⟩⟩
    simpa [good] using hm
  apply basis_of_pairs hg (fun n hn => hn.1)
  let D := ∑ f ∈ S, f.natDegree
  obtain ⟨C,M,hC⟩ := all_counts h₁ S hS hf ha hg
  obtain ⟨F,N,hF⟩ := h₂ D (sum_pos (fun f h => (hf f h).1) hS)
  refine ⟨C^4 * F * 2^((D+1)^4 * D^2), M+N+1, ?_⟩
  intro t ht
  let P := (range (t+1)).filter (fun p => p.Prime ∧ p^2 ≤ t)
  have hp : ∀ p ∈ P, p.Prime := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨R,he,hr⟩ := check_residues S ha P hp
  let W := (Ioc 0 t).filter (fun n => good S n ∧ ∀ p ∈ P, (n : ZMod p) ∈ R p)
  have hsw : W ⊆ (Ioc 0 t).filter (good S) := by
    intro n hn
    obtain ⟨hn,hw⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,hw.1⟩
  have hcount := hC t (by omega) R he
  have hsieve := hF t (by omega) R hr W (filter_subset _ _)
    (fun _ hn => (mem_filter.mp hn).2.2)
  have hprod := energy_product P hp R hr
  have hv : 0 < ∏ p ∈ P, (R p).card := prod_pos fun p h => (hr p h).1
  have hb := sumset_bound (by omega : 0 < t) hv hcount hsieve hprod
  apply hb.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨a, h1, b, h2, rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨a, hsw h1, b, hsw h2, rfl⟩

end OMA.R_mo_466230_c2_R1
