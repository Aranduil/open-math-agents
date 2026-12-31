import OMAStatements.S_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074
import Mathlib

-- Credit: @Qwert-ly
namespace OMA.R_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074_R1

open MvPolynomial

/-!
## Positive nonsquares in two variables

The final section gives two tasks that together are equivalent to the question. H1 asks for
coverage away from multiples of four. H2 is a finite test for adjoining
a single quadruple. The converse is proved in steps_iff.

* The progression and binary norm arguments apply before any degree bound.
  In particular modular_surjectivity applies to a full candidate.
* For degree at most two, affine drift, the nonsplit norm obstruction and
  prime probes for split products exhaust the normal forms.
* Counting small values by parallel lines forces representations outside
  large boxes and off any prescribed finite set of rays or lines. The
  resulting directions constrain the highest homogeneous part.
* The last obstruction rules out affine dependence in any nonzero
  nonnegative integral direction. For nonlinear slopes a resultant gives
  uniform spacing on the rows that survive a congruence test.

Except where explicitly stated, the obstructions use only the weaker
coverage in H1. No sign condition is imposed on the other outputs.
-/

/-! ### Arithmetic progressions and square avoidance -/

theorem between_squares {n s : ℤ} (hs : 0 ≤ s) (h : s^2 < n) (h' : n < (s+1)^2) :
    ¬ IsSquare n := by
  rintro ⟨t, rfl⟩
  by_cases ht : |t| ≤ s
  · have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this
    nlinarith
  · have := pow_le_pow_left₀ (by omega : 0 ≤ s+1) (by omega : s+1 ≤ |t|) 2
    rw [sq_abs] at this
    nlinarith

/-- Every residue class contains positive nonsquares above any prescribed bound. -/
theorem nonsquare_in_progression (m r B : ℤ) (hm : m ≠ 0) :
    ∃ n : ℤ, B < n ∧ 0 < n ∧ ¬ IsSquare n ∧ m ∣ n - r := by
  have hm' : 1 ≤ m^2 := by have : 0 < m^2 := sq_pos_of_ne_zero hm; omega
  let a := r + m^2 * (r^2+1)
  have ha : 0 < a := by
    unfold a
    nlinarith [sq_nonneg (r+1), mul_nonneg (sub_nonneg.mpr hm') (by positivity : 0 ≤ r^2+1)]
  let s := m^2 * (a + |B| + 1)
  have hs : a + |B| + 1 ≤ s := by
    unfold s
    exact le_mul_of_one_le_left (by positivity) hm'
  have hb := le_abs_self B
  have hb0 := abs_nonneg B
  refine ⟨s^2 + a, by nlinarith, by positivity,
    between_squares (s := s) (by omega) (by omega) (by nlinarith), ?_⟩
  exact ⟨m^3 * (a + |B| + 1)^2 + m * (r^2+1), by dsimp [s, a]; ring⟩

theorem modular_surjectivity (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (M r B : ℤ) (hM : 0 < M) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ B < eval ![x,y] P ∧ eval ![x,y] P ≡ r [ZMOD M] := by
  obtain ⟨n,hb,hn,hs,h⟩ := nonsquare_in_progression M r B hM.ne'
  obtain ⟨x,y,hx,hy,e⟩ := cover n hn hs
  exact ⟨x,y,hx,hy,e.symm ▸ hb, by rw [e]; exact (Int.modEq_iff_dvd.mpr h).symm⟩


theorem affine_ray_square {n c : ℤ} (hn : 1 < n) (hc : c ≠ 0) (hd : c ∣ n-1) :
    ∃ t k : ℤ, 0 ≤ t ∧ 0 < k ∧ n+c*t = k^2 := by
  obtain ⟨a,ha⟩ := hd
  have ca : 0 < c*a := by omega
  rcases lt_or_gt_of_ne hc with hneg|hpos
  · have : a < 0 := by
      by_contra! h'
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le h')) ca
    exact ⟨-a,1,by omega,by decide,by linear_combination ha⟩
  · have hap : 0 < a := by
      by_contra! h'
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le h')) ca
    exact ⟨a+c*a^2,1+c*a,by positivity,by positivity,by linear_combination ha⟩

section Coverage

variable {f : ℤ → ℤ → ℤ}
  (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n)
  (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → f x y ≠ k^2)

include cover in
theorem test_progression (m r B : ℤ) (hm : m ≠ 0) (hr : ¬ 4 ∣ r) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ B < f x y ∧ m ∣ f x y - r := by
  obtain ⟨n,hb,hn,hs,h⟩ := nonsquare_in_progression (4*m) r B (by simpa using hm)
  have h4 : (4 : ℤ) ∣ n - r := dvd_trans (dvd_mul_right _ _) h
  obtain ⟨x,y,hx,hy,e⟩ := cover n hn (by omega) hs
  exact ⟨x,y,hx,hy,by rw [e]; exact hb,by rw [e]; exact dvd_trans (dvd_mul_left _ _) h⟩

include cover in
theorem test_residue (m r : ℤ) (hm : ¬ 4 ∣ m) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ m ∣ f x y - r := by
  by_cases hr : 4 ∣ r
  · obtain ⟨x,y,hx,hy,_,h⟩ := test_progression cover m (r+m) 0 (by omega) (by omega)
    exact ⟨x,y,hx,hy,by rw [show f x y - r = f x y - (r+m) + m by ring]; exact dvd_add h (dvd_refl m)⟩
  · obtain ⟨x,y,hx,hy,_,h⟩ := test_progression cover m r 0 (by omega) hr
    exact ⟨x,y,hx,hy,h⟩

include cover avoid in
/-- Any constant increment along a ray of the quadrant must vanish. A negative
increment reaches 1, and a positive one reaches an arbitrarily large square. -/
theorem no_drift (u v c : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (shift : ∀ x y t : ℤ, f (x+u*t) (y+v*t) = f x y + c*t) : c = 0 := by
  by_contra hc
  obtain ⟨x,y,hx,hy,h,⟨a,ha⟩⟩ := test_progression cover c 1 1 hc (by decide)
  obtain ⟨t,k,ht,hk,he⟩ := affine_ray_square h hc ⟨a,ha⟩
  exact avoid _ _ k (by nlinarith [mul_nonneg hu ht] : 0 < x+u*t)
    (by nlinarith [mul_nonneg hv ht] : 0 < y+v*t) hk ((shift x y t).trans he)

end Coverage

/-! ### A local test for an integral binary norm -/

/-- A nontrivial squarefree positive number is a nonresidue at arbitrarily
large primes congruent to 1 modulo 4. Isolate an odd prime factor by CRT. -/
theorem squarefree_nonresidue {n : ℕ} (hf : Squarefree n) (hn : 1 < n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % 4 = 1 ∧ jacobiSym n p = -1 := by
  by_cases ht : n = 2
  · subst n
    obtain ⟨p,hB,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq B
      (q := 8) (a := 5) (by decide) (by decide)
    have h8 : p % 8 = 5 := Nat.mod_eq_of_modEq he (by decide)
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨p,hB,hp,by omega,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
    push_cast
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨q,hq,hq2,hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n := by
    by_cases hd : 2 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      refine ⟨q,hq,?_,dvd_mul_of_dvd_right hqk 2⟩
      rintro rfl
      exact Nat.squarefree_iff_prime_squarefree.mp hf 2 Nat.prime_two
        (mul_dvd_mul_left 2 hqk)
    · obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact ⟨q,hq,fun e => hd (e ▸ hqn),hqn⟩
  obtain ⟨m,rfl⟩ := hqn
  have : Fact q.Prime := ⟨hq⟩
  have ho := hq.odd_of_ne_two hq2
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hqm : q.Coprime (4*m) :=
    (show q.Coprime 4 from ho.coprime_two_right.pow_right 2).mul_right
      (Nat.coprime_of_squarefree_mul hf)
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  have hzq : z.val.Coprime q := by
    rw [Nat.coprime_comm,hq.coprime_iff_not_dvd]
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff z.val q).mpr h
    rw [ZMod.natCast_zmod_val] at h0
    exact hz ⟨0,by simp [h0]⟩
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder hqm z.val 1
  have hco : a.Coprime (q * (4*m)) := by
    apply Nat.Coprime.mul_right
    · unfold Nat.Coprime
      rw [ha.gcd_eq]
      exact hzq
    · unfold Nat.Coprime
      rw [hb.gcd_eq, Nat.gcd_one_left]
  have hq0 := hq.pos
  obtain ⟨p,hB,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (by positivity : q * (4*m) ≠ 0) hco
  have hpq := (he.of_dvd (dvd_mul_right q (4*m))).trans ha
  have hpm := (he.of_dvd (dvd_mul_left (4*m) q)).trans hb
  have hp4 : p % 4 = 1 := Nat.mod_eq_of_modEq (hpm.of_dvd (dvd_mul_right 4 m)) (by decide)
  have hjm : jacobiSym m p = 1 := by
    rw [jacobiSym.mod_right' m (Nat.odd_iff.mpr (by omega : p % 2 = 1)),
      Nat.mod_eq_of_modEq hpm (by omega), jacobiSym.one_right]
  have hjq : jacobiSym q p = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hp4,
      ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff p z.val q).mpr hpq,ZMod.natCast_zmod_val]
    exact hz
  refine ⟨p,hB,hp,hp4,?_⟩
  rw [Nat.cast_mul,jacobiSym.mul_left,hjq,hjm,mul_one]

theorem large_nonresidue {d : ℤ} (hd : ¬ IsSquare d) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ jacobiSym d p = -1 := by
  have hd0 : d ≠ 0 := fun h => hd ⟨0,by simp [h]⟩
  obtain ⟨n,b,he,hf⟩ := Nat.sq_mul_squarefree d.natAbs
  have hb : b ≠ 0 := by rintro rfl; simp at he; omega
  have hab : |d| = (b:ℤ)^2 * n := by rw [← Int.natCast_natAbs, ← he]; push_cast; rfl
  have hsq (p : ℕ) (hp : p.Prime) (hpb : b < p) : jacobiSym ((b:ℤ)^2) p = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    apply legendreSym.sq_one'
    push_cast
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hpb.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) h)
  by_cases hn : n = 1
  · rw [hn,Nat.cast_one,mul_one] at hab
    have hneg : d < 0 := by
      by_contra! h
      rw [abs_of_nonneg h] at hab
      exact hd ⟨b,by rw [hab,sq]⟩
    rw [abs_of_neg hneg,neg_eq_iff_eq_neg] at hab
    obtain ⟨p,hB,hp,he'⟩ := Nat.forall_exists_prime_gt_and_modEq (B+b)
      (q := 4) (a := 3) (by decide) (by decide)
    have h4 : p % 4 = 3 := Nat.mod_eq_of_modEq he' (by decide)
    refine ⟨p,by omega,hp,?_⟩
    rw [hab,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega : p % 2 = 1)),
      ZMod.χ₄_nat_three_mod_four h4,hsq p hp (by omega),mul_one]
  have hn0 := hf.ne_zero
  obtain ⟨p,hB,hp,h4,hj⟩ := squarefree_nonresidue hf (by omega) (B+b)
  have hj' : jacobiSym |d| p = -1 := by
    rw [hab,jacobiSym.mul_left,hsq p hp (by omega),hj,one_mul]
  refine ⟨p,by omega,hp,?_⟩
  rcases le_or_gt 0 d with h|h
  · rwa [abs_of_nonneg h] at hj'
  · rw [abs_of_neg h,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega : p % 2 = 1)),
      ZMod.χ₄_nat_one_mod_four h4,one_mul] at hj'
    exact hj'

section Local

variable {f : ℤ → ℤ → ℤ}
  (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n)

include cover in
theorem simple_prime_value (a b : ℤ) (ha : a ≠ 0) (p : ℕ) (hp : p.Prime)
    (hbig : a.natAbs + 2 < p) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (p:ℤ) ∣ a*f x y+b ∧ ¬ (p:ℤ)^2 ∣ a*f x y+b := by
  have hc : IsCoprime a (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < a.natAbs) h
    omega
  obtain ⟨u,v,e⟩ := hc.pow_right (n := 2)
  have hop : Odd (p:ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
  have h4 : ¬ (4:ℤ) ∣ (p:ℤ)^2 := by
    have := Int.odd_iff.mp (hop.pow (n := 2))
    omega
  obtain ⟨x,y,hx,hy,w,hw⟩ := test_residue cover ((p:ℤ)^2) ((p-b)*u) h4
  have hv : a*f x y+b = p + (p:ℤ)^2 * (a*w - (p-b)*v) := by
    linear_combination a * hw + ((p:ℤ)-b) * e
  refine ⟨x,y,hx,hy,?_,?_⟩ <;> rw [hv]
  · exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  · intro h
    have h' : (p:ℤ)^2 ∣ (p:ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp h
    have h'' : p^2 ∣ p := by exact_mod_cast h'
    have := Nat.le_of_dvd hp.pos h''
    nlinarith [hp.two_le]

include cover in
/-- An affine transform of the values cannot be contained in a nonsplit
binary norm, even with completely arbitrary integral coordinate functions. -/
theorem norm_obstruction (a b d : ℤ) (ha : a ≠ 0)
    (norm : ∀ x y : ℤ, 0 < x → 0 < y → ∃ u v : ℤ, a*f x y+b = u^2-d*v^2) :
    IsSquare d := by
  by_contra hd
  obtain ⟨p,hB,hp,hj⟩ := large_nonresidue hd (a.natAbs+2)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,hx,hy,h,h'⟩ := simple_prime_value cover a b ha p hp hB
  obtain ⟨u,v,e⟩ := norm x y hx hy
  rw [e] at h h'
  obtain ⟨hu,hv⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj h
  exact h' (dvd_sub (pow_dvd_pow_of_dvd hu 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv 2) d))

end Local

/-! ### Density on the three residue classes -/

open Finset

/-- There are at least 3k² − 2k required values up to 4k². -/
theorem required_card (k : ℕ) (S : Finset ℤ)
    (hits : ∀ n : ℤ, 0 < n → n ≤ 4*(k:ℤ)^2 → ¬ 4 ∣ n → ¬ IsSquare n → n ∈ S) :
    3*k^2 ≤ S.card + 2*k := by
  let A := (Icc (1:ℤ) ((k:ℤ)^2)).image (fun i => 4*i)
  let B := (Icc (1:ℤ) (2*(k:ℤ))).image (fun i => i^2)
  have sub : Icc 1 (4*(k:ℤ)^2) ⊆ S ∪ A ∪ B := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    by_cases h : 4 ∣ n
    · obtain ⟨t,rfl⟩ := h
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨t,mem_Icc.mpr (by omega),rfl⟩))))
    by_cases hs : IsSquare n
    · obtain ⟨t,rfl⟩ := hs
      have ht : |t|^2 = t*t := by rw [sq_abs,sq]
      have ht0 : 1 ≤ |t| := by
        have h0 := abs_pos.mpr (by rintro rfl; norm_num at hl : t ≠ 0)
        omega
      have ht1 : |t| ≤ 2*(k:ℤ) := by
        by_contra! h'
        nlinarith
      exact mem_union.mpr (.inr (mem_image.mpr ⟨|t|,mem_Icc.mpr ⟨ht0,ht1⟩,ht⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (hits _ (by omega) hu h hs))))
  have a : A.card ≤ k^2 := by
    refine card_image_le.trans ?_
    simp [Int.card_Icc]
  have b : B.card ≤ 2*k := by
    refine card_image_le.trans ?_
    simp [Int.card_Icc]
  have t := (card_le_card sub).trans (card_union_le _ _)
  have r := card_union_le S A
  have c : (Icc 1 (4*(k:ℤ)^2)).card = 4*k^2 := by
    rw [Int.card_Icc,add_sub_cancel_right,show 4*(k:ℤ)^2 = ((4*k^2:ℕ):ℤ) by norm_cast, Int.toNat_natCast]
  omega

theorem triangle_bound (R : ℕ) :
    ((range (R+1)).biUnion fun s => antidiagonal s).card * 2 ≤ (R+1)*(R+2) := by
  apply le_trans (Nat.mul_le_mul_right 2 card_biUnion_le)
  simp only [Finset.Nat.card_antidiagonal, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, mul_one, add_mul, sum_range_id_mul_two, Nat.add_sub_cancel]
  exact le_of_eq (by ring)

section Density

variable {f : ℤ → ℤ → ℤ}
  (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n)

include cover in
/-- Some required values escape the whole triangle x+y ≤ 2k+C.
The statement concerns every representation of the same value. -/
theorem escape_triangle (C : ℕ) :
    ∃ k : ℕ, C < k ∧ ∃ n : ℤ, 0 < n ∧ n ≤ 4*(k:ℤ)^2 ∧ ¬ 4 ∣ n ∧ ¬ IsSquare n ∧
      (∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n) ∧
      ∀ x y : ℤ, 0 < x → 0 < y → f x y = n → 2*(k:ℤ) + C < x+y := by
  let k := 10*(C+1)
  let R := 2*k+C
  let T := (range (R+1)).biUnion fun s => antidiagonal s
  let S := T.image (fun z => f z.1 z.2)
  refine ⟨k,by unfold k; omega,?_⟩
  by_contra! he
  have hcard : 3*k^2 ≤ S.card + 2*k := by
    apply required_card
    intro n hn hu h4 hs
    obtain ⟨x,y,hx,hy,hf,ht⟩ := he n hn hu h4 hs (cover n hn h4 hs)
    refine mem_image.mpr ⟨(x.toNat,y.toNat), mem_biUnion.mpr
      ⟨x.toNat+y.toNat,mem_range.mpr (by unfold R; omega),mem_antidiagonal.mpr rfl⟩,?_⟩
    simpa only [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le] using hf
  have h1 : S.card ≤ T.card := card_image_le
  have h2 : T.card * 2 ≤ (R+1)*(R+2) := triangle_bound R
  have h3 : (R+1)*(R+2) + 4*k < 6*k^2 := by unfold R k; nlinarith
  omega

include cover in
/-- In particular even a quadratic lower bound, with the sharp leading
coefficient one and arbitrary linear error, is impossible on positive values. -/
theorem no_triangular_growth (L : ℤ) (hL : 0 ≤ L)
    (growth : ∀ x y : ℤ, 0 < x → 0 < y → 0 < f x y →
      (x+y)^2 - L*(x+y) - L ≤ f x y) : False := by
  obtain ⟨k,_,n,hn,hu,_,_,⟨x,y,hx,hy,e⟩,all⟩ := escape_triangle cover (L.toNat+1)
  have ht := all x y hx hy e
  have hg := growth x y hx hy (by omega)
  have h1 : 0 ≤ x+y-2*(k:ℤ)-L-1 := by omega
  nlinarith [mul_nonneg h1 (by positivity : 0 ≤ x+y+2*(k:ℤ)),Int.natCast_nonneg k]

end Density

/-! ### Affine products

For a product Df+C of two independent affine factors, choose a square r²
with K = Dr²+C positive. We force Dn+C = Kp for unbounded primes p,
where n is a required value congruent to r² modulo K times the squared
determinant. One affine factor is then bounded. Along its level line we can
move inside the quadrant to a square, with no appeal to a bound on inputs.
-/

theorem prime_once {p t : ℤ} (hp : Prime p) (ht : ¬ p ∣ t) :
    ¬ IsSquare (p*t) := by
  rintro ⟨s,he⟩
  have h : p ∣ s*s := ⟨t,he.symm⟩
  have h' := (hp.dvd_or_dvd h).elim id id
  obtain ⟨z,rfl⟩ := h'
  apply ht
  refine ⟨z*z,mul_left_cancel₀ hp.ne_zero ?_⟩
  rw [he]
  ring

theorem big_prime (B : ℤ) : ∃ p : ℤ, B < p ∧ 2 < p ∧ Prime p ∧ Odd p := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (B.natAbs+3)
  exact ⟨p,by omega,by omega,Int.prime_iff_natAbs_prime.mpr (by simpa using h),
    by exact_mod_cast h.odd_of_ne_two (by omega)⟩

theorem special_prime (M B : ℤ) (hM : 0 < M) :
    ∃ p h : ℤ, Prime p ∧ B < p ∧ 0 < h ∧ p = 1+M*h ∧ M ∣ h-1 := by
  have hc : IsCoprime (1+M) M := ⟨1,-1,by ring⟩
  have hc' : IsCoprime (1+M) ((M^2).natAbs : ℤ) := by
    rw [Int.natCast_natAbs, abs_of_nonneg (sq_nonneg _)]
    exact hc.pow_right
  obtain ⟨p,hB,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (B.natAbs+1)
    (q := (M^2).natAbs) (by simp [hM.ne']) hc'
  have e := Int.modEq_iff_dvd.mp he.symm
  rw [Int.natCast_natAbs, abs_of_nonneg (sq_nonneg _)] at e
  obtain ⟨v,hv⟩ := e
  have ep : (p:ℤ) = 1+M*(1+M*v) := by linear_combination hv
  refine ⟨p,1+M*v,Int.prime_iff_natAbs_prime.mpr (by simpa using hp),by omega,?_,ep,
    ⟨v,by ring⟩⟩
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos hM.le h
  omega

theorem product_probes (D C W : ℤ) (hD : 0 < D) (hW : 0 < W) :
    ∃ r K : ℤ, 0 < r ∧ 0 < K ∧
      ∀ B : ℤ, ∃ p n L : ℤ, Prime p ∧ B < p ∧ 0 < p ∧
        0 < n ∧ ¬ 4 ∣ n ∧ ¬ IsSquare n ∧ D*n+C = K*p ∧ 0 < L ∧ n = r^2+K*W*L := by
  obtain ⟨q,hq,hq2,hprime,ho⟩ := big_prime (|C|+4*W)
  have hq0 : 0 < q := by omega
  let K := D*q^2+C
  have hk : 0 < K := by
    have h1 : q^2 ≤ D*q^2 := le_mul_of_one_le_left (sq_nonneg _) (by omega)
    unfold K
    nlinarith [neg_le_abs C]
  refine ⟨q,K,hq0,hk,?_⟩
  intro B
  obtain ⟨p,h,hp,hB,hh,ep,hm⟩ := special_prime (4*D*W*q) (max B q) (by positivity)
  have hpq : q < p := by omega
  let n := q^2+K*W*(4*q*h)
  have hn4 : ¬ 4 ∣ n := by
    have hodd : Odd n := by
      obtain ⟨t,ht⟩ := ho.pow (n := 2)
      exact ⟨t+2*K*W*q*h,by unfold n; linear_combination ht⟩
    have := Int.odd_iff.mp hodd
    omega
  refine ⟨p,n,4*q*h,hp,by omega,by omega,by unfold n; positivity,hn4,?_,?_,by positivity,rfl⟩
  · by_cases hc : C = 0
    · have e : n = p*(q*q) := by dsimp [n,K]; rw [ep,hc]; ring
      rw [e]
      apply prime_once hp
      intro hdiv
      exact hpq.not_ge (Int.le_of_dvd hq0 ((hp.dvd_or_dvd hdiv).elim id id))
    have h1 : ¬ q ∣ K := by
      intro hd
      have hdc : q ∣ C := (dvd_add_right (show q ∣ D*q^2 from ⟨D*q,by ring⟩)).mp hd
      have := Int.le_of_dvd (abs_pos.mpr hc) ((dvd_abs _ _).mpr hdc)
      omega
    have hc0 := abs_nonneg C
    have h2 : ¬ q ∣ 4*W := fun hv => (show 4*W < q by omega).not_ge
      (Int.le_of_dvd (by omega) hv)
    have h3 : ¬ q ∣ h := by
      intro hd
      have hx : q ∣ h-1 := dvd_trans (dvd_mul_left q _) hm
      have h1' : q ∣ 1 := by simpa using dvd_sub hd hx
      exact hprime.not_isUnit (isUnit_of_dvd_one h1')
    rw [show n = q*(q+K*(4*W)*h) by unfold n; ring]
    apply prime_once hprime
    intro hd
    have hx := (dvd_add_right (dvd_refl q)).mp hd
    exact (hprime.dvd_or_dvd hx).elim (fun hz => (hprime.dvd_or_dvd hz).elim h1 h2) h3
  · dsimp [n,K]
    rw [ep]
    ring

theorem slope_nonneg {z u K p r s w : ℤ}
    (hz : 0 ≤ z) (hu : |u| ≤ K) (hp : |r| * K+|s| < p)
    (e : z = r*u+s+w*p) : 0 ≤ w := by
  have h0 : 0 ≤ K := (abs_nonneg _).trans hu
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hr : r*u ≤ |r| * K := calc
    _ ≤ |r*u| := le_abs_self _
    _ = |r| * |u| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  by_contra! hw
  have hw' : w*p ≤ -1*p := mul_le_mul_of_nonneg_right (by omega) hp0.le
  linarith [le_abs_self s]

section Split

variable {f : ℤ → ℤ → ℤ}
  (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n)
  (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → f x y ≠ k^2)

include avoid in
theorem fixed_factor_bound (a b c d e g D C δ K r : ℤ)
    (hD : 0 < D) (hr : 0 < r) (hK : 0 < K) (hδ : δ = a*d-b*c)
    (form : ∀ x y : ℤ, D*f x y+C = (a*x+b*y+e)*(c*x+d*y+g)) :
    ∃ B : ℤ, ∀ p x y u v L : ℤ, B < p → 0 < x → 0 < y → u*v = K →
      a*x+b*y+e = u → c*x+d*y+g = p*v →
      0 < L → f x y = r^2 + K*δ^2*L → False := by
  refine ⟨max (|δ*d| * K+|δ*(b*g-d*e)|) (|-(δ*c)| * K+|δ*(c*e-a*g)|),?_⟩
  intro p x y u v L hp hx hy huv hu hv hL hn
  have huK : |u| ≤ K := Int.le_of_dvd hK ((abs_dvd _ _).mpr ⟨v,huv.symm⟩)
  have hs : 0 ≤ -b*δ*v := by
    apply slope_nonneg (w := -b*δ*v) (show 0 ≤ δ^2*x by positivity) huK (max_lt_iff.mp hp).1
    rw [← hu,hδ]
    linear_combination -b*(a*d-b*c) * hv
  have ht : 0 ≤ a*δ*v := by
    apply slope_nonneg (w := a*δ*v) (show 0 ≤ δ^2*y by positivity) huK (max_lt_iff.mp hp).2
    rw [← hu,hδ]
    linear_combination a*(a*d-b*c) * hv
  let j := (2*r-1)*L + K*δ^2*L^2
  have hj : 0 ≤ j := by
    have : 0 < 2*r-1 := by omega
    unfold j
    positivity
  let X := x+(-b*δ*v)*(D*j)
  let Y := y+(a*δ*v)*(D*j)
  have hx' : 0 < X := add_pos_of_pos_of_nonneg hx (mul_nonneg hs (mul_nonneg hD.le hj))
  have hy' : 0 < Y := add_pos_of_pos_of_nonneg hy (mul_nonneg ht (mul_nonneg hD.le hj))
  have hu' : a*X+b*Y+e = u := by unfold X Y; linear_combination hu
  have hv' : c*X+d*Y+g = p*v+δ^2*v*D*j := by
    unfold X Y
    linear_combination hv - δ*v*D*j*hδ
  have dif : D*(f X Y - f x y) = D*(K*δ^2*j) := by
    have h1 := form X Y
    have h2 := form x y
    rw [hu',hv'] at h1
    rw [hu,hv] at h2
    linear_combination h1 - h2 + δ^2*D*j*huv
  have eq := mul_left_cancel₀ hD.ne' dif
  apply avoid X Y (r+K*δ^2*L) hx' hy' (by positivity)
  unfold j at eq
  linear_combination eq + hn

include cover avoid in
/-- This excludes products after any nonconstant affine change of output.
The determinant can have either sign. -/
theorem split_obstruction (a b c d e g D C : ℤ)
    (hD : 0 < D) (hind : a*d-b*c ≠ 0)
    (form : ∀ x y : ℤ, D*f x y+C = (a*x+b*y+e)*(c*x+d*y+g)) : False := by
  let δ := a*d-b*c
  have hδ : 0 < δ^2 := sq_pos_of_ne_zero hind
  obtain ⟨r,K,hr,hK,probes⟩ := product_probes D C (δ^2) hD hδ
  obtain ⟨B₁,h₁⟩ := fixed_factor_bound avoid a b c d e g D C δ K r hD hr hK rfl form
  obtain ⟨B₂,h₂⟩ := fixed_factor_bound avoid c d a b g e D C (-δ) K r hD hr hK
    (by unfold δ; ring) (fun x y => (form x y).trans (mul_comm _ _))
  obtain ⟨p,n,L,hp,hB,hp0,hn,h4,hnq,he,hL,hen⟩ := probes (max B₁ B₂)
  obtain ⟨x,y,hx,hy,ex⟩ := cover n hn h4 hnq
  have hprod : (a*x+b*y+e)*(c*x+d*y+g) = K*p := by rw [← form,ex,he]
  have hd : p ∣ (a*x+b*y+e)*(c*x+d*y+g) := by rw [hprod]; exact dvd_mul_left p _
  rcases hp.dvd_or_dvd hd with ⟨v,hv⟩|⟨v,hv⟩
  · apply h₂ p x y (c*x+d*y+g) v L (by omega) hx hy _ rfl hv hL (by rw [neg_sq,ex,hen])
    rw [hv] at hprod
    apply mul_left_cancel₀ hp0.ne'
    linear_combination hprod
  · apply h₁ p x y (a*x+b*y+e) v L (by omega) hx hy _ rfl hv hL (ex.trans hen)
    rw [hv] at hprod
    apply mul_left_cancel₀ hp0.ne'
    linear_combination hprod

end Split

/-! ### Elimination of quadratics -/

section Quadratics

variable {f : ℤ → ℤ → ℤ}
  (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n)
  (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → f x y ≠ k^2)

include cover avoid in
theorem split_signed (a b c d e g D C : ℤ)
    (hD : D ≠ 0) (hind : a*d-b*c ≠ 0)
    (form : ∀ x y : ℤ, D*f x y+C = (a*x+b*y+e)*(c*x+d*y+g)) : False := by
  rcases lt_or_gt_of_ne hD with h|h
  · apply split_obstruction cover avoid (-a) (-b) c d (-e) g (-D) (-C) (by omega)
    · rw [show -a*d- -b*c = -(a*d-b*c) by ring]
      exact neg_ne_zero.mpr hind
    intro x y
    linear_combination -form x y
  · exact split_obstruction cover avoid a b c d e g D C h hind form

include cover in
theorem large_quadratic (a b c d e g : ℤ)
    (form : ∀ x y : ℤ, f x y = a*x^2+b*x*y+c*y^2+d*x+e*y+g)
    (h : (1 ≤ a ∧ 2 ≤ b ∧ 1 ≤ c) ∨ (a ≤ -1 ∧ b ≤ -2 ∧ c ≤ -1)) : False := by
  let L := |d|+|e|+|g|
  apply no_triangular_growth cover L (by unfold L; positivity)
  intro x y hx hy hp
  have hd := abs_le.mp (show |d| ≤ L by unfold L; linarith [abs_nonneg e,abs_nonneg g])
  have he := abs_le.mp (show |e| ≤ L by unfold L; linarith [abs_nonneg d,abs_nonneg g])
  have hg := abs_le.mp (show |g| ≤ L by unfold L; linarith [abs_nonneg d,abs_nonneg e])
  rw [form] at hp ⊢
  rcases h with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · nlinarith only [hp,mul_le_mul_of_nonneg_right ha (sq_nonneg x),
      mul_le_mul_of_nonneg_right hb (mul_pos hx hy).le, mul_le_mul_of_nonneg_right hc (sq_nonneg y),
      mul_le_mul_of_nonneg_right (show -L ≤ d by omega) hx.le,
      mul_le_mul_of_nonneg_right (show -L ≤ e by omega) hy.le, show -L ≤ g by omega]
  · nlinarith only [hp,mul_le_mul_of_nonneg_right ha (sq_nonneg x),
      mul_le_mul_of_nonneg_right hb (mul_pos hx hy).le, mul_le_mul_of_nonneg_right hc (sq_nonneg y),
      mul_le_mul_of_nonneg_right (show d ≤ L by omega) hx.le,
      mul_le_mul_of_nonneg_right (show e ≤ L by omega) hy.le, show g ≤ L by omega]

include cover in
theorem no_affine_square (a b : ℤ) (ha : a ≠ 0)
    (form : ∀ x y : ℤ, ∃ t : ℤ, a*f x y+b = t^2) : False := by
  have hd := norm_obstruction cover a b (-1) ha (by
    intro x y _ _
    obtain ⟨t,ht⟩ := form x y
    exact ⟨t,0,by simpa using ht⟩)
  obtain ⟨z,hz⟩ := hd
  nlinarith [sq_nonneg z]

include cover avoid in
theorem rank_one (a b c d e g : ℤ) (ha : a ≠ 0) (hΔ : b^2-4*a*c = 0)
    (form : ∀ x y : ℤ, f x y = a*x^2+b*x*y+c*y^2+d*x+e*y+g) : False := by
  have drift : 2*a*e-b*d = 0 := by
    rcases lt_or_gt_of_ne ha with h|h
    · by_cases hb : 0 ≤ b
      · have he := no_drift cover avoid b (-2*a) (-(2*a*e-b*d)) hb (by omega)
          (by
            intro x y t
            rw [form,form]
            linear_combination (-a*t^2+y*t)*hΔ)
        exact neg_eq_zero.mp he
      · have hc : c ≤ -1 := by
          by_contra! h'
          nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (by omega : 0 ≤ c),sq_pos_of_ne_zero (by omega : b ≠ 0)]
        have hb' : b ≤ -2 := by
          by_contra! h'
          have : b = -1 := by omega
          nlinarith [mul_le_mul_of_nonpos_right (by omega : a ≤ -1) (by omega : c ≤ 0)]
        exact (large_quadratic cover a b c d e g form (.inr ⟨by omega,hb',hc⟩)).elim
    · by_cases hb : b ≤ 0
      · apply no_drift cover avoid (-b) (2*a) (2*a*e-b*d) (by omega) (by omega)
        intro x y t
        rw [form,form]
        linear_combination (-a*t^2-y*t)*hΔ
      · have hc : 1 ≤ c := by
          by_contra! h'
          nlinarith [mul_nonpos_of_nonneg_of_nonpos h.le (by omega : c ≤ 0),sq_pos_of_ne_zero (by omega : b ≠ 0)]
        have hb' : 2 ≤ b := by
          by_contra! h'
          have : b = 1 := by omega
          nlinarith [mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) (by omega : 0 ≤ c)]
        exact (large_quadratic cover a b c d e g form (.inl ⟨by omega,hb',hc⟩)).elim
  apply no_affine_square cover (4*a) (d^2-4*a*g) (by exact mul_ne_zero (by decide) ha)
  intro x y
  refine ⟨2*a*x+b*y+d,?_⟩
  rw [form]
  linear_combination -y^2*hΔ + 2*y*drift

include cover avoid in
theorem quadratic_obstruction (a b c d e g : ℤ)
    (form : ∀ x y : ℤ, f x y = a*x^2+b*x*y+c*y^2+d*x+e*y+g) : False := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hd := no_drift cover avoid 1 0 d (by decide) (by decide) (by
        intro x y t
        rw [form,form]
        ring)
      subst d
      by_cases hc : c = 0
      · subst c
        have he := no_drift cover avoid 0 1 e (by decide) (by decide) (by
          intro x y t
          rw [form,form]
          ring)
        subst e
        obtain ⟨x,y,_,_,h,_⟩ := test_progression cover 1 1 g (by decide) (by decide)
        rw [form] at h
        simp at h
      · apply no_affine_square cover (4*c) (e^2-4*c*g) (mul_ne_zero (by decide) hc)
        intro x y
        exact ⟨2*c*y+e,by rw [form]; ring⟩
    · apply split_obstruction cover avoid 0 b (b^2) (b*c) d (b*e-c*d) (b^2)
        (b*d*e-c*d^2-b^2*g) (sq_pos_of_ne_zero hb) (by simp [hb])
      intro x y
      rw [form]
      ring
  let Δ := b^2-4*a*c
  by_cases hΔ : Δ = 0
  · exact rank_one cover avoid a b c d e g ha hΔ form
  let H := 2*a*e-b*d
  let D := -4*a*Δ
  let C := Δ*(4*a*g-d^2)+H^2
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ha) hΔ
  have norm (x y : ℤ) :
      D*f x y+C = (Δ*y-H)^2 - Δ*(2*a*x+b*y+d)^2 := by
    rw [form]
    dsimp [C,D,H,Δ]
    ring
  obtain ⟨z,hz⟩ := norm_obstruction cover D C Δ hD
    (fun x y _ _ => ⟨_,_,norm x y⟩)
  have hz0 : z ≠ 0 := by rintro rfl; simp [hΔ] at hz
  apply split_signed cover avoid (-2*a*z) (Δ-b*z) (2*a*z) (Δ+b*z)
    (-H-d*z) (-H+d*z) D C hD
  · rw [show -2*a*z*(Δ+b*z)-(Δ-b*z)*(2*a*z) = D*z by unfold D; ring]
    exact mul_ne_zero hD hz0
  intro x y
  rw [norm,hz]
  ring

end Quadratics

theorem degree_term {P : MvPolynomial (Fin 2) ℤ} {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have h := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem eval_binary (P : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    eval ![x,y] P = ∑ m ∈ P.support, P.coeff m * (x^(m 0) * y^(m 1)) := by
  simp [MvPolynomial.eval_eq',Fin.prod_univ_two]

theorem quadratic_normal_form (P : MvPolynomial (Fin 2) ℤ) (h : P.totalDegree ≤ 2) :
    ∃ a b c d e g : ℤ, ∀ x y : ℤ,
      eval ![x,y] P = a*x^2+b*x*y+c*y^2+d*x+e*y+g := by
  suffices aux : ∀ S : Finset (Fin 2 →₀ ℕ), S ⊆ P.support →
      ∃ a b c d e g : ℤ, ∀ x y : ℤ,
        (∑ m ∈ S, P.coeff m * (x^(m 0) * y^(m 1))) =
          a*x^2+b*x*y+c*y^2+d*x+e*y+g by
    simpa only [eval_binary] using aux P.support (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨0,0,0,0,0,0,by intros; simp⟩
  | @insert m s hm ih =>
    intro hs
    obtain ⟨a,b,c,d,e,g,hg⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
    have hd := (degree_term (hs (mem_insert_self m s))).trans h
    have hc : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) ∨
        (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 0) := by omega
    rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
    · exact ⟨a+P.coeff m,b,c,d,e,g,by intros; rw [sum_insert hm,hg,h0,h1]; ring⟩
    · exact ⟨a,b+P.coeff m,c,d,e,g,by intros; rw [sum_insert hm,hg,h0,h1]; ring⟩
    · exact ⟨a,b,c+P.coeff m,d,e,g,by intros; rw [sum_insert hm,hg,h0,h1]; ring⟩
    · exact ⟨a,b,c,d+P.coeff m,e,g,by intros; rw [sum_insert hm,hg,h0,h1]; ring⟩
    · exact ⟨a,b,c,d,e+P.coeff m,g,by intros; rw [sum_insert hm,hg,h0,h1]; ring⟩
    · exact ⟨a,b,c,d,e,g+P.coeff m,by intros; rw [sum_insert hm,hg,h0,h1]; ring⟩

theorem degree_at_least_three (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2) :
    3 ≤ P.totalDegree := by
  by_contra! hh
  obtain ⟨a,b,c,d,e,g,form⟩ := quadratic_normal_form P (by omega)
  exact quadratic_obstruction (f := fun x y => eval ![x,y] P) cover avoid a b c d e g form

/-! ### A uniform bound on small values along a line

We use the product over the complex roots. The estimate is independent of
all the coefficients except for integrality of the leading coefficient.
-/

theorem roots_product_bound (Z : Multiset ℂ) (x : ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hz : ∀ z ∈ Z, k ≤ ‖x-z‖) :
    k^Z.card ≤ ‖(Z.map (x - ·)).prod‖ := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (hz z (by simp)) (ih (fun w hw => hz w (by simp [hw])))
      (pow_nonneg hk _) (norm_nonneg _)

theorem near_root (Q : Polynomial ℤ) (hQ : Q ≠ 0) (t : ℤ) (k : ℕ)
    (h : |Q.eval t| < (k:ℤ)^Q.natDegree) :
    ∃ z ∈ (Q.map (Int.castRingHom ℂ)).roots, ‖(t:ℂ)-z‖ < (k:ℝ) := by
  let R := Q.map (Int.castRingHom ℂ)
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hdeg : R.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective hi Q
  have hlc : R.leadingCoeff = (Q.leadingCoeff:ℂ) :=
    Polynomial.leadingCoeff_map_of_injective hi Q
  have hl : 1 ≤ ‖R.leadingCoeff‖ := by
    rw [hlc,Complex.norm_intCast]
    have hq := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hh : (1:ℤ) ≤ |Q.leadingCoeff| := by have := abs_pos.mpr hq; omega
    exact_mod_cast hh
  have hs := IsAlgClosed.splits R
  have ht : R.eval (t:ℂ) = ((Q.eval t : ℤ):ℂ) := by
    exact Polynomial.eval_map_apply (p := Q) (Int.castRingHom ℂ) t
  by_contra! hbad
  have hb := roots_product_bound R.roots (t:ℂ) k (by positivity) hbad
  rw [← hs.natDegree_eq_card_roots,hdeg] at hb
  have he : (k:ℝ)^Q.natDegree ≤ ‖R.eval (t:ℂ)‖ := by
    rw [hs.eval_eq_prod_roots,norm_mul]
    exact hb.trans (le_mul_of_one_le_left (norm_nonneg _) hl)
  rw [ht,Complex.norm_intCast] at he
  exact (not_lt.mpr he) (by exact_mod_cast h)

theorem one_variable_bound (Q : Polynomial ℤ) (hQ : Q ≠ 0) (k : ℕ) :
    ∃ S : Finset ℤ, S.card ≤ Q.natDegree*(2*k+1) ∧
      ∀ t : ℤ, |Q.eval t| < (k:ℤ)^Q.natDegree → t ∈ S := by
  classical
  let Z := (Q.map (Int.castRingHom ℂ)).roots
  let I := fun z : ℂ => Icc (⌊z.re⌋ - (k:ℤ)) (⌊z.re⌋ + (k:ℤ))
  refine ⟨Z.toFinset.biUnion I,?_,?_⟩
  · have hb : Z.toFinset.card ≤ Q.natDegree :=
      Z.toFinset_card_le.trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    apply le_trans (card_biUnion_le_card_mul _ I (2*k+1) ?_) (Nat.mul_le_mul_right _ hb)
    intro z _
    dsimp [I]
    rw [Int.card_Icc]
    omega
  · intro t ht
    obtain ⟨z,hz,hd⟩ := near_root Q hQ t k ht
    have hr := lt_of_le_of_lt (Complex.abs_re_le_norm _) hd
    rw [Complex.sub_re,Complex.intCast_re,abs_lt] at hr
    have h1 := Int.floor_le z.re
    have h2 := Int.lt_floor_add_one z.re
    refine mem_biUnion.mpr ⟨z,Multiset.mem_toFinset.mpr hz,mem_Icc.mpr ⟨?_,?_⟩⟩
    · have : (⌊z.re⌋:ℝ) - k ≤ t := by linarith
      exact_mod_cast this
    · have : (t:ℝ) < (⌊z.re⌋:ℝ) + k + 1 := by linarith
      have h' : t < ⌊z.re⌋ + k + 1 := by exact_mod_cast this
      omega

/-- Restricting to a translated line gives an integral polynomial. The
coefficient in the top possible degree only sees the direction. -/
theorem restrict_line (P : MvPolynomial (Fin 2) ℤ) (a b u v : ℤ) :
    ∃ Q : Polynomial ℤ,
      (∀ t : ℤ, Q.eval t = eval ![a+u*t,b+v*t] P) ∧ Q.natDegree ≤ P.totalDegree ∧
      Q.coeff P.totalDegree =
        ∑ m ∈ P.support, if m 0 + m 1 = P.totalDegree then
          P.coeff m * (u^(m 0)*v^(m 1)) else 0 := by
  let A := Polynomial.C a + Polynomial.C u * Polynomial.X
  let B := Polynomial.C b + Polynomial.C v * Polynomial.X
  let F := fun m : Fin 2 →₀ ℕ => Polynomial.C (P.coeff m) * (A^(m 0)*B^(m 1))
  have hA : A.natDegree ≤ 1 := by
    unfold A
    exact Polynomial.natDegree_add_le _ _ |>.trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hB : B.natDegree ≤ 1 := by
    unfold B
    exact Polynomial.natDegree_add_le _ _ |>.trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hA' (i : ℕ) : (A^i).natDegree ≤ i := by
    simpa using Polynomial.natDegree_pow_le_of_le i hA
  have hB' (i : ℕ) : (B^i).natDegree ≤ i := by
    simpa using Polynomial.natDegree_pow_le_of_le i hB
  have hd (m : Fin 2 →₀ ℕ) : (F m).natDegree ≤ m 0 + m 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA' _) (hB' _)))
  refine ⟨∑ m ∈ P.support, F m,?_,?_,?_⟩
  · intro t
    simp [eval_binary,Polynomial.eval_finsetSum,F,A,B]
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => (hd m).trans (degree_term hm))
  · rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases he : m 0 + m 1 = P.totalDegree
    · rw [if_pos he,← he]
      unfold F
      rw [Polynomial.coeff_C_mul,Polynomial.coeff_mul_add_eq_of_natDegree_le (hA' _) (hB' _)]
      have h1 (i : ℕ) : (A^i).coeff i = u^i := by
        simpa only [A, Nat.mul_one,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X, if_true, if_false, one_ne_zero, zero_add] using Polynomial.coeff_pow_of_natDegree_le (m := i) hA
      have h2 (i : ℕ) : (B^i).coeff i = v^i := by
        simpa only [B, Nat.mul_one,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X, if_true, if_false, one_ne_zero, zero_add] using Polynomial.coeff_pow_of_natDegree_le (m := i) hB
      rw [h1,h2]
    · rw [if_neg he]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hd m).trans_lt (lt_of_le_of_ne (degree_term hm) he))

theorem regular_direction (P : MvPolynomial (Fin 2) ℤ) (hd : 0 < P.totalDegree) :
    ∃ u : ℤ, ∀ a : ℤ, ∃ Q : Polynomial ℤ, Q.natDegree = P.totalDegree ∧
      ∀ t : ℤ, Q.eval t = eval ![a+u*t,t] P := by
  classical
  have hne : P.support.Nonempty := by
    by_contra! h
    simp [MvPolynomial.totalDegree,h] at hd
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup _ hne (fun s => s.sum fun _ e => e)
  have hdeg : P.totalDegree = m 0 + m 1 := by
    rw [MvPolynomial.totalDegree,he,Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
  let T := P.support.filter fun s => s 0 + s 1 = P.totalDegree
  let R : Polynomial ℤ := ∑ s ∈ T, Polynomial.C (P.coeff s) * Polynomial.X^(s 0)
  have hr : R ≠ 0 := by
    have hcoeff : R.coeff (m 0) = P.coeff m := by
      unfold R
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m (show m ∈ T from
        mem_filter.mpr ⟨hm,hdeg.symm⟩)]
      · rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl]
      · intro s hs hne'
        have hs' := (mem_filter.mp hs).2
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro h0
        apply hne'
        ext i
        fin_cases i <;> simp <;> omega
    intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [← hcoeff,h0,Polynomial.coeff_zero])
  obtain ⟨u,hu⟩ : ∃ u : ℤ, R.eval u ≠ 0 := by
    by_contra! h
    exact hr (Polynomial.funext fun z => by rw [h,Polynomial.eval_zero])
  refine ⟨u,?_⟩
  intro a
  obtain ⟨Q,hQ,hdegQ,ht⟩ := restrict_line P a 0 u 1
  refine ⟨Q,Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdegQ ?_,?_⟩
  · rw [ht]
    unfold R at hu
    rw [Polynomial.eval_finsetSum] at hu
    simpa [T,Finset.sum_filter,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] using hu
  · simpa using hQ

/-- In a box of side R the number of represented integers of absolute
value below k^d is at most a constant times R k. Here d is the total degree.
Translations of a regular line all have exactly degree d. -/
theorem box_bound (P : MvPolynomial (Fin 2) ℤ) (hd : 0 < P.totalDegree) :
    ∃ C : ℕ, 0 < C ∧ ∀ R k : ℕ, 0 < R → 0 < k → ∃ S : Finset ℤ, S.card ≤ C*R*k ∧
      ∀ x y : ℤ, 0 < x → 0 < y → x+y ≤ R →
        |eval ![x,y] P| < (k:ℤ)^P.totalDegree → eval ![x,y] P ∈ S := by
  obtain ⟨u,hu⟩ := regular_direction P hd
  let U := u.natAbs+1
  have hU : 0 < U := by unfold U; omega
  refine ⟨(2*U+1)*P.totalDegree*3,by positivity,?_⟩
  intro R k hR hk
  have line (a : ℤ) : ∃ S : Finset ℤ, S.card ≤ P.totalDegree*(2*k+1) ∧
      ∀ t : ℤ, |eval ![a+u*t,t] P| < (k:ℤ)^P.totalDegree → eval ![a+u*t,t] P ∈ S := by
    obtain ⟨Q,hq,ev⟩ := hu a
    have hq0 : Q ≠ 0 := by rintro rfl; simp at hq; omega
    obtain ⟨S,hS,h⟩ := one_variable_bound Q hq0 k
    rw [hq] at hS h
    refine ⟨S.image Q.eval,card_image_le.trans hS,?_⟩
    intro t ht
    rw [← ev] at ht ⊢
    exact mem_image.mpr ⟨t,h t ht,rfl⟩
  choose F hc hf using line
  let I := Icc (-(U:ℤ)*R) ((U:ℤ)*R)
  refine ⟨I.biUnion F,?_,?_⟩
  · have hi : I.card ≤ (2*U+1)*R := by
      unfold I
      rw [Int.card_Icc]
      have : (↑(U*R):ℤ) = (U:ℤ)*R := by simp
      rw [neg_mul,← this,show (2*U+1)*R = 2*(U*R)+R by ring]
      omega
    calc
      _ ≤ I.card * (P.totalDegree*(2*k+1)) :=
        card_biUnion_le_card_mul _ _ _ (fun a _ => hc a)
      _ ≤ ((2*U+1)*R) * (P.totalDegree*(3*k)) := by gcongr; omega
      _ = _ := by ring
  · intro x y hx hy hxy h
    have ha : |x-u*y| ≤ (U:ℤ)*R := calc
      _ ≤ |x|+|u*y| := abs_sub _ _
      _ = x+|u| * y := by rw [abs_of_pos hx,abs_mul,abs_of_pos hy]
      _ ≤ _ := by
        have : (U:ℤ) = |u|+1 := by simp [U]
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left (by omega : y ≤ R) (abs_nonneg u)]
    rw [abs_le,← neg_mul] at ha
    refine mem_biUnion.mpr ⟨x-u*y,mem_Icc.mpr ha,?_⟩
    simpa only [sub_add_cancel] using hf (x-u*y) y (by simpa only [sub_add_cancel] using h)

theorem progression_card (M L : ℕ) (hL : 0 < L) (hM : 0 < M) (S : Finset ℤ)
    (hits : ∀ n : ℤ, 1 < n → n ≤ 1+(M:ℤ)*L^2 → (M:ℤ) ∣ n-1 → ¬ IsSquare n → n ∈ S) :
    L^2 ≤ S.card + (M+2)*L := by
  let T := (Icc (1:ℤ) ((L:ℤ)^2)).image (fun i => 1+(M:ℤ)*i)
  let B := (Icc (1:ℤ) (((M:ℤ)+2)*L)).image (fun i => i^2)
  have t : T.card = L^2 := by
    unfold T
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℤ => 1+(M:ℤ)*i)
      from fun i j he => mul_left_cancel₀ (by positivity : (M:ℤ) ≠ 0) (add_left_cancel he))]
    rw [Int.card_Icc,add_sub_cancel_right,← Nat.cast_pow,Int.toNat_natCast]
  have b : B.card ≤ (M+2)*L := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    have : (((M:ℤ)+2)*L + 1 - 1) = (↑((M+2)*L):ℤ) := by push_cast; ring
    rw [this,Int.toNat_natCast]
  have sub : T ⊆ S ∪ B := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    have hi0 : 0 < i := by omega
    have hl : 1 < 1+(M:ℤ)*i := by
      have : 0 < (M:ℤ)*i := by positivity
      omega
    have hu : 1+(M:ℤ)*i ≤ 1+(M:ℤ)*L^2 := by gcongr
    by_cases h : IsSquare (1+(M:ℤ)*i)
    · obtain ⟨r,he⟩ := h
      have hr : |r|^2 = 1+(M:ℤ)*i := by rw [sq_abs,sq,he]
      have h1 : 1 ≤ |r| := by
        have := abs_pos.mpr (by rintro rfl; norm_num at he; omega : r ≠ 0)
        omega
      have h2 : |r| ≤ ((M:ℤ)+2)*L := by
        have hm : (M:ℤ)+1 ≤ ((M:ℤ)+2)^2 := by nlinarith
        have hL' : 1 ≤ (L:ℤ) := by omega
        have hh : 1+(M:ℤ)*L^2 ≤ (((M:ℤ)+2)*L)^2 := by
          rw [mul_pow]
          nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (L:ℤ))]
        by_contra! hf
        nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ ((M:ℤ)+2)*L) hf]
      exact mem_union.mpr (.inr (mem_image.mpr ⟨|r|,mem_Icc.mpr ⟨h1,h2⟩,hr⟩))
    exact mem_union.mpr (.inl (hits _ hl hu ⟨i,by ring⟩ h))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-! ### Escape from finitely many lines -/

section Lines

variable (P : MvPolynomial (Fin 2) ℤ)
  (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2)

include avoid in
theorem line_exception (a b : ℤ) (u v : ℕ) :
    ∃ M C : ℕ, 0 < M ∧ ∀ k : ℕ, 0 < k → ∃ S : Finset ℤ, S.card ≤ C*k ∧
      ∀ x y t : ℤ, 0 < x → 0 < y → x = a+u*t → y = b+v*t →
        1 < eval ![x,y] P → eval ![x,y] P < (k:ℤ)^2 →
        (M:ℤ) ∣ eval ![x,y] P-1 → eval ![x,y] P ∈ S := by
  obtain ⟨Q,ev,_,_⟩ := restrict_line P a b u v
  rcases le_or_gt Q.natDegree 1 with h|h
  · obtain ⟨c,d,hq⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one h
    have val (t : ℤ) : eval ![a+u*t,b+v*t] P = c*t+d := by rw [← ev,hq]; simp
    by_cases hc : c = 0
    · refine ⟨1,1,by decide,?_⟩
      intro k hk
      refine ⟨{d},by simp; omega,?_⟩
      rintro _ _ t _ _ rfl rfl _ _ _
      simp [val,hc]
    refine ⟨c.natAbs,0,by omega,?_⟩
    intro k hk
    refine ⟨∅,by simp,?_⟩
    rintro _ _ t hx hy rfl rfl hn _ hm
    rw [Int.natCast_natAbs,abs_dvd] at hm
    obtain ⟨s,r,hs,hr,he⟩ := affine_ray_square hn hc hm
    exfalso
    apply avoid (a+u*(t+s)) (b+v*(t+s)) r
      (by nlinarith [mul_nonneg (Int.natCast_nonneg u) hs])
      (by nlinarith [mul_nonneg (Int.natCast_nonneg v) hs]) hr
    rw [val] at he ⊢
    linear_combination he
  have hq0 : Q ≠ 0 := by rintro rfl; simp at h
  refine ⟨1,Q.natDegree*3,by decide,?_⟩
  intro k hk
  obtain ⟨S,hS,hs⟩ := one_variable_bound Q hq0 k
  refine ⟨S.image Q.eval,card_image_le.trans (hS.trans ?_),?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rintro _ _ t _ _ rfl rfl h1 h2 _
  rw [← ev] at h1 h2 ⊢
  refine mem_image.mpr ⟨t,hs t ?_,rfl⟩
  rw [abs_of_pos (by omega : 0 < Q.eval t)]
  exact h2.trans_le (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ k) h)

include avoid in
/-- A common square residue removes all nonconstant affine restrictions
from the test. The other restrictions contribute only linearly in k. -/
theorem lines_exception (F : Finset (ℤ × ℤ × ℕ × ℕ)) :
    ∃ M C : ℕ, 0 < M ∧ ∀ k : ℕ, 0 < k → ∃ S : Finset ℤ, S.card ≤ C*k ∧
      ∀ x y : ℤ, 0 < x → 0 < y → 1 < eval ![x,y] P → eval ![x,y] P < (k:ℤ)^2 →
        (M:ℤ) ∣ eval ![x,y] P-1 →
        ∀ (a b : ℤ) (u v : ℕ), (a,b,u,v) ∈ F →
          ∀ t : ℤ, x = a+u*t → y = b+v*t → eval ![x,y] P ∈ S := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1,0,by decide,?_⟩
    intro k _
    exact ⟨∅,by simp,by simp⟩
  | @insert w F _ ih =>
    obtain ⟨a,b,u,v⟩ := w
    obtain ⟨M,C,hM,H⟩ := ih
    obtain ⟨L,D,hL,G⟩ := line_exception P avoid a b u v
    refine ⟨M*L,C+D,by positivity,?_⟩
    intro k hk
    obtain ⟨S,hS,hs⟩ := H k hk
    obtain ⟨T,hT,ht⟩ := G k hk
    refine ⟨S ∪ T,(card_union_le _ _).trans (by rw [add_mul]; omega),?_⟩
    intro x y hx hy hn hu hd a' b' u' v' hmem t hx' hy'
    rw [Nat.cast_mul] at hd
    rcases mem_insert.mp hmem with h|h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact mem_union.mpr (.inr (ht x y t hx hy hx' hy' hn hu
        (dvd_trans (dvd_mul_left _ _) hd)))
    exact mem_union.mpr (.inl (hs x y hx hy hn hu (dvd_trans (dvd_mul_right _ _) hd)
      a' b' u' v' h t hx' hy'))

end Lines

/-- The numerical choice of the two scales for counting in a box. -/
theorem scales (M C D : ℕ) :
    ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ 0 < K ∧
      (∀ L : ℕ, 0 < L → 1+M*(B*L)^2 < A*L^2) ∧
      A ≤ K^2 ∧
      ∀ R J L : ℕ, R*J = L^2 → 0 < L →
        C*R*(K*J) + D*(K*L) + L^2 + (M+2)*(B*L) < (B*L)^2 := by
  let B := (C+D+1)*(M+2)+2
  let A := (M+2)*B^2
  let K := (M+2)*B
  have hb : 0 < B := by unfold B; positivity
  refine ⟨A,B,K,by unfold A; positivity,hb,by unfold K; positivity,?_,?_,?_⟩
  · intro L hL
    unfold A
    have hh : 0 < (B*L)^2 := by positivity
    rw [show (M+2)*B^2*L^2 = M*(B*L)^2 + 2*(B*L)^2 by ring]
    omega
  · unfold A K
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  intro R J L he hL
  have hb' : C*K+D*K+1+(M+2)*B < B^2 := by
    change C*((M+2)*B)+D*((M+2)*B)+1+(M+2)*B < B^2
    have h : B = (C+D+1)*(M+2)+2 := rfl
    nlinarith only [congrArg (fun n => n*B) h,hb]
  have hl : L ≤ L^2 := by nlinarith
  calc
    _ = C*K*(R*J) + D*K*L + L^2 + (M+2)*B*L := by ring
    _ ≤ C*K*L^2 + D*K*L^2 + L^2 + (M+2)*B*L^2 := by rw [he]; gcongr
    _ = (C*K+D*K+1+(M+2)*B)*L^2 := by ring
    _ < B^2*L^2 := Nat.mul_lt_mul_of_pos_right hb' (by positivity)
    _ = _ := (mul_pow B L 2).symm

/-- For every finite collection of rays or lines of nonnegative direction,
some required values in each multiplicative interval escape all these lines
and require height greater than T^(2d−2) at output scale T^(2d). -/
theorem escape_lines (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2)
    (F : Finset (ℤ × ℤ × ℕ × ℕ)) :
    ∃ A : ℕ, 0 < A ∧ ∀ T : ℕ, 0 < T → ∃ n : ℤ,
      (T:ℤ)^(2*P.totalDegree) < n ∧ n < A*(T:ℤ)^(2*P.totalDegree) ∧
      ¬ 4 ∣ n ∧ ¬ IsSquare n ∧
      (∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n) ∧
      ∀ x y : ℤ, 0 < x → 0 < y → eval ![x,y] P = n →
        (T:ℤ)^(2*(P.totalDegree-1)) < x+y ∧
        ∀ (a b : ℤ) (u v : ℕ), (a,b,u,v) ∈ F →
          ∀ t : ℤ, ¬ (x = a+u*t ∧ y = b+v*t) := by
  let d := P.totalDegree
  have hd : 3 ≤ d := degree_at_least_three P cover avoid
  obtain ⟨C,_,box⟩ := box_bound P (by change 0 < d; omega)
  obtain ⟨m,D,hm,lines⟩ := lines_exception P avoid F
  let M := 4*m
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨A,B,K,hA,hB,hK,ha,hak,small⟩ := scales M C D
  refine ⟨A,hA,?_⟩
  intro T hT
  let J := T^2
  let L := T^d
  let R := T^(2*(d-1))
  have hL : 0 < L := by unfold L; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hR : 0 < R := by unfold R; positivity
  have hRJ : R*J = L^2 := by
    dsimp [R,J,L]
    rw [← pow_add,← pow_mul,show 2*(d-1)+2 = d*2 by omega]
  have hpow : (T:ℤ)^(2*P.totalDegree) = (L:ℤ)^2 := by
    unfold L d
    rw [mul_comm 2,pow_mul,Nat.cast_pow]
  have hbox : A*L^2 ≤ (K*J)^P.totalDegree := by
    have h : A ≤ K^d := hak.trans (Nat.pow_le_pow_right hK (by omega))
    have hj : J^d = L^2 := by unfold J L; rw [← pow_mul,← pow_mul,mul_comm 2 d]
    rw [mul_pow,hj]
    exact Nat.mul_le_mul_right _ h
  have hline : A*L^2 ≤ (K*L)^2 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hak
  obtain ⟨S,hS,hs⟩ := box R (K*J) hR (by positivity)
  obtain ⟨V,hV,hv⟩ := lines (K*L) (by positivity)
  let W := Icc (1:ℤ) ((L:ℤ)^2)
  have hW : W.card = L^2 := by
    unfold W
    rw [Int.card_Icc,add_sub_cancel_right,← Nat.cast_pow,Int.toNat_natCast]
  have ex : ∃ n : ℤ, 1 < n ∧ n ≤ 1+(M:ℤ)*(↑(B*L):ℤ)^2 ∧ (M:ℤ) ∣ n-1 ∧
      ¬ IsSquare n ∧ n ∉ S ∪ V ∪ W := by
    by_contra! h
    have h0 := progression_card M (B*L) (by positivity) hM (S ∪ V ∪ W) h
    have h1 := card_union_le (S ∪ V) W
    have h2 := card_union_le S V
    have h3 := small R J L hRJ hL
    omega
  obtain ⟨n,hn,hu,hdiv,hnq,hnmem⟩ := ex
  have hlo : (L:ℤ)^2 < n := by
    by_contra! h
    exact hnmem (mem_union.mpr (.inr (mem_Icc.mpr ⟨by omega,h⟩)))
  have hhi : n < (A:ℤ)*(L:ℤ)^2 := hu.trans_lt (by exact_mod_cast ha L hL)
  have hm' : (m:ℤ) ∣ n-1 := dvd_trans (by unfold M; rw [Nat.cast_mul]; exact dvd_mul_left _ _) hdiv
  have h4 : (4:ℤ) ∣ n-1 := dvd_trans (by unfold M; push_cast; exact dvd_mul_right _ _) hdiv
  have hn4 : ¬ 4 ∣ n := by omega
  refine ⟨n,by rw [hpow]; exact hlo,by rw [hpow]; exact hhi,hn4,hnq,cover n (by omega) hn4 hnq,?_⟩
  intro x y hx hy he
  constructor
  · by_contra! h
    apply hnmem
    refine mem_union.mpr (.inl (mem_union.mpr (.inl ?_)))
    rw [← he]
    apply hs x y hx hy (by exact_mod_cast h)
    rw [he,abs_of_pos (by omega : 0 < n)]
    exact hhi.trans_le (by exact_mod_cast hbox)
  · intro a b u v hF t hxy
    apply hnmem
    refine mem_union.mpr (.inl (mem_union.mpr (.inr ?_)))
    rw [← he]
    apply hv x y hx hy (by rwa [he]) _ (by rwa [he]) a b u v hF t hxy.1 hxy.2
    rw [he]
    exact hhi.trans_le (by exact_mod_cast hline)

/-! ### Directions at infinity

Use the compact cross section (z,1−z) of the closed first quadrant.
On escaping points the normalized leading form is bounded by C/(x+y).
-/

theorem chart_monomial (d i j : ℕ) (hd : 3 ≤ d) (he : i+j ≤ d)
    (c x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |c*(x^i*y^j) -
      (if i+j = d then c*((x/(x+y))^i*(1-x/(x+y))^j) else 0)*(x+y)^d| ≤
      |c| * (x+y)^(d-1) := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hs : 1 ≤ x+y := by linarith
  have h0 : 0 < x+y := by linarith
  by_cases h : i+j = d
  · rw [if_pos h,show 1-x/(x+y) = y/(x+y) by field_simp; ring,
      div_pow,div_pow,div_mul_div_comm,← pow_add,h, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ h0.ne'),sub_self,abs_zero]
    positivity
  · rw [if_neg h,zero_mul,sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^i*y^j)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    calc
      _ ≤ (x+y)^i*(x+y)^j :=
        mul_le_mul (pow_le_pow_left₀ hx0 (by linarith) _)
          (pow_le_pow_left₀ hy0 (by linarith) _) (by positivity) (by positivity)
      _ = (x+y)^(i+j) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hs (by omega)

theorem chart_estimate (P : MvPolynomial (Fin 2) ℤ) (hd : 3 ≤ P.totalDegree)
    (R : Polynomial ℝ)
    (hR : ∀ t : ℝ, R.eval t =
      ∑ m ∈ P.support, if m 0 + m 1 = P.totalDegree then
        ((P.coeff m:ℤ):ℝ) * (t^(m 0)*(1-t)^(m 1)) else 0)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hn : 0 < eval ![x,y] P)
    (hu : eval ![x,y] P ≤ (x+y)^2) :
    |R.eval ((x:ℝ)/(x+y))| * ((x:ℝ)+y) ≤ 1 + ∑ m ∈ P.support, |((P.coeff m:ℤ):ℝ)| := by
  let H : ℝ := (x:ℝ)+y
  let n : ℝ := (eval ![x,y] P : ℤ)
  let d := P.totalDegree
  let C := ∑ m ∈ P.support, |((P.coeff m:ℤ):ℝ)|
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hy' : 1 ≤ (y:ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH0 : 0 < H := by linarith
  have h1 : |n - R.eval ((x:ℝ)/H)*H^d| ≤ C*H^(d-1) := by
    unfold n C
    rw [eval_binary, hR]
    push_cast
    rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro m hm
    exact chart_monomial _ _ _ hd (degree_term hm) _ _ _ hx' hy'
  have h2 : |n| ≤ H^(d-1) := by
    rw [abs_of_pos (by unfold n; exact_mod_cast hn : 0 < n)]
    apply le_trans (b := H^2) (by unfold n H; exact_mod_cast hu)
    exact pow_le_pow_right₀ hH (by unfold d; omega)
  have h3 : |R.eval ((x:ℝ)/H)*H^d| ≤ (1+C)*H^(d-1) := by
    rw [← sub_sub_cancel n (R.eval ((x:ℝ)/H)*H^d),add_mul,one_mul]
    exact (abs_sub _ _).trans (add_le_add h2 h1)
  rw [abs_mul,abs_of_pos (by positivity : 0 < H^d),
    show H^d = H*H^(d-1) by rw [← pow_succ',Nat.sub_add_cancel (by unfold d; omega)],
    ← mul_assoc] at h3
  exact le_of_mul_le_mul_right h3 (by positivity)

theorem thin_point (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2)
    (m : ℕ) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (m:ℤ) < x+y ∧
      0 < eval ![x,y] P ∧ eval ![x,y] P ≤ (x+y)^2 ∧
      ∀ u v : ℕ, u ≤ m → v ≤ m → ∀ t : ℤ,
        ¬ (|x-u*t| ≤ m ∧ |y-v*t| ≤ m) := by
  let I := Icc (-(m:ℤ)) (m:ℤ)
  let J := range (m+1)
  let F := I ×ˢ I ×ˢ J ×ˢ J
  obtain ⟨A,hA,h⟩ := escape_lines P cover avoid F
  let T := A+m+1
  have hT : 0 < T := by unfold T; omega
  obtain ⟨n,hn,hn',_,_,⟨x,y,hx,hy,he⟩,hxy⟩ := h T hT
  obtain ⟨hh,out⟩ := hxy x y hx hy he
  have hd := degree_at_least_three P cover avoid
  have ht : (1:ℤ) ≤ T := by omega
  have ht' : (T:ℤ) ≤ (T:ℤ)^(2*(P.totalDegree-1)) :=
    le_self_pow₀ ht (by omega)
  refine ⟨x,y,hx,hy,by unfold T at ht' hh; omega,by rw [he]; exact lt_trans (by positivity) hn,?_,?_⟩
  · rw [he]
    apply hn'.le.trans
    calc
      _ ≤ (T:ℤ)*(T:ℤ)^(2*P.totalDegree) :=
        mul_le_mul_of_nonneg_right (by unfold T; omega) (by positivity)
      _ = (T:ℤ)^(2*P.totalDegree+1) := (pow_succ' _ _).symm
      _ ≤ (T:ℤ)^(2*(P.totalDegree-1)*2) := pow_le_pow_right₀ ht (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hh.le 2
  intro u v hu hv t ha
  apply out (x-u*t) (y-v*t) u v _ t ⟨by ring,by ring⟩
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha.1),mem_product.mpr
    ⟨mem_Icc.mpr (abs_le.mp ha.2),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),mem_range.mpr (Nat.lt_succ_of_le hv)⟩⟩⟩

/-- A point close to a rational ray lies on one of its bounded translates. -/
theorem rational_translate {z E : ℝ} {p q m : ℕ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hq : 0 < q) (hpq : z*q = p) (h : E+2*q ≤ (m:ℝ))
    (x y : ℤ) (hxy : |(x:ℝ)-z*((x:ℝ)+y)| ≤ E) :
    ∃ t : ℤ, |x-p*t| ≤ m ∧ |y-(↑(q-p):ℤ)*t| ≤ m := by
  have hp : p ≤ q := by
    have : (p:ℝ) ≤ q := by rw [← hpq]; nlinarith [show (0:ℝ) ≤ q by positivity]
    exact_mod_cast this
  let t := (x+y)/(q:ℤ)
  let r := (x+y)%(q:ℤ)
  have hr0 : (0:ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg (x+y) (by omega : (q:ℤ) ≠ 0)
  have hr1 : (r:ℝ) ≤ q := by
    exact_mod_cast (Int.emod_lt_of_pos (x+y) (by omega : 0 < (q:ℤ))).le
  have hr : (r:ℝ)+q*t = (x:ℝ)+y := by exact_mod_cast Int.emod_add_mul_ediv (x+y) (q:ℤ)
  have h1 : (x:ℝ) - p*t = x-z*((x:ℝ)+y)+z*r := by
    linear_combination (t:ℝ)*hpq - z*hr
  have h2 : (y:ℝ) - ((↑(q-p)):ℝ)*t = (r:ℝ)-((x:ℝ) - p*t) := by
    rw [Nat.cast_sub hp]
    linear_combination -hr
  have h3 := abs_le.mp hxy
  have h4 : z*r ≤ (q:ℝ) := (mul_le_of_le_one_left hr0 hz1).trans hr1
  have h5 := mul_nonneg hz0 hr0
  have h6 : |(x:ℝ) - p*t| ≤ m := by rw [h1,abs_le]; constructor <;> linarith
  have h7 : |(y:ℝ)-((↑(q-p)):ℝ)*t| ≤ m := by rw [h2,h1,abs_le]; constructor <;> linarith
  exact ⟨t,by exact_mod_cast h6,by exact_mod_cast h7⟩

section Limits

open Filter Topology

theorem subsequence_lower {u : ℕ → ℝ} {φ : ℕ → ℕ} {z : ℝ} (hφ : StrictMono φ)
    (ht : Tendsto (u ∘ φ) atTop (𝓝 z)) (Q : Polynomial ℝ) (hQ : Q.eval z ≠ 0)
    (B : ℝ) :
    ∃ m : ℕ, B < m ∧ |Q.eval z|/2 ≤ |Q.eval (u m)| := by
  have h : Tendsto (fun n => |Q.eval (u (φ n))|) atTop (𝓝 |Q.eval z|) :=
    (Q.continuous.continuousAt.tendsto.comp ht).abs
  have hB : ∀ᶠ n in atTop, B < (φ n:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop B)
  have hh : |Q.eval z|/2 < |Q.eval z| := by linarith [abs_pos.mpr hQ]
  obtain ⟨n,h₁,h₂⟩ := (hB.and (h.eventually (le_mem_nhds hh))).exists
  exact ⟨φ n,h₁,h₂⟩

theorem limit_root {X Y : ℕ → ℤ}
    (hX : ∀ m, 0 < X m) (hY : ∀ m, 0 < Y m)
    (hH : ∀ m : ℕ, (m:ℤ) < X m+Y m)
    (hoff : ∀ m u v : ℕ, u ≤ m → v ≤ m → ∀ t : ℤ,
      ¬ (|X m-u*t| ≤ m ∧ |Y m-v*t| ≤ m))
    (R : Polynomial ℝ) (C : ℝ)
    (est : ∀ m, |R.eval ((X m:ℝ)/(X m + (Y m:ℝ)))| * ((X m:ℝ)+Y m) ≤ C) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, R.eval z = 0 ∧ (Irrational z ∨ R.derivative.eval z = 0) := by
  let H := fun m => (X m:ℝ) + Y m
  let u := fun m => (X m:ℝ) / H m
  have hgreat (m : ℕ) : (m:ℝ) < H m := by unfold H; exact_mod_cast hH m
  have hpos (m : ℕ) : 0 < H m := lt_of_le_of_lt (by positivity) (hgreat m)
  have hu (m : ℕ) : u m ∈ Set.Icc (0:ℝ) 1 := by
    have hx : (0:ℝ) < X m := by exact_mod_cast hX m
    have hy : (0:ℝ) < Y m := by exact_mod_cast hY m
    exact ⟨(div_pos hx (hpos m)).le,(div_le_one (hpos m)).mpr (by unfold H; linarith)⟩
  obtain ⟨z,hz,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hu
  have hroot : R.eval z = 0 := by
    by_contra hn
    have hc : 0 < |R.eval z|/2 := by positivity
    obtain ⟨m,hm,he⟩ := subsequence_lower hφ ht R hn (C / (|R.eval z|/2))
    have h1 := (div_lt_iff₀ hc).mp (hm.trans (hgreat m))
    rw [mul_comm] at h1
    exact h1.not_ge ((mul_le_mul_of_nonneg_right he (hpos m).le).trans (est m))
  refine ⟨z,hz,hroot,?_⟩
  by_cases hder : R.derivative.eval z = 0
  · exact .inr hder
  left
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show R.IsRoot z from hroot)
  have hq : Q.eval z ≠ 0 := by
    rw [hQ,Polynomial.derivative_mul,Polynomial.derivative_X_sub_C] at hder
    simpa using hder
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  let p := a.natAbs
  let q := b.natAbs
  have hq0 : 0 < q := by unfold q; omega
  have heq : z*q = p := by
    have ha : z*(b:ℝ) = a := (eq_div_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)).mp hab
    have he := congrArg abs ha
    rw [abs_mul,abs_of_nonneg hz.1] at he
    simpa [p,q] using he
  let E := C / (|Q.eval z|/2)
  obtain ⟨m,hm,hv⟩ := subsequence_lower hφ ht Q hq (max (E+2*q) ((p:ℝ)+q))
  have hE := (max_lt_iff.mp hm).1.le
  have hsize : p + q < m := by exact_mod_cast (max_lt_iff.mp hm).2
  have ht' : |(X m:ℝ) - z*H m| ≤ E := by
    have he : |R.eval (u m)| * H m ≤ C := est m
    rw [hQ,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      abs_mul,mul_right_comm,← abs_of_pos (hpos m)] at he
    rw [← abs_mul,sub_mul,show u m * H m = (X m:ℝ) from div_mul_cancel₀ _ (hpos m).ne'] at he
    apply (le_div_iff₀ (by positivity : 0 < |Q.eval z|/2)).mpr
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans he
  obtain ⟨t,ht₀,ht₁⟩ := rational_translate hz.1 hz.2 hq0 heq hE (X m) (Y m) ht'
  exact hoff m p (q-p) (by omega) (by omega) t ⟨ht₀,ht₁⟩

/-- The degree-d part must have a real zero on the closed positive quadrant
which is either irrational in projective coordinates or multiple. -/
theorem leading_obstruction (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2) :
    let R : Polynomial ℝ := ∑ m ∈ P.support,
      if m 0 + m 1 = P.totalDegree then
        Polynomial.C ((P.coeff m:ℤ):ℝ) *
          (Polynomial.X^(m 0)*(1-Polynomial.X)^(m 1)) else 0
    ∃ z ∈ Set.Icc (0:ℝ) 1, R.eval z = 0 ∧ (Irrational z ∨ R.derivative.eval z = 0) := by
  intro R
  choose X Y hx hy hh hn hu hoff using thin_point P cover avoid
  have hR (t : ℝ) : R.eval t =
      ∑ m ∈ P.support, if m 0 + m 1 = P.totalDegree then
        ((P.coeff m:ℤ):ℝ) * (t^(m 0)*(1-t)^(m 1)) else 0 := by
    unfold R
    rw [Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro m _
    split <;> simp
  exact limit_root hx hy hh hoff R (1 + ∑ m ∈ P.support, |((P.coeff m:ℤ):ℝ)|)
    (fun m => chart_estimate P (degree_at_least_three P cover avoid) R hR (X m) (Y m)
      (hx m) (hy m) (hn m) (hu m))

end Limits

/-! ### Composition and translation -/

/-- Even after scaling and shifting, the values cannot lie in a nonlinear
univariate image. This allows arbitrary inner functions. -/
theorem no_outer_composition {f : ℤ → ℤ → ℤ}
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n)
    (a b : ℤ) (ha : a ≠ 0) (Q : Polynomial ℤ)
    (rangeQ : ∀ x y : ℤ, 0 < x → 0 < y → ∃ t : ℤ, a*f x y+b = Q.eval t) :
    Q.natDegree = 1 := by
  by_cases h0 : Q.natDegree = 0
  · obtain ⟨x,y,hx,hy,_,_⟩ := test_progression cover 1 1 2 (by decide) (by decide)
    obtain ⟨u,v,hu,hv,h',_⟩ := test_progression cover 1 1 (f x y) (by decide) (by decide)
    obtain ⟨s,hs⟩ := rangeQ x y hx hy
    obtain ⟨t,ht⟩ := rangeQ u v hu hv
    have eq : Q.eval s = Q.eval t := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      simp
    have eq' := mul_left_cancel₀ ha (add_right_cancel (hs.trans (eq.trans ht.symm)))
    exact (h'.ne eq').elim
  by_contra! h1
  let L := 4*a.natAbs+b.natAbs+1
  let k := Q.natDegree*(2*L+1)+3
  have hL : 0 < L := by unfold L; omega
  have hk : 0 < k := by unfold k; omega
  have hQ : Q ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨S,hS,small⟩ := one_variable_bound Q hQ (L*k)
  let T := S.image fun t => (Q.eval t - b) / a
  have hit : 3*k^2 ≤ T.card+2*k := by
    apply required_card
    intro n hn hu h4 hs
    obtain ⟨x,y,hx,hy,he⟩ := cover n hn h4 hs
    obtain ⟨t,ht⟩ := rangeQ x y hx hy
    rw [he] at ht
    refine mem_image.mpr ⟨t,small t ?_,?_⟩
    · rw [← ht]
      have hl : (L:ℤ) = 4*|a| + |b| + 1 := by simp [L]
      have hk' : 1 ≤ (k:ℤ)^2 := by
        have : 0 < (k:ℤ)^2 := by positivity
        omega
      calc
        _ ≤ |a*n| + |b| := abs_add_le _ _
        _ = |a| * n+|b| := by rw [abs_mul,abs_of_pos hn]
        _ < (L:ℤ)*k^2 := by
          rw [hl]
          nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg a),
            mul_le_mul_of_nonneg_left hk' (abs_nonneg b)]
        _ ≤ ((↑(L*k):ℤ))^2 := by
          rw [Nat.cast_mul,mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith [show (1:ℤ) ≤ L by omega]) (sq_nonneg _)
        _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L*k by exact Nat.succ_le_of_lt (by positivity)))
          (by omega)
    · rw [← ht,add_sub_cancel_right,Int.mul_ediv_cancel_left _ ha]
  have hc : T.card ≤ Q.natDegree*((2*L+1)*k) := calc
    _ ≤ S.card := card_image_le
    _ ≤ _ := hS.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have he : Q.natDegree*(2*L+1)+3 = k := rfl
  nlinarith [congrArg (· * k) he]

/-- An affine displacement in an integral direction cannot be a period.
There are values for which all witnesses avoid any prescribed boundary strip. -/
theorem no_period (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2)
    (u v : ℤ) (period : ∀ x y : ℤ, eval ![x+u,y+v] P = eval ![x,y] P) :
    u = 0 ∧ v = 0 := by
  let I := Icc (0:ℤ) (u.natAbs + (v.natAbs:ℤ))
  let F := I ×ˢ I ×ˢ range 2 ×ˢ range 2
  obtain ⟨_,_,h⟩ := escape_lines P cover avoid F
  obtain ⟨n,_,_,_,_,⟨x,y,hx,hy,hxy⟩,hn⟩ := h 1 (by decide)
  have wide (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (he : eval ![a,b] P = n) :
      (↑u.natAbs:ℤ) + v.natAbs < a ∧ (↑u.natAbs:ℤ) + v.natAbs < b := by
    have hall := (hn a b ha hb he).2
    constructor
    · by_contra! h'
      exact hall a 0 0 1 (by simp only [F,I,mem_product,mem_Icc,mem_range]; omega) b (by simp)
    · by_contra! h'
      exact hall 0 b 1 0 (by simp only [F,I,mem_product,mem_Icc,mem_range]; omega) a (by simp)
  have hx' : ∃ i : ℕ, 0 < i ∧ ∃ b : ℤ, 0 < b ∧ eval ![(i:ℤ),b] P = n :=
    ⟨x.toNat,by omega,y,hy,by rwa [Int.toNat_of_nonneg hx.le]⟩
  have hy' : ∃ j : ℕ, 0 < j ∧ ∃ a : ℤ, 0 < a ∧ eval ![a,(j:ℤ)] P = n :=
    ⟨y.toNat,by omega,x,hx,by rwa [Int.toNat_of_nonneg hy.le]⟩
  classical
  constructor
  · obtain ⟨hi,b,hb,he⟩ := Nat.find_spec hx'
    obtain ⟨ha',hb'⟩ := wide _ b (by omega) hb he
    have hmin (a c : ℤ) (ha : 0 < a) (hc : 0 < c) (h : eval ![a,c] P = n) : (Nat.find hx':ℤ) ≤ a := by
      have := Nat.find_min' hx' (m := a.toNat)
        ⟨by omega,c,hc,by rwa [Int.toNat_of_nonneg ha.le]⟩
      omega
    have h₁ := hmin (Nat.find hx'+u) (b+v) (by omega) (by omega) ((period _ _).trans he)
    have h₂ := hmin (Nat.find hx'-u) (b-v) (by omega) (by omega)
      (by rw [← period,sub_add_cancel,sub_add_cancel]; exact he)
    omega
  · obtain ⟨hj,a,ha,he⟩ := Nat.find_spec hy'
    obtain ⟨ha',hb'⟩ := wide a _ ha (by omega) he
    have hmin (a c : ℤ) (ha : 0 < a) (hc : 0 < c) (h : eval ![a,c] P = n) : (Nat.find hy':ℤ) ≤ c := by
      have := Nat.find_min' hy' (m := c.toNat)
        ⟨by omega,a,ha,by rwa [Int.toNat_of_nonneg hc.le]⟩
      omega
    have h₁ := hmin (a+u) (Nat.find hy'+v) (by omega) (by omega) ((period _ _).trans he)
    have h₂ := hmin (a-u) (Nat.find hy'-v) (by omega) (by omega)
      (by rw [← period,sub_add_cancel,sub_add_cancel]; exact he)
    omega

/-! ### Ruling out polynomial families of arithmetic progressions

The index of a row is t, and s runs along it. A nonconstant row has
increment A(t) and intercept B(t). To deal with very large indices and
cancellation, we clear denominators in the division of B by A.
-/

theorem scaled_division (A B : Polynomial ℤ) (hA : 0 < A.natDegree) :
    ∃ D : ℤ, 0 < D ∧ ∃ U R : Polynomial ℤ, R.natDegree < A.natDegree ∧
      ∀ t : ℤ, D*B.eval t = A.eval t * U.eval t + R.eval t := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hL := Polynomial.leadingCoeff_ne_zero.mpr hA0
  induction B using (measure (fun Q : Polynomial ℤ => Q.natDegree)).wf.induction with
  | h B ih =>
    by_cases h : B.natDegree < A.natDegree
    · exact ⟨1,by decide,0,B,h,by simp⟩
    let c := A.leadingCoeff
    let m := B.natDegree - A.natDegree
    let G := Polynomial.C (c*B.leadingCoeff) * Polynomial.X^m
    let W := Polynomial.C (c^2) * B - A * G
    have hm : A.natDegree + m = B.natDegree := by unfold m; omega
    have hg : G.natDegree ≤ m := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hW : W.natDegree < B.natDegree := by
      have hle : W.natDegree ≤ B.natDegree := by
        apply (Polynomial.natDegree_sub_le _ _).trans
        exact max_le (Polynomial.natDegree_C_mul_le _ _)
          (Polynomial.natDegree_mul_le.trans (by omega))
      apply lt_of_le_of_ne hle
      intro he
      have hw0 : W ≠ 0 := by intro hz; rw [hz,Polynomial.natDegree_zero] at he; omega
      apply Polynomial.leadingCoeff_ne_zero.mpr hw0
      rw [← Polynomial.coeff_natDegree,he]
      have eq : (A*G).coeff B.natDegree = A.leadingCoeff * (c*B.leadingCoeff) := by
        rw [← hm,Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl hg,Polynomial.coeff_natDegree]
        unfold G
        rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl]
      unfold W
      rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_natDegree,eq]
      unfold c
      ring
    obtain ⟨D,hD,U,R,hR,ev⟩ := ih W hW
    refine ⟨D*c^2,mul_pos hD (sq_pos_of_ne_zero hL),Polynomial.C D * G+U,R,hR,?_⟩
    intro t
    have eq := ev t
    unfold W at eq
    simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at eq ⊢
    linear_combination eq

theorem univ_tail_estimate (Q : Polynomial ℤ) (m d : ℕ) (h : m ≤ d+1) (t : ℤ)
    (ht : 1 ≤ |t|) :
    |∑ i ∈ range m, Q.coeff i * t^i| ≤ (∑ i ∈ range m, |Q.coeff i|) * |t|^d := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul,abs_pow]
  have := mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (abs_nonneg _)

theorem univ_leading_bound (Q : Polynomial ℤ) :
    ∃ T : ℤ, 1 ≤ T ∧ ∀ t : ℤ, T ≤ |t| →
      |Q.eval t-Q.leadingCoeff*t^Q.natDegree| * 2 ≤ |t|^Q.natDegree := by
  let d := Q.natDegree
  let C := ∑ i ∈ range d, |Q.coeff i|
  refine ⟨max 1 (2*C),le_max_left _ _,?_⟩
  intro t ht
  obtain ⟨ht1,ht2⟩ := max_le_iff.mp ht
  rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ,Polynomial.coeff_natDegree,
    add_sub_cancel_right]
  by_cases hd : d = 0
  · change |∑ i ∈ range d, Q.coeff i * t^i| * 2 ≤ |t|^d
    simp [hd]
  have hh := univ_tail_estimate Q d (d-1) (by omega) t ht1
  calc
    _ ≤ (C*|t|^(d-1))*2 := mul_le_mul_of_nonneg_right hh (by decide)
    _ = (2*C)*|t|^(d-1) := by ring
    _ ≤ |t| * |t|^(d-1) := mul_le_mul_of_nonneg_right ht2 (by positivity)
    _ = |t|^d := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]

theorem univ_growth (Q : Polynomial ℤ) (hQ : Q ≠ 0) :
    ∃ T : ℤ, 1 ≤ T ∧ ∀ t : ℤ, T ≤ |t| → |t|^Q.natDegree ≤ 2*|Q.eval t| := by
  obtain ⟨T,hT,H⟩ := univ_leading_bound Q
  refine ⟨T,hT,?_⟩
  intro t ht
  have hl : 1 ≤ |Q.leadingCoeff| := by
    have := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    omega
  have ha : |t|^Q.natDegree ≤ |Q.leadingCoeff*t^Q.natDegree| := by
    rw [abs_mul,abs_pow]
    exact le_mul_of_one_le_left (by positivity) hl
  have hb := abs_sub (Q.eval t) (Q.eval t-Q.leadingCoeff*t^Q.natDegree)
  rw [sub_sub_cancel] at hb
  linarith [H t ht]

theorem stable_positive_top (Q : Polynomial ℤ) :
    ∃ T : ℤ, 1 ≤ T ∧ ∀ t s : ℤ, T ≤ t → T ≤ s → 0 < Q.eval t → 0 < Q.eval s := by
  by_cases h : Q = 0
  · exact ⟨1,by decide,by simp [h]⟩
  obtain ⟨T,hT,H⟩ := univ_leading_bound Q
  refine ⟨T,hT,?_⟩
  intro t s ht hs hp
  have ht0 : 0 < t := by omega
  have hs0 : 0 < s := by omega
  have h1 := H t (by rwa [abs_of_pos ht0])
  have h2 := H s (by rwa [abs_of_pos hs0])
  rw [abs_of_pos ht0] at h1
  rw [abs_of_pos hs0] at h2
  have hl := Polynomial.leadingCoeff_ne_zero.mpr h
  have hl' : 1 ≤ Q.leadingCoeff := by
    by_contra! hn
    have he := mul_le_mul_of_nonneg_right (by omega : Q.leadingCoeff ≤ -1)
      (by positivity : 0 ≤ t^Q.natDegree)
    linarith [le_abs_self (Q.eval t-Q.leadingCoeff*t^Q.natDegree),show 0 < t^Q.natDegree by positivity]
  have he := mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ s^Q.natDegree)
  linarith [neg_le_abs (Q.eval s-Q.leadingCoeff*s^Q.natDegree),show 0 < s^Q.natDegree by positivity]

theorem stable_positive (Q : Polynomial ℤ) :
    ∃ T : ℤ, 1 ≤ T ∧ ∀ t s : ℤ, T ≤ |t| → |t| ≤ |s| → 0 < t*s →
      0 < Q.eval t → 0 < Q.eval s := by
  obtain ⟨A,hA,H⟩ := stable_positive_top Q
  obtain ⟨B,hB,G⟩ := stable_positive_top (Q.comp (-Polynomial.X))
  refine ⟨max A B,by omega,?_⟩
  intro t s ht hs hts hp
  rcases mul_pos_iff.mp hts with ⟨h,h'⟩|⟨h,h'⟩
  · rw [abs_of_pos h] at ht hs
    rw [abs_of_pos h'] at hs
    exact H t s (by omega) (by omega) hp
  · rw [abs_of_neg h] at ht hs
    rw [abs_of_neg h'] at hs
    simpa [Polynomial.eval_comp] using G (-t) (-s) (by omega) (by omega)
      (by simpa [Polynomial.eval_comp] using hp)

/-- Choose an odd square outside the values of B on the complex roots of A.
The nonzero resultant gives a uniform integer independent of the modulus
chosen later to screen any finite number of rows. -/
theorem choose_square (A B : Polynomial ℤ) (hA : 0 < A.natDegree) :
    ∃ r N : ℤ, 0 < r ∧ Odd r ∧ N ≠ 0 ∧
      ∀ t : ℤ, ∃ u v : ℤ, A.eval t*u+(B.eval t-r^2)*v = N := by
  classical
  let ι := Int.castRingHom ℂ
  let F := A.map ι
  let G := B.map ι
  have hi : Function.Injective ι := Int.cast_injective
  have hd : F.natDegree = A.natDegree := Polynomial.natDegree_map_eq_of_injective hi _
  have hF : F ≠ 0 := by intro h; rw [h,Polynomial.natDegree_zero] at hd; omega
  let E := F.roots.toFinset.image (fun z => ‖G.eval z‖)
  obtain ⟨K,hK⟩ := E.finite_toSet.bddAbove
  obtain ⟨k,hk⟩ := exists_nat_gt K
  let r : ℤ := 2*k+1
  have hr : 0 < r := by dsimp [r]; omega
  have hK' : K < (r:ℝ)^2 := by
    dsimp [r]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let H := B - Polynomial.C (r^2)
  have hh : A.resultant H ≠ 0 := by
    intro h
    have he : Polynomial.resultant F (H.map ι) F.natDegree H.natDegree = 0 := by
      rw [hd]
      unfold F
      rw [Polynomial.resultant_map_map,h,map_zero]
    rw [Polynomial.resultant_eq_prod_eval _ _ _ Polynomial.natDegree_map_le (IsAlgClosed.splits F)] at he
    have hp := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _
      (Polynomial.leadingCoeff_ne_zero.mpr hF))
    obtain ⟨z,hz,hz'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp)
    have hex : ‖G.eval z‖ ≤ K := hK (show ‖G.eval z‖ ∈ E from
      mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr hz,rfl⟩)
    have hzero : G.eval z = (r:ℂ)^2 := by
      unfold H at hz'
      rw [Polynomial.map_sub,Polynomial.map_C,Polynomial.eval_sub,Polynomial.eval_C,map_pow] at hz'
      exact sub_eq_zero.mp hz'
    rw [hzero,norm_pow,Complex.norm_intCast,sq_abs] at hex
    exact hK'.not_ge hex
  obtain ⟨U,V,_,_,e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant A H le_rfl le_rfl
    (.inl hA.ne')
  refine ⟨r,A.resultant H,hr,⟨k,rfl⟩,hh,?_⟩
  intro t
  refine ⟨U.eval t,V.eval t,?_⟩
  simpa only [H,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C] using
    congrArg (Polynomial.eval t) e

theorem row_spacing {A B r N M z w : ℤ}
    (bez : ∃ u v : ℤ, A*u+(B-r^2)*v=N)
    (hz : A ∣ r^2+M*z-B) (hw : A ∣ r^2+M*w-B) : A ∣ N*(z-w) := by
  obtain ⟨u,v,e⟩ := bez
  obtain ⟨s,hs⟩ := hz
  obtain ⟨t,ht⟩ := hw
  refine ⟨u*(z-w)+v*(s*w-t*z),?_⟩
  linear_combination -(z-w)*e + v*w*hs - v*z*ht

theorem upward_square (r n c : ℤ) (hr : 0 < r) (hc : c ≠ 0) (h : c ∣ n-r^2) :
    ∃ k : ℤ, 0 < k ∧ n < k^2 ∧ c ∣ k^2-n := by
  let a := |n|+1
  let v := |c| * a
  have hv : |n|+1 ≤ v := le_mul_of_one_le_left (by positivity) (by have := abs_pos.mpr hc; omega)
  have hvc : c ∣ v := dvd_mul_of_dvd_left ((dvd_abs _ _).mpr (dvd_refl c)) _
  refine ⟨r+v,by linarith [abs_nonneg n],by nlinarith [le_abs_self n,abs_nonneg n],?_⟩
  rw [show (r+v)^2-n = v*(2*r+v) - (n-r^2) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hvc _) h

theorem march_to_square (r n c : ℤ) (hr : 0 < r) (hn : r^2 < n)
    (hc : c ≠ 0) (h : c ∣ n-r^2) :
    ∃ j k : ℤ, 0 ≤ j ∧ 0 < k ∧ n+c*j = k^2 := by
  rcases lt_or_gt_of_ne hc with hneg|hpos
  · obtain ⟨w,hw⟩ := h
    have hw' : w ≤ 0 := by
      by_contra! hp
      have := mul_neg_of_neg_of_pos hneg hp
      omega
    exact ⟨-w,r,by omega,hr,by linear_combination hw⟩
  · obtain ⟨k,hk,hn',w,hw⟩ := upward_square r n c hr hc h
    have hw' : 0 ≤ w := by
      by_contra! hp
      have := mul_neg_of_pos_of_neg hpos hp
      omega
    exact ⟨w,k,hw',hk,by linear_combination -hw⟩

/-! ### Exceptional sections after clearing denominators -/

theorem section_positive (U : Polynomial ℤ) (a u D w : ℤ) (hD : 0 < D) :
    ∃ T : ℤ, 1 ≤ T ∧ ∀ t s t' s' : ℤ, T ≤ |t| → |t| ≤ |t'| → 0 < t*t' →
      D*s+U.eval t = w → D*s'+U.eval t' = w →
      0 < a*t+u*s → 0 < a*t'+u*s' := by
  let Q := Polynomial.C (D*a) * Polynomial.X + Polynomial.C u * (Polynomial.C w-U)
  have eq (t s : ℤ) (h : D*s+U.eval t = w) : Q.eval t = D*(a*t+u*s) := by
    dsimp [Q]
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_C]
    linear_combination -u*h
  obtain ⟨T,hT,H⟩ := stable_positive Q
  refine ⟨T,hT,?_⟩
  intro t s t' s' ht ht' hp h h' he
  have hq := H t t' ht ht' hp (by rw [eq _ _ h]; exact mul_pos hD he)
  rw [eq _ _ h'] at hq
  exact pos_of_mul_pos_right hq hD.le

theorem section_step (U : Polynomial ℤ) (D w c e T : ℤ) (hD : 0 < D) (hT : 1 ≤ T) :
    ∃ H : ℤ, ∀ r t s n : ℤ, 0 < r → H < n → c ∣ n-r^2 → D*s+U.eval t=w → D*n=c*t+e →
      ∃ t' s' k : ℤ, 0 < k ∧ T ≤ |t| ∧ |t| ≤ |t'| ∧ 0 < t*t' ∧
        D*s'+U.eval t'=w ∧ D*k^2=c*t'+e := by
  refine ⟨|c| * T+|e|,?_⟩
  intro r t s n hr hn hd hs ht
  have hT0 : 0 < T := by omega
  have hn0 : 0 < n := lt_of_le_of_lt (by positivity) hn
  have hn' : n ≤ D*n := le_mul_of_one_le_left hn0.le (by omega)
  have ht0 : |c| * T < c*t := by linarith [le_abs_self e]
  have hctp : 0 < c*t := lt_of_le_of_lt (by positivity) ht0
  have hc : c ≠ 0 := left_ne_zero_of_mul hctp.ne'
  have hcp := abs_pos.mpr hc
  have hlarge : T ≤ |t| := by
    have he : c*t = |c| * |t| := by rw [← abs_mul,abs_of_pos hctp]
    exact (lt_of_mul_lt_mul_left (ht0.trans_eq he) hcp.le).le
  obtain ⟨k,hk,hk',j,hj⟩ := upward_square r n c hr hc hd
  let t' := t+D*j
  have he' : D*k^2=c*t'+e := by unfold t'; linear_combination ht + D*hj
  have hgt : c*t < c*t' := by nlinarith [mul_pos hD (sub_pos.mpr hk')]
  have hctp' := hctp.trans hgt
  have hab : |t| ≤ |t'| := by
    have hab' : |c| * |t| ≤ |c| * |t'| := by
      rw [← abs_mul,← abs_mul,abs_of_pos hctp,abs_of_pos hctp']
      exact hgt.le
    exact le_of_mul_le_mul_left hab' hcp
  have hpos : 0 < t*t' := by
    have hh : 0 < c^2*(t*t') := by
      rw [show c^2*(t*t') = (c*t)*(c*t') by ring]
      exact mul_pos hctp hctp'
    exact pos_of_mul_pos_right hh (sq_nonneg _)
  have hdiv : D ∣ U.eval t'-U.eval t :=
    dvd_trans (show D ∣ t'-t from ⟨j,by unfold t'; ring⟩) (Polynomial.sub_dvd_eval_sub _ _ _)
  obtain ⟨z,hz⟩ := hdiv
  exact ⟨t',s-z,k,hk,hlarge,hab,hpos,by linear_combination hs+hz,he'⟩

section Rows

variable {A B : Polynomial ℤ} {a b u v : ℤ}
  (hu : 0 ≤ u) (hv : 0 ≤ v)
  (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    ∃ t s : ℤ, 0 < a*t+u*s ∧ 0 < b*t+v*s ∧ A.eval t*s+B.eval t = n)
  (avoid : ∀ t s k : ℤ, 0 < a*t+u*s → 0 < b*t+v*s → 0 < k →
    A.eval t*s+B.eval t ≠ k^2)

include hu hv avoid in
theorem row_exclusion (t s r n : ℤ) (hx : 0 < a*t+u*s) (hy : 0 < b*t+v*s)
    (hr : 0 < r) (hn : r^2 < n) (ha : A.eval t ≠ 0)
    (he : A.eval t*s+B.eval t=n) (hd : A.eval t ∣ n-r^2) : False := by
  obtain ⟨j,k,hj,hk,hh⟩ := march_to_square r n _ hr hn ha hd
  exact avoid t (s+j) k (by nlinarith [mul_nonneg hu hj]) (by nlinarith [mul_nonneg hv hj])
    hk (by linear_combination he+hh)

include avoid in
theorem section_bound (U : Polynomial ℤ) (D w c e : ℤ) (hD : 0 < D)
    (eq : ∀ t s : ℤ, D*s+U.eval t = w → D*(A.eval t*s+B.eval t) = c*t+e) :
    ∃ H : ℤ, ∀ t s r n : ℤ, 0 < a*t+u*s → 0 < b*t+v*s →
      0 < r → H < n → c ∣ n-r^2 → A.eval t*s+B.eval t = n → D*s+U.eval t=w → False := by
  obtain ⟨X,hX,F⟩ := section_positive U a u D w hD
  obtain ⟨Y,hY,G⟩ := section_positive U b v D w hD
  obtain ⟨H,hH⟩ := section_step U D w c e (max X Y) hD (by omega)
  refine ⟨H,?_⟩
  intro t s r n hx hy hr hn hd he hs
  obtain ⟨t',s',k,hk,ht,hgt,hp,hs',hk'⟩ :=
    hH r t s n hr hn hd hs (by rw [← he]; exact eq t s hs)
  exact avoid t' s' k (F t s t' s' (by omega) hgt hp hs hs' hx)
    (G t s t' s' (by omega) hgt hp hs hs' hy) hk
    (mul_left_cancel₀ hD.ne' ((eq t' s' hs').trans hk'.symm))

include hu hv cover avoid in
theorem linear_row_obstruction (hdeg : A.natDegree = 1) : False := by
  obtain ⟨α,hα,β,hA⟩ := Polynomial.natDegree_eq_one.mp hdeg
  have evalA (t : ℤ) : A.eval t = α*t+β := by rw [← hA]; simp
  obtain ⟨D,hD,U,R,hd,H⟩ := scaled_division A B (by omega)
  let e := R.coeff 0
  have eq (t s : ℤ) : D*(A.eval t*s+B.eval t)= A.eval t*(D*s+U.eval t)+e := by
    have h := H t
    rw [show R.eval t = e by
      unfold e
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : R.natDegree = 0)]
      exact Polynomial.eval_C] at h
    linear_combination h
  obtain ⟨r,K,hr,hK,probes⟩ := product_probes D (-e) (α^2) hD (sq_pos_of_ne_zero hα)
  have sec (w : ℤ) := section_bound avoid U D w (α*w) (β*w+e) hD
    (by intro t s he; rw [eq,he,evalA]; ring)
  choose T hT using sec
  obtain ⟨Z,hZ⟩ := ((Icc (-K) K).image T).finite_toSet.bddAbove
  obtain ⟨p,n,L,hp,hbig,hp0,hn,h4,hns,hpn,hL,he⟩ := probes (D*Z-e)
  obtain ⟨t,s,hx,hy,hn'⟩ := cover n hn h4 hns
  let w := D*s+U.eval t
  have hprod : A.eval t*w = K*p := by
    unfold w
    linear_combination -(eq t s) + D*hn' + hpn
  have hmore : Z < n := by
    have h1 : p ≤ K*p := le_mul_of_one_le_left hp0.le (by omega)
    have : D*Z < D*n := by linarith
    exact lt_of_mul_lt_mul_left this hD.le
  have hk : n-r^2 = K*α^2*L := by omega
  have hn'' : r^2 < n := by rw [he]; exact lt_add_of_pos_right _ (by positivity)
  have pd : p ∣ A.eval t*w := by rw [hprod]; exact dvd_mul_left p K
  rcases hp.dvd_or_dvd pd with ⟨z,hz⟩|⟨z,hz⟩
  · have hkw : K = z*w := by
      rw [hz] at hprod
      apply mul_left_cancel₀ hp0.ne'
      linear_combination -hprod
    have hw : |w| ≤ K := Int.le_of_dvd hK ((abs_dvd _ _).mpr ⟨z,by rw [hkw,mul_comm]⟩)
    have hTZ : T w ≤ Z := hZ (mem_image.mpr ⟨w,mem_Icc.mpr (abs_le.mp hw),rfl⟩)
    apply hT w t s r n hx hy hr (hTZ.trans_lt hmore) _ hn' rfl
    exact ⟨z*α*L,by rw [hk,hkw]; ring⟩
  · have hka : K = A.eval t*z := by
      rw [hz] at hprod
      apply mul_left_cancel₀ hp0.ne'
      linear_combination -hprod
    have ha : A.eval t ≠ 0 := by intro h0; rw [h0,zero_mul] at hka; omega
    apply row_exclusion hu hv avoid t s r n hx hy hr hn'' ha hn'
    exact ⟨z*α^2*L,by rw [hk,hka]; ring⟩

end Rows

theorem remainder_estimate (A R : Polynomial ℤ) (hA : 2 ≤ A.natDegree)
    (hR : R.natDegree < A.natDegree) :
    ∃ T : ℤ, 1 ≤ T ∧ ∀ t : ℤ, T ≤ |t| → t^2 ≤ 2*|A.eval t| ∧ 2*|R.eval t| ≤ |A.eval t| := by
  let d := A.natDegree
  let C := ∑ i ∈ range (R.natDegree+1), |R.coeff i|
  have h0 : A ≠ 0 := by rintro rfl; simp at hA
  obtain ⟨L,hL,H⟩ := univ_growth A h0
  refine ⟨max L (4*C),by omega,?_⟩
  intro t ht
  have ht1 : 1 ≤ |t| := by omega
  have hg := H t (by omega)
  constructor
  · rw [← sq_abs]
    exact (pow_le_pow_right₀ ht1 hA).trans hg
  have h : |R.eval t| ≤ C*|t|^(d-1) := by
    rw [Polynomial.eval_eq_sum_range]
    exact univ_tail_estimate R _ _ (by unfold d; omega) t ht1
  have h' : 4*|R.eval t| ≤ |t|^d := by
    calc
      _ ≤ 4*(C*|t|^(d-1)) := mul_le_mul_of_nonneg_left h (by decide)
      _ = 4*C*|t|^(d-1) := by ring
      _ ≤ |t| * |t|^(d-1) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by unfold d; omega)]
  unfold d at h'
  omega

/-- A single modulus can screen every row in a given finite set.
Rows of increment zero are handled by the lower cutoff on outputs. -/
theorem screen_rows (A B : Polynomial ℤ) (m H : ℤ) (hm : m ≠ 0) (S : Finset ℤ) :
    ∃ M : ℤ, 0 < M ∧ H < M ∧ 4 ∣ M ∧ m ∣ M ∧
      ∀ t ∈ S, B.eval t < M ∧ (A.eval t ≠ 0 → A.eval t ∣ M) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : 1 ≤ |m| := by have := abs_pos.mpr hm; omega
    have h2 := le_abs_self H
    refine ⟨4 * (|m| * (|H|+1)),by positivity,?_,dvd_mul_right _ _,
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ((dvd_abs _ _).mpr (dvd_refl m)) _) _,by simp⟩
    nlinarith [le_mul_of_one_le_left (by positivity : 0 ≤ |H|+1) h1,abs_nonneg H]
  | @insert t S _ ih =>
    obtain ⟨M,hM,hH,h4,hdiv,hS⟩ := ih
    let K := if A.eval t = 0 then (1:ℤ) else |A.eval t|
    have hk : 1 ≤ K := by
      unfold K
      split
      · exact le_rfl
      · next h => have := abs_pos.mpr h; omega
    let N := M*K*(|B.eval t|+1)
    have hm' : M ≤ M*K := le_mul_of_one_le_right hM.le hk
    have hm1 : M ≤ N := hm'.trans (le_mul_of_one_le_right (by omega)
      (by linarith [abs_nonneg (B.eval t)]))
    have hm2 : M ∣ N := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    refine ⟨N,by omega,by omega,h4.trans hm2,hdiv.trans hm2,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · constructor
      · have hle : |B.eval z|+1 ≤ N :=
          le_mul_of_one_le_left (by positivity) (by omega)
        linarith [le_abs_self (B.eval z)]
      · intro h
        have hdk : A.eval z ∣ K := by
          simp only [K,if_neg h,self_dvd_abs]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdk _) _
    · obtain ⟨h,h'⟩ := hS z hz
      exact ⟨h.trans_le hm1,fun h0 => (h' h0).trans hm2⟩

section Tail

variable {A B : Polynomial ℤ} {a b u v : ℤ}
  (hu : 0 ≤ u) (hv : 0 ≤ v)
  (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
    ∃ t s : ℤ, 0 < a*t+u*s ∧ 0 < b*t+v*s ∧ A.eval t*s+B.eval t = n)
  (avoid : ∀ t s k : ℤ, 0 < a*t+u*s → 0 < b*t+v*s → 0 < k →
    A.eval t*s+B.eval t ≠ k^2)


include avoid in
theorem zero_section_bound (U R : Polynomial ℤ) (D : ℤ) (hD : 0 < D)
    (eq : ∀ t s : ℤ, D*(A.eval t*s+B.eval t) = A.eval t*(D*s+U.eval t)+R.eval t) :
    ∃ T H c : ℤ, c ≠ 0 ∧ ∀ t s r n : ℤ, 0 < a*t+u*s → 0 < b*t+v*s →
      0 < r → 0 < n → H < n → T ≤ |t| → c ∣ n-r^2 → A.eval t*s+B.eval t = n →
      D*s+U.eval t = 0 → t^2 ≤ 2*D*n := by
  rcases le_or_gt R.natDegree 1 with h|h
  · obtain ⟨c,e,hr⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one h
    have hs (t s : ℤ) (h0 : D*s+U.eval t = 0) : D*(A.eval t*s+B.eval t) = c*t+e := by
      rw [eq,h0,hr]
      simp
    by_cases hc : c = 0
    · refine ⟨1,e,1,by decide,?_⟩
      intro t s r n _ _ _ hn he _ _ hx h0
      have hg := hs t s h0
      rw [hx,hc,zero_mul,zero_add] at hg
      have := le_mul_of_one_le_left hn.le (by omega : 1 ≤ D)
      omega
    obtain ⟨H,hH⟩ := section_bound avoid U D 0 c e hD hs
    exact ⟨1,H,c,hc,fun t s r n hx hy hr _ hn _ hd he h0 =>
      (hH t s r n hx hy hr hn hd he h0).elim⟩
  have h0 : R ≠ 0 := by rintro rfl; simp at h
  obtain ⟨T,hT,H⟩ := univ_growth R h0
  refine ⟨T,0,1,by decide,?_⟩
  intro t s r n _ _ _ hn _ ht _ he hz
  have hg := eq t s
  rw [he,hz,mul_zero,zero_add] at hg
  have h1 := H t ht
  rw [← hg,abs_of_pos (mul_pos hD hn),← mul_assoc] at h1
  rw [← sq_abs]
  exact (pow_le_pow_right₀ (by omega : 1 ≤ |t|) h).trans h1

include hu hv avoid in
theorem row_cutoff (hA : 2 ≤ A.natDegree) (r : ℤ) (hr : 0 < r) (Z : ℤ) :
    ∃ T M L : ℤ, Z ≤ T ∧ 1 ≤ T ∧ 0 < M ∧ 4 ∣ M ∧ 0 < L ∧
      ∀ t s j : ℤ, 0 < a*t+u*s → 0 < b*t+v*s → 0 < j →
        A.eval t*s+B.eval t = r^2+M*j →
        T < |t| ∧ t^2 ≤ 2*|A.eval t| ∧ t^2 ≤ L*(r^2+M*j) := by
  obtain ⟨D,hD,U,R,hR,hdiv⟩ := scaled_division A B (by omega)
  have eq (t s : ℤ) :
      D*(A.eval t*s+B.eval t) = A.eval t*(D*s+U.eval t)+R.eval t := by
    linear_combination hdiv t
  obtain ⟨T₀,hT₀,h₀⟩ := remainder_estimate A R hA hR
  obtain ⟨T₁,H,c,hc,h₁⟩ := zero_section_bound avoid U R D hD eq
  let T := max Z (max T₀ T₁)
  have hh : Z ≤ T ∧ T₀ ≤ T ∧ T₁ ≤ T := by unfold T; omega
  obtain ⟨M,hM,hH,h4,hcM,small⟩ := screen_rows A B c H hc (Icc (-T) T)
  refine ⟨T,M,4*D,by omega,by omega,hM,h4,by omega,?_⟩
  intro t s j hx hy hj he
  let n := r^2+M*j
  have hm : M ≤ M*j := le_mul_of_one_le_right hM.le (by omega)
  have hn : 0 < n := by unfold n; positivity
  have hl : M < n := by unfold n; nlinarith
  have hn' : r^2 < n := by unfold n; nlinarith
  have ht : T < |t| := by
    by_contra! h
    obtain ⟨hb,ha⟩ := small t (mem_Icc.mpr (abs_le.mp h))
    by_cases hz : A.eval t = 0
    · rw [hz,zero_mul,zero_add] at he
      unfold n at hl
      omega
    exact row_exclusion hu hv avoid t s r n hx hy hr hn' hz he
      ((ha hz).trans ⟨j,by unfold n; ring⟩)
  obtain ⟨h2,h3⟩ := h₀ t (by omega)
  refine ⟨ht,h2,?_⟩
  change t^2 ≤ 4*D*n
  by_cases hw : D*s+U.eval t = 0
  · have h := h₁ t s r n hx hy hr hn (by omega) (by omega)
      (hcM.trans ⟨j,by unfold n; ring⟩) he hw
    linarith [mul_pos hD hn]
  have h5 : |A.eval t| ≤ |A.eval t * (D*s+U.eval t)| := by
    rw [abs_mul]
    have := abs_pos.mpr hw
    exact le_mul_of_one_le_right (abs_nonneg _) (by omega)
  have h6 : A.eval t * (D*s+U.eval t) = D*n-R.eval t := by
    rw [← show A.eval t*s+B.eval t = n from he,eq,add_sub_cancel_right]
  rw [h6] at h5
  have h7 := abs_sub (D*n) (R.eval t)
  rw [abs_of_pos (mul_pos hD hn)] at h7
  linarith

end Tail

/-! ### Counting on one square residue class

For two represented indices j and k in the same row t, the resultant
forces A(t) to divide N(j−k). This saves a factor of order t² uniformly
in the modulus. Sum the tail by telescoping.
-/

theorem spaced_card (S : Finset ℤ) (A N k t : ℤ) (hN : N ≠ 0)
    (ht : t ≠ 0) (hA : t^2 ≤ 2*|A|)
    (hs : ∀ z ∈ S, 0 < z ∧ z ≤ k^2)
    (hdiv : ∀ z ∈ S, ∀ w ∈ S, A ∣ N*(z-w)) :
    (S.card:ℝ) ≤ 1 + 4*↑|N| * (k:ℝ)^2 / (t:ℝ)^2 := by
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  have ht' := sq_pos_of_ne_zero ht
  have ha : 0 < |A| := by omega
  let J := |N| * k^2 / |A|
  have hj : 0 ≤ J := Int.ediv_nonneg (by positivity) ha.le
  let F := fun z : ℤ => N*(z-w)/A
  have eq (z : ℤ) (hz : z ∈ S) : F z * A = N*(z-w) :=
    Int.ediv_mul_cancel (hdiv z hz w hw)
  have hc : S.card ≤ (Icc (-J) J).card := by
    apply card_le_card_of_injOn F
    · intro z hz
      have h₁ := hs z hz
      have h₂ := hs w hw
      apply mem_Icc.mpr
      apply abs_le.mp
      apply (Int.le_ediv_iff_mul_le ha).mpr
      rw [← abs_mul,eq z hz,abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega,by omega⟩) (abs_nonneg _)
    · intro z hz y hy he
      have hh := (eq z hz).symm.trans ((congrArg (· * A) he).trans (eq y hy))
      have hh' := mul_left_cancel₀ hN hh
      omega
  have hc' : (S.card:ℤ) ≤ 1+2*J := by
    have he := Int.card_Icc_of_le (-J) J (show -J ≤ J+1 by omega)
    omega
  have hJ : J*t^2 ≤ 2*|N| * k^2 := by
    have hj' : J*|A| ≤ |N| * k^2 := Int.ediv_mul_le _ ha.ne'
    linarith [mul_le_mul_of_nonneg_left hA hj]
  have ht2 : 0 < (t:ℝ)^2 := by exact_mod_cast ht'
  calc
    _ ≤ 1+2*(J:ℝ) := by exact_mod_cast hc'
    _ ≤ _ := by
      apply add_le_add_right
      apply (le_div_iff₀ ht2).mpr
      have hj' : (J:ℝ)*t^2 ≤ 2*↑|N| * (k:ℝ)^2 := by exact_mod_cast hJ
      linarith

theorem row_series (F : ℕ → Finset ℤ) (T D : ℝ) (ht : 0 < T) (hd : 0 ≤ D)
    (h : ∀ i : ℕ, ((F i).card:ℝ) ≤ 2+D/(T+i+1)^2) (R : ℕ) :
    (((range R).biUnion F).card:ℝ) ≤ 2*R + D/T := by
  have step (i : ℕ) :
      D/(T+i+1)^2 ≤ D/(T+i)-D/(T+i+1) := by
    have hx : 0 < T+i := by positivity
    calc
      _ ≤ D/((T+i)*(T+i+1)) :=
        div_le_div_of_nonneg_left hd (by positivity) (by nlinarith)
      _ = _ := by field_simp; ring
  have aux (l : ℕ) : (∑ i ∈ range l, ((F i).card:ℝ)) ≤ 2*l+D/T-D/(T+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,Nat.cast_succ,← add_assoc T (l:ℝ) 1]
      linarith [h l,step l]
  have hc : ((range R).biUnion F).card ≤ ∑ i ∈ range R, (F i).card := card_biUnion_le
  have h' : (((range R).biUnion F).card:ℝ) ≤ ∑ i ∈ range R, ((F i).card:ℝ) := by
    exact_mod_cast hc
  exact h'.trans ((aux R).trans (sub_le_self _ (by positivity)))

theorem count_rows (S : ℤ → Finset ℤ) (A : Polynomial ℤ) (N T k : ℤ) (R : ℕ)
    (hN : N ≠ 0) (ht : 1 ≤ T) (hlarge : 16*|N| ≤ T)
    (h : ∀ t : ℤ, T < |t| → ∀ z ∈ S t, 0 < z ∧ z ≤ k^2 ∧ t^2 ≤ 2*|A.eval t|)
    (hdiv : ∀ t : ℤ, ∀ z ∈ S t, ∀ w ∈ S t, A.eval t ∣ N*(z-w)) :
    ∃ U : Finset ℤ, (U.card:ℝ) ≤ 2*R+(k:ℝ)^2/2 ∧
      ∀ t : ℤ, T < |t| → |t| ≤ R → S t ⊆ U := by
  let D : ℝ := 8*↑|N| * (k:ℝ)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT : D/(T:ℝ) ≤ (k:ℝ)^2/2 := by
    apply (div_le_iff₀ hp).mpr
    have h' : 16*(↑|N|:ℝ) ≤ T := by exact_mod_cast hlarge
    unfold D
    linarith [mul_le_mul_of_nonneg_right h' (sq_nonneg (k:ℝ))]
  have row (t : ℤ) (ht' : T < |t|) :
      ((S t).card:ℝ) ≤ 1 + 4*↑|N| * (k:ℝ)^2/(t:ℝ)^2 := by
    rcases (S t).eq_empty_or_nonempty with he|⟨z,hz⟩
    · rw [he,card_empty,Nat.cast_zero]
      positivity
    have ht0 : t ≠ 0 := by rintro rfl; rw [abs_zero] at ht'; omega
    exact spaced_card _ _ N k t hN ht0 (h t ht' z hz).2.2
      (fun j hj => ⟨(h t ht' j hj).1,(h t ht' j hj).2.1⟩) (hdiv t)
  let F := fun i : ℕ => S (T+i+1) ∪ S (-(T+i+1))
  have hb (i : ℕ) : ((F i).card:ℝ) ≤ 2+D/((T:ℝ)+i+1)^2 := by
    have h1 : T < |T+i+1| := by rw [abs_of_pos (by omega : 0 < T+i+1)]; omega
    have h2 := row _ h1
    have h3 := row (-(T+i+1)) (by rwa [abs_neg])
    push_cast at h2 h3
    rw [neg_sq] at h3
    have h4 : ((F i).card:ℝ) ≤ ((S (T+i+1)).card:ℝ)+((S (-(T+i+1))).card:ℝ) := by
      exact_mod_cast card_union_le (S (T+i+1)) (S (-(T+i+1)))
    unfold D
    push_cast
    exact le_trans (h4.trans (add_le_add h2 h3)) (le_of_eq (by ring))
  refine ⟨(range R).biUnion F,(row_series F T D hp hD hb R).trans
    (by linarith),?_⟩
  intro t ht' hR z hz
  let i := (|t|-T-1).toNat
  have h1 : i < R := by unfold i; omega
  have h2 : T+i+1 = |t| := by unfold i; omega
  refine mem_biUnion.mpr ⟨i,mem_range.mpr h1,?_⟩
  dsimp [F]
  rw [h2]
  rcases abs_choice t with he|he
  · exact mem_union.mpr (.inl (by rwa [he]))
  · exact mem_union.mpr (.inr (by rwa [he,neg_neg]))

theorem progression_bounds {r M L : ℤ} {C k j : ℤ}
    (hm : 0 < M) (hL : 0 < L) (hC : C=(L+1)*(r^2+M))
    (hk : 0 < k) (hj : j ≤ k^2) :
    r^2+M*j ≤ (C*k)^2 ∧ L*(r^2+M*j) ≤ (C*k)^2 := by
  have hk' : 1 ≤ k^2 := by nlinarith
  have h0 : 0 < C := by rw [hC]; positivity
  have h1 : r^2+M*j ≤ (r^2+M)*k^2 := by
    linarith [mul_le_mul_of_nonneg_left hj hm.le,mul_le_mul_of_nonneg_left hk' (sq_nonneg r)]
  have h2 : r^2+M ≤ C := by rw [hC]; exact le_mul_of_one_le_left (by positivity) (by omega)
  have h3 : L*(r^2+M) ≤ C := by rw [hC,add_mul]; nlinarith
  have h4 : C ≤ C^2 := by nlinarith
  rw [mul_pow]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (h2.trans h4) (sq_nonneg _)),
    (mul_le_mul_of_nonneg_left h1 hL.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h3.trans h4) (sq_nonneg _))⟩

theorem progression_gap (r M L : ℤ) (hM : 0 < M) (hL : 0 < L) :
    ∃ k R : ℕ, 0 < k ∧ 6*R < k^2 ∧
      (∀ j : ℤ, j ≤ (k:ℤ)^2 → L*(r^2+M*j) ≤ (R:ℤ)^2) ∧
      ∃ V : Finset ℤ, V.card ≤ R ∧
        ∀ j : ℤ, 0 < j → j ≤ (k:ℤ)^2 → IsSquare (r^2+M*j) → j ∈ V := by
  let C := ((L+1)*(r^2+M)).toNat
  have hc : (C:ℤ) = (L+1)*(r^2+M) := Int.toNat_of_nonneg (by positivity)
  let k := 6*C+1
  have hk : 0 < k := by unfold k; omega
  have hb (j : ℤ) (hj : j ≤ (k:ℤ)^2) := progression_bounds hM hL hc
    (by exact_mod_cast hk : (0:ℤ) < k) hj
  refine ⟨k,C*k,hk,by unfold k; nlinarith,fun j hj => by rw [Nat.cast_mul]; exact (hb j hj).2,?_⟩
  let V := (Icc (1:ℤ) (↑(C*k):ℤ)).image fun t => (t^2-r^2)/M
  refine ⟨V,card_image_le.trans (by rw [Int.card_Icc,add_sub_cancel_right,Int.toNat_natCast]),?_⟩
  rintro j hj hj' ⟨t,ht⟩
  have ht0 : t ≠ 0 := by rintro rfl; nlinarith [mul_pos hM hj,sq_nonneg r]
  have hl : 1 ≤ |t| := by have := abs_pos.mpr ht0; omega
  have hu : |t| ≤ (↑(C*k):ℤ) := by
    have he := (hb j hj').1
    rw [ht,← sq,← Nat.cast_mul] at he
    by_contra! hn
    have hlt := pow_lt_pow_left₀ hn (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at hlt
    exact hlt.not_ge he
  apply mem_image.mpr
  refine ⟨|t|,mem_Icc.mpr ⟨hl,hu⟩,?_⟩
  rw [sq_abs,sq,← ht,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hM.ne']

theorem nonlinear_row_obstruction {A B : Polynomial ℤ} {a b u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ t s : ℤ, 0 < a*t+u*s ∧ 0 < b*t+v*s ∧ A.eval t*s+B.eval t = n)
    (avoid : ∀ t s k : ℤ, 0 < a*t+u*s → 0 < b*t+v*s → 0 < k →
      A.eval t*s+B.eval t ≠ k^2)
    (hA : 2 ≤ A.natDegree) : False := by
  classical
  obtain ⟨r,N,hr,ho,hN,hbez⟩ := choose_square A B (by omega)
  obtain ⟨T,M,L,hbig,ht,hM,h4,hL,hcut⟩ := row_cutoff hu hv avoid hA r hr (16*|N|)
  obtain ⟨k,R,hk,hl,hb,V,hV,hsq⟩ := progression_gap r M L hM hL
  let I := Icc (1:ℤ) ((k:ℤ)^2)
  let S := fun t : ℤ => I.filter fun j =>
    t^2 ≤ 2*|A.eval t| ∧ A.eval t ∣ r^2+M*j-B.eval t
  have hS (t : ℤ) (_ : T < |t|) (z : ℤ) (hz : z ∈ S t) :
      0 < z ∧ z ≤ (k:ℤ)^2 ∧ t^2 ≤ 2*|A.eval t| := by
    obtain ⟨h,h',_⟩ := mem_filter.mp hz
    exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,h'⟩
  have hdiv (t : ℤ) (z : ℤ) (hz : z ∈ S t) (w : ℤ) (hw : w ∈ S t) :
      A.eval t ∣ N*(z-w) :=
    row_spacing (hbez t) (mem_filter.mp hz).2.2 (mem_filter.mp hw).2.2
  obtain ⟨U,hU,inc⟩ := count_rows S A N T k R hN ht hbig hS hdiv
  have sub : I ⊆ U ∪ V := by
    intro j hj
    obtain ⟨hj0,hj1⟩ := mem_Icc.mp hj
    by_cases h : IsSquare (r^2+M*j)
    · exact mem_union.mpr (.inr (hsq j hj0 hj1 h))
    have hn4 : ¬ 4 ∣ r^2+M*j := by
      intro h'
      have hd := (dvd_add_left (dvd_mul_of_dvd_left h4 j)).mp h'
      have hh := Int.odd_iff.mp (ho.pow (n := 2))
      omega
    have hj' : 0 < j := hj0
    obtain ⟨t,s,hx,hy,he⟩ := cover (r^2+M*j) (by positivity) hn4 h
    obtain ⟨h1,h2,h3⟩ := hcut t s j hx hy hj' he
    have hrt : |t| ≤ R := by
      by_contra! hn
      have hlt := pow_lt_pow_left₀ hn (by positivity) (by decide : (2:ℕ) ≠ 0)
      rw [sq_abs] at hlt
      exact hlt.not_ge (h3.trans (hb j hj1))
    exact mem_union.mpr (.inl (inc t h1 hrt (mem_filter.mpr
      ⟨hj,h2,s,by linear_combination -he⟩)))
  have hc : I.card = k^2 := by
    unfold I
    rw [Int.card_Icc,add_sub_cancel_right,← Nat.cast_pow,Int.toNat_natCast]
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 : (k:ℝ)^2 ≤ (U.card:ℝ)+R := by exact_mod_cast (show k^2 ≤ U.card+R by omega)
  have h3 : 6*(R:ℝ) < (k:ℝ)^2 := by exact_mod_cast hl
  push_cast at hU
  linarith only [hU,h2,h3]

/-! ### Every nonnegative direction has a genuine second difference -/

/-- Values of a polynomial on a ray determine it on the full integer line. -/
theorem ray_affine (Q : Polynomial ℤ) (g : ℤ) (hg : 0 < g)
    (h : ∀ t : ℤ, Q.eval (t+2*g)+Q.eval t = 2*Q.eval (t+g)) :
    ∀ t : ℤ, Q.eval t = (Q.eval 1-Q.eval 0)*t + Q.eval 0 := by
  let c := Q.eval g-Q.eval 0
  let e := Q.eval 0
  have step (n : ℕ) : Q.eval (g*(n+1:ℤ)) - Q.eval (g*(n:ℤ)) = c := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      have he := h (g*n)
      rw [show g*n+2*g = g*((n:ℤ)+1+1) by ring,show g*n+g = g*((n:ℤ)+1) by ring] at he
      rw [Nat.cast_succ]
      linarith
  have val (n : ℕ) : Q.eval (g*(n:ℤ)) = c*n+e := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      rw [Nat.cast_succ]
      linear_combination step n+ih
  have hi : Function.Injective (fun n : ℕ => g*(n:ℤ)) :=
    fun _ _ he => Int.ofNat_inj.mp (mul_left_cancel₀ hg.ne' he)
  have eq : Polynomial.C g * Q = Polynomial.C c * Polynomial.X + Polynomial.C (g*e) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,val]
    ring
  have ev (t : ℤ) : g*Q.eval t = c*t+g*Q.eval 0 := by
    simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,e] using congrArg (Polynomial.eval t) eq
  intro t
  apply mul_left_cancel₀ hg.ne'
  linear_combination ev t - t * ev 1

theorem extend_difference (P : MvPolynomial (Fin 2) ℤ) (u v : ℤ)
    (h : ∀ x y : ℤ, 0 < x → 0 < y →
      eval ![x+2*u,y+2*v] P + eval ![x,y] P = 2*eval ![x+u,y+v] P) :
    ∀ x y : ℤ, eval ![x+2*u,y+2*v] P + eval ![x,y] P = 2*eval ![x+u,y+v] P := by
  intro x y
  obtain ⟨Q₀,h₀,_,_⟩ := restrict_line P x y 1 1
  obtain ⟨Q₁,h₁,_,_⟩ := restrict_line P (x+u) (y+v) 1 1
  obtain ⟨Q₂,h₂,_,_⟩ := restrict_line P (x+2*u) (y+2*v) 1 1
  have eq : Q₂+Q₀ = Polynomial.C 2 * Q₁ := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (max (-x) (-y))).mono
    intro t ht
    change max (-x) (-y) < t at ht
    simp only [Set.mem_ofPred_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,h₂,h₁,h₀,
      one_mul]
    rw [add_right_comm x (2*u),add_right_comm y (2*v),add_right_comm x u,add_right_comm y v]
    exact h _ _ (by omega) (by omega)
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,h₂,h₁,h₀,
    mul_zero,add_zero] using congrArg (Polynomial.eval 0) eq

theorem row_coordinates (P : MvPolynomial (Fin 2) ℤ) (a b u v g : ℤ) (hg : 0 < g)
    (h : ∀ x y : ℤ, eval ![x+2*(u*g),y+2*(v*g)] P + eval ![x,y] P =
      2*eval ![x+u*g,y+v*g] P) :
    ∃ A B : Polynomial ℤ, ∀ t s : ℤ, eval ![a*t+u*s,b*t+v*s] P = A.eval t*s+B.eval t := by
  obtain ⟨Q₀,h₀,_,_⟩ := restrict_line P 0 0 a b
  obtain ⟨Q₁,h₁,_,_⟩ := restrict_line P u v a b
  refine ⟨Q₁-Q₀,Q₀,?_⟩
  intro t s
  obtain ⟨Q,hQ,_,_⟩ := restrict_line P (a*t) (b*t) u v
  have hd (l : ℤ) : Q.eval (l+2*g)+Q.eval l = 2*Q.eval (l+g) := by
    rw [hQ,hQ,hQ]
    rw [show a*t+u*(l+2*g) = a*t+u*l+2*(u*g) by ring,
      show b*t+v*(l+2*g) = b*t+v*l+2*(v*g) by ring,
      show a*t+u*(l+g) = a*t+u*l+u*g by ring,
      show b*t+v*(l+g) = b*t+v*l+v*g by ring]
    exact h _ _
  have he := ray_affine Q g hg hd s
  rw [hQ,hQ,hQ] at he
  rw [Polynomial.eval_sub,h₁,h₀]
  simpa only [mul_one,mul_zero,add_zero,zero_add,add_comm u (a*t),add_comm v (b*t)] using he


theorem integral_frame (a b u v : ℤ) (h : a*v-b*u = 1) (x y : ℤ) :
    ∃ t s : ℤ, x = a*t+u*s ∧ y = b*t+v*s :=
  ⟨v*x-u*y, a*y-b*x,by linear_combination -x*h, by linear_combination -y*h⟩

theorem exclude_frame (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2)
    (a b u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : a*v-b*u = 1)
    (A B : Polynomial ℤ)
    (form : ∀ t s : ℤ, eval ![a*t+u*s,b*t+v*s] P = A.eval t*s+B.eval t) : False := by
  by_cases h0 : A.natDegree = 0
  · have shift (x y t : ℤ) : eval ![x+u*t,y+v*t] P = eval ![x,y] P + A.coeff 0*t := by
      obtain ⟨z,w,rfl,rfl⟩ := integral_frame a b u v h x y
      rw [show a*z+u*w+u*t = a*z+u*(w+t) by ring,show b*z+v*w+v*t = b*z+v*(w+t) by ring,
        form,form,show A.eval z = A.coeff 0 by
          conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
          exact Polynomial.eval_C]
      ring
    have hz := no_drift (f := fun x y => eval ![x,y] P) cover avoid u v (A.coeff 0) hu hv shift
    obtain ⟨rfl,rfl⟩ := no_period P cover avoid u v (fun x y => by simpa [hz] using shift x y 1)
    simp at h
  have hc (n : ℤ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hs : ¬ IsSquare n) :
      ∃ t s : ℤ, 0 < a*t+u*s ∧ 0 < b*t+v*s ∧ A.eval t*s+B.eval t = n := by
    obtain ⟨x,y,hx,hy,he⟩ := cover n hn h4 hs
    obtain ⟨t,s,rfl,rfl⟩ := integral_frame a b u v h x y
    exact ⟨t,s,hx,hy,(form t s).symm.trans he⟩
  have ha (t s k : ℤ) (hx : 0 < a*t+u*s) (hy : 0 < b*t+v*s) (hk : 0 < k) :
      A.eval t*s+B.eval t ≠ k^2 := by rw [← form]; exact avoid _ _ _ hx hy hk
  by_cases h1 : A.natDegree = 1
  · exact linear_row_obstruction hu hv hc ha h1
  exact nonlinear_row_obstruction hu hv hc ha (by omega)

theorem directional_curvature (P : MvPolynomial (Fin 2) ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)
    (avoid : ∀ x y k : ℤ, 0 < x → 0 < y → 0 < k → eval ![x,y] P ≠ k^2)
    (U V : ℤ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hne : 0 < U+V) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      eval ![x+2*U,y+2*V] P + eval ![x,y] P ≠ 2*eval ![x+U,y+V] P := by
  by_contra! h
  have hgcd : 0 < U.gcd V := by
    rw [Int.gcd_eq_natAbs]
    by_cases hu : U = 0
    · subst U; simp; omega
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨g,u,v,hg,hcop,h1,h2⟩ := Int.exists_gcd_one' hgcd
  have hg' : 0 < (g:ℤ) := by exact_mod_cast hg
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_left (by rwa [← h1]) hg'
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_left (by rwa [← h2]) hg'
  obtain ⟨a,b,hab⟩ : ∃ a b : ℤ, a*v-b*u = 1 := by
    have he := Int.gcd_eq_gcd_ab u v
    rw [hcop,Nat.cast_one] at he
    exact ⟨u.gcdB v,-(u.gcdA v),by linear_combination -he⟩
  have he := extend_difference P U V h
  rw [h1,h2] at he
  obtain ⟨A,B,form⟩ := row_coordinates P a b u v g hg' he
  exact exclude_frame P cover avoid a b u v hu hv hab A B form

/-! ### A reversible reduction by powers of four

The first step asks for one polynomial covering the three classes 1, 2, 3
modulo four among positive nonsquares. It must avoid all positive squares.
Throughout, V records only positive outputs on the open integer quadrant.
-/

def H1 : Prop :=
  let V := fun P : MvPolynomial (Fin 2) ℤ =>
    {n : ℤ | 0 < n ∧ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n}
  ∃ P, (∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n → n ∈ V P) ∧
    (∀ n ∈ V P, ¬ IsSquare n)

/-- A finite family for extending a range by one missing quadruple.
For each trial the replacement must hit that quadruple, preserve old hits
among the tested integers and miss tested squares. Only as many integers
as there are family members need be tested at once. The family is uniform,
but the replacement may depend on the trial. -/
def H2 : Prop :=
  let V := fun P : MvPolynomial (Fin 2) ℤ =>
    {n : ℤ | 0 < n ∧ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n}
  ∃ F : Finset (MvPolynomial (Fin 2) ℤ), ∀ P : MvPolynomial (Fin 2) ℤ,
    (∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n → n ∈ V P) →
    (∀ n ∈ V P, ¬ IsSquare n) →
    3 ≤ P.totalDegree →
    (let R : Polynomial ℝ := ∑ m ∈ P.support,
       if m 0 + m 1 = P.totalDegree then
         Polynomial.C ((P.coeff m:ℤ):ℝ) *
           (Polynomial.X^(m 0)*(1-Polynomial.X)^(m 1)) else 0
     ∃ z ∈ Set.Icc (0:ℝ) 1, R.eval z = 0 ∧ (Irrational z ∨ R.derivative.eval z = 0)) →
    (∀ u v : ℤ, 0 ≤ u → 0 ≤ v → 0 < u+v →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
        eval ![x+2*u,y+2*v] P + eval ![x,y] P ≠ 2*eval ![x+u,y+v] P) →
    (∀ a b d : ℤ, a ≠ 0 →
      (∀ x y : ℤ, 0 < x → 0 < y → ∃ u v : ℤ, a*eval ![x,y] P+b = u^2-d*v^2) → IsSquare d) →
    (∀ a b : ℤ, a ≠ 0 → ∀ Q : Polynomial ℤ,
      (∀ x y : ℤ, 0 < x → 0 < y → ∃ t : ℤ, a*eval ![x,y] P+b = Q.eval t) → Q.natDegree = 1) →
    (∀ L : Finset (ℤ × ℤ × ℕ × ℕ), ∃ A : ℕ, 0 < A ∧ ∀ T : ℕ, 0 < T →
      ∃ n ∈ V P, (T:ℤ)^(2*P.totalDegree) < n ∧ n < A*(T:ℤ)^(2*P.totalDegree) ∧
        ∀ x y : ℤ, 0 < x → 0 < y → eval ![x,y] P = n →
          (T:ℤ)^(2*(P.totalDegree-1)) < x+y ∧
          ∀ (a b : ℤ) (u v : ℕ), (a,b,u,v) ∈ L →
            ∀ t : ℤ, ¬ (x = a+u*t ∧ y = b+v*t)) →
    ∀ n ∈ V P, 4*n ∉ V P → ∀ S : Finset ℤ, S.card ≤ F.card →
      ∃ Q ∈ F, 4*n ∈ V Q ∧ ∀ j ∈ S,
        (j ∈ V P → j ∈ V Q) ∧ (IsSquare j → j ∉ V Q)

/-- One failing test per candidate suffices to refute the finite test property. -/
theorem finite_tests {α : Type} (F : Finset α) (eligible : α → Prop) (test : α → ℤ → Prop)
    (h : ∀ S : Finset ℤ, S.card ≤ F.card →
      ∃ Q ∈ F, eligible Q ∧ ∀ j ∈ S, test Q j) :
    ∃ Q ∈ F, eligible Q ∧ ∀ j, test Q j := by
  classical
  by_contra! hn
  have fail (Q : α) : ∃ j : ℤ, Q ∈ F → eligible Q → ¬ test Q j := by
    by_cases he : Q ∈ F ∧ eligible Q
    · obtain ⟨j,hj⟩ := hn Q he.1 he.2
      exact ⟨j,fun _ _ => hj⟩
    exact ⟨0,fun hq he' => (he ⟨hq,he'⟩).elim⟩
  choose f hf using fail
  obtain ⟨Q,hq,he,ht⟩ := h (F.image f) card_image_le
  exact hf Q hq he (ht (f Q) (mem_image_of_mem f hq))

theorem square_quadruple (n : ℤ) : IsSquare (4*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨t,ht⟩
    have hd : (2:ℤ) ∣ t*t := ⟨2*n,by linarith⟩
    have hd' := (show Prime (2:ℤ) from Int.prime_two).dvd_mul.mp hd
    obtain ⟨k,rfl⟩ := hd'.elim id id
    exact ⟨k,by linarith⟩
  · rintro ⟨t,rfl⟩
    exact ⟨2*t, by ring⟩

theorem four_descent (V : Set ℤ)
    (cover : ∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n → n ∈ V)
    (step : ∀ n ∈ V, 4*n ∈ V) (n : ℤ) (hn : 0 < n) (hs : ¬ IsSquare n) :
    n ∈ V := by
  induction m : n.toNat using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases hd : 4 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      exact step k (ih k.toNat (by omega) k (by omega) (mt (square_quadruple k).mpr hs) rfl)
    exact cover n hn hd hs

/-- Maximize the positive range among the initial polynomial and the eligible
members of the finite family. Finite testing forces this maximal range to be
closed under multiplication by four. -/
theorem main : H1 → H2 → type_of% @OMA.S_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074.main := by
  classical
  rintro ⟨P₀,h₀,s₀⟩ ⟨F,hF⟩
  let V := fun P : MvPolynomial (Fin 2) ℤ =>
    {n : ℤ | 0 < n ∧ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n}
  let good := fun P : MvPolynomial (Fin 2) ℤ =>
    (∀ n : ℤ, 0 < n → ¬ 4 ∣ n → ¬ IsSquare n → n ∈ V P) ∧
    (∀ n ∈ V P, ¬ IsSquare n)
  let G := (insert P₀ F).filter good
  have hG : G.Nonempty := ⟨P₀,mem_filter.mpr ⟨mem_insert_self _ _,h₀,s₀⟩⟩
  obtain ⟨P,hP,hmax⟩ := G.exists_maximalFor V hG
  obtain ⟨hc,hs⟩ := (show good P from (mem_filter.mp hP).2)
  have cover (n : ℤ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hns : ¬ IsSquare n) :
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n := (hc n hn h4 hns).2
  have avoid (x y k : ℤ) (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
      (he : eval ![x,y] P = k^2) : False :=
    hs (k^2) ⟨by positivity,x,y,hx,hy,he⟩ ⟨k,pow_two k⟩
  have extend := hF P hc hs (degree_at_least_three P cover avoid)
    (leading_obstruction P cover avoid) (directional_curvature P cover avoid)
    (norm_obstruction (f := fun x y => eval ![x,y] P) cover)
    (no_outer_composition (f := fun x y => eval ![x,y] P) cover)
    (by
      intro L
      obtain ⟨A,ha,h⟩ := escape_lines P cover avoid L
      refine ⟨A,ha,fun T ht => ?_⟩
      obtain ⟨n,h₁,h₂,_,_,hv,hw⟩ := h T ht
      exact ⟨n,⟨lt_of_le_of_lt (by positivity) h₁,hv⟩,h₁,h₂,hw⟩)
  have step (n : ℤ) (hn : n ∈ V P) : 4*n ∈ V P := by
    by_contra hmiss
    obtain ⟨Q,hq,hnew,ht⟩ := finite_tests F (fun Q => 4*n ∈ V Q)
      (fun Q j => (j ∈ V P → j ∈ V Q) ∧ (IsSquare j → j ∉ V Q)) (extend n hn hmiss)
    have hsub : V P ⊆ V Q := fun j hj => (ht j).1 hj
    have hg : good Q :=
      ⟨fun j hj h4 hns => hsub (hc j hj h4 hns),fun j hj hsq => (ht j).2 hsq hj⟩
    have hback : V Q ⊆ V P := hmax (mem_filter.mpr ⟨mem_insert_of_mem hq,hg⟩) hsub
    exact hmiss (hback hnew)
  exact ⟨P,fun n hn => ⟨fun hns => (four_descent (V P) hc step n hn hns).2,
    fun h => hs n ⟨hn,h⟩⟩⟩

/-- The two steps are also necessary. A solution supplies a singleton family,
since the quadruple of any positive nonsquare is again a positive nonsquare. -/
theorem steps_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074.main := by
  classical
  refine ⟨fun h => main h.1 h.2,?_⟩
  rintro ⟨Q,hQ⟩
  constructor
  · exact ⟨Q,fun n hn _ hs => ⟨hn,(hQ n hn).mp hs⟩,fun n h => (hQ n h.1).mpr h.2⟩
  refine ⟨{Q},?_⟩
  intro P _ hs _ _ _ _ _ _ n hn _ S _
  refine ⟨Q,mem_singleton_self _,?_,?_⟩
  · have hp : 0 < 4*n := mul_pos (by decide) hn.1
    exact ⟨hp,(hQ _ hp).mp (mt (square_quadruple n).mp (hs n hn))⟩
  intro j _
  exact ⟨fun hj => ⟨hj.1,(hQ j hj.1).mp (hs j hj)⟩,fun hsq hj =>
    (hQ j hj.1).mpr hj.2 hsq⟩

end OMA.R_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074_R1
