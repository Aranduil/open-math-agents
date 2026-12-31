import OMAReductions.R_oeis_a392548_R1

/-!
# A392548, small k: reduce the parity question to two coordinate bounds

Source: https://oeis.org/A392548 (Zhining Yang)
Credit: @para1lel

For 1 ≤ k ≤ 1000 the tables of Bennett and Ghadermarzi, *Mordell's equation: a classical
approach*, DOI 10.1112/S1461157015000182, suggest two useful cutoffs. See the negative
constants D = -k² at https://personal.math.ubc.ca/~bennett/BeGa-data.html.
Here they are required only for solutions with a common split prime divisor of k and y.
After dividing out p we get Y² + m² = pX³, with k = pm and x = pX. The even case
k = 10 lifts to k = 80 by (x,y) ↦ (4x,8y), leaving just one curve in H2.
Below the cutoffs the kernel checks upper bounds on the counts for every odd k and for three selected even k. The even examples attain
their upper bounds, precluding all odd minima with n > 1.

If no prime congruent to 1 modulo 4 divides both k and y, then k+iy is a Gaussian cube.
This is proved here by descent on x and forces the desired cutoffs.

For each fixed x, the possible y are squeezed between two integer square roots by k ≤ 1000.
A single sweep over x suffices since k can be reconstructed from x and y.
-/

namespace OMA.R_oeis_a392548_R1_H1_R1

open OMA.S_oeis_a392548

/-- Odd k = pm, after removing a common split prime factor p. -/
def H1 : Prop := ∀ p m : ℕ, p.Prime → p % 4 = 1 → Odd m → p * m ≤ 1000 →
  ∀ X Y : ℤ, Y ^ 2 + (m : ℤ) ^ 2 = p * X ^ 3 → (p : ℤ) * X < 65536

/-- The single auxiliary cubic remaining for all even witnesses. -/
def H2 : Prop := ∀ X Y : ℤ, Y ^ 2 + 256 = 5 * X ^ 3 → X < 52

/-- Inert primes divide both coordinates whenever they divide the norm. -/
theorem inert_step (p : ℕ) (hp : p.Prime) (hr : p % 4 = 3)
    (a b c : ℤ) (e : a ^ 2 + b ^ 2 = p * c) :
    ∃ r s : ℤ, a = p * r ∧ b = p * s ∧ c = p * (r ^ 2 + s ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have prime := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hr
  have div : (p : GaussianInt) ∣ (⟨a,b⟩ : GaussianInt) * ⟨a,-b⟩ := by
    refine ⟨(c : GaussianInt), ?_⟩
    ext <;> simp <;> nlinarith
  have both : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
    rcases prime.dvd_or_dvd div with ⟨z, h⟩ | ⟨z, h⟩
    · have r := congrArg Zsqrtd.re h
      have s := congrArg Zsqrtd.im h
      simp at r s
      exact ⟨⟨_, r⟩, ⟨_, s⟩⟩
    · have r := congrArg Zsqrtd.re h
      have s := congrArg Zsqrtd.im h
      simp at r s
      exact ⟨⟨_, r⟩, ⟨-z.im, by rw [mul_neg]; omega⟩⟩
  obtain ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩ := both
  refine ⟨r, s, rfl, rfl, mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) ?_⟩
  linear_combination -e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/mo-50661.R1.H1.lean#L120-L142 (via LTS Wiki)
private lemma gaussianInt_unit_is_cube (u : GaussianIntˣ) :
    ∃ v : GaussianInt, (u : GaussianInt) = v ^ 3 := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit
  have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    simpa [Zsqrtd.norm, pow_two] using hnorm
  have hre_lo : -1 ≤ (u : GaussianInt).re := by nlinarith
  have hre_hi : (u : GaussianInt).re ≤ 1 := by nlinarith
  have him_lo : -1 ≤ (u : GaussianInt).im := by nlinarith
  have him_hi : (u : GaussianInt).im ≤ 1 := by nlinarith
  generalize hre : (u : GaussianInt).re = a at hsq hre_lo hre_hi
  generalize him : (u : GaussianInt).im = b at hsq him_lo him_hi
  have hu_eq : (u : GaussianInt) = ⟨a, b⟩ := by
    ext
    · exact hre
    · exact him
  rw [hu_eq]
  interval_cases a <;> interval_cases b
  all_goals try omega
  · exact ⟨⟨-1, 0⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨0, 1⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨0, -1⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨1, 0⟩, by ext <;> simp [pow_succ]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ef96307bebb118f2886696a0620199afdf0c5dc/proofs/mo-50661.R1.H1.lean#L144-L149 (via LTS Wiki)
private lemma gaussianInt_exists_cube_of_coprime_mul_eq_cube {a b c : GaussianInt}
    (hcop : IsCoprime a b) (h : a * b = c ^ 3) : ∃ d : GaussianInt, a = d ^ 3 := by
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  obtain ⟨v, hv⟩ := gaussianInt_unit_is_cube u
  refine ⟨d * v, ?_⟩
  rw [mul_pow, ← hv, hu]

theorem primitive_cube (x : ℕ) (a b : ℤ) (eq : a ^ 2 + b ^ 2 = (x : ℤ) ^ 3)
    (hx : Odd x) (h : x.Coprime a.natAbs) : ∃ z : GaussianInt, (⟨a, b⟩ : GaussianInt) = z ^ 3 := by
  let α : GaussianInt := ⟨a,b⟩
  let β : GaussianInt := ⟨a,-b⟩
  have prod : α * β = (x : GaussianInt) ^ 3 := by
    ext <;> simp [α, β, pow_succ] <;> nlinarith
  have hcop : IsCoprime (x : ℤ) (2 * a) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_mul]
    exact (Nat.coprime_two_right.mpr hx).mul_right h
  have cop : IsCoprime (α * β) (α + β) := by
    have ha : α + β = ((2 * a : ℤ) : GaussianInt) := by ext <;> simp [α, β]; ring
    rw [prod, ha]
    have mapped := (hcop.map (Int.castRingHom GaussianInt)).pow_left (m := 3)
    rw [map_natCast] at mapped
    exact mapped
  apply gaussianInt_exists_cube_of_coprime_mul_eq_cube _ prod
  simpa using cop.of_mul_left_left.add_mul_left_right (-1)

theorem peel_inert (p t : ℕ) (hp : p.Prime) (hr : p % 4 = 3)
    (a b : ℤ) (eq : a ^ 2 + b ^ 2 = ((p : ℤ) * t) ^ 3) :
    ∃ (w : ℕ) (r s : ℤ), t = p * w ∧ a = (p : ℤ) ^ 3 * r ∧ b = (p : ℤ) ^ 3 * s ∧
      r ^ 2 + s ^ 2 = (w : ℤ) ^ 3 := by
  have pn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a₁, b₁, ha₁, hb₁, e₁⟩ := inert_step p hp hr a b ((p : ℤ) ^ 2 * t ^ 3)
    (by rw [eq]; ring)
  obtain ⟨a₂, b₂, ha₂, hb₂, e₂⟩ := inert_step p hp hr a₁ b₁ ((t : ℤ) ^ 3) (by
    apply mul_left_cancel₀ pn
    linear_combination -e₁)
  have d : p ∣ t ^ 3 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow]
    exact ⟨_, e₂⟩
  obtain ⟨w, rfl⟩ := hp.dvd_of_dvd_pow d
  rw [Nat.cast_mul] at e₂
  obtain ⟨r, s, ha₃, hb₃, e₃⟩ := inert_step p hp hr a₂ b₂ (p * (w : ℤ) ^ 3) (by
    apply mul_left_cancel₀ pn
    linear_combination -e₂)
  refine ⟨w, r, s, rfl, ?_, ?_, ?_⟩
  · rw [ha₁, ha₂, ha₃]; ring
  · rw [hb₁, hb₂, hb₃]; ring
  · exact (mul_left_cancel₀ pn e₃).symm

theorem peel_two (a b t : ℤ) (e : a ^ 2 + b ^ 2 = (2 * t) ^ 3) :
    ∃ r s : ℤ, a = 2 * (r - s) ∧ b = 2 * (r + s) ∧ r ^ 2 + s ^ 2 = t ^ 3 := by
  have table : ∀ i j : Fin 8, ((i.val : ℤ) ^ 2 % 8 + (j.val : ℤ) ^ 2 % 8) % 8 = 0 →
      ((i.val : ℤ) + j.val) % 4 = 0 ∧ ((j.val : ℤ) - i.val) % 4 = 0 := by decide +kernel
  have rem : (a ^ 2 + b ^ 2) % 8 = 0 := by rw [e, mul_pow]; omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod, Int.mul_emod b] at rem
  let i : Fin 8 := ⟨(a % 8).toNat, by omega⟩
  let j : Fin 8 := ⟨(b % 8).toNat, by omega⟩
  have hi : (i.val : ℤ) = a % 8 := by dsimp [i]; omega
  have hj : (j.val : ℤ) = b % 8 := by dsimp [j]; omega
  have pair := table i j (by rw [hi,hj,pow_two,pow_two]; exact rem)
  let r := (a + b) / 4
  let s := (b - a) / 4
  have hr : a = 2 * (r - s) := by dsimp [r,s]; omega
  have hs : b = 2 * (r + s) := by dsimp [r,s]; omega
  refine ⟨r, s, hr, hs, ?_⟩
  rw [hr, hs] at e
  nlinarith

/-- If no split prime divides both coordinates, the Gaussian integer is a cube.
The two exceptional descents remove (−1+i)³ and the cube of an inert prime. -/
theorem cube_descent (x : ℕ) (hx : 0 < x) (a b : ℤ)
    (e : a ^ 2 + b ^ 2 = (x : ℤ) ^ 3)
    (h : ∀ p : ℕ, p.Prime → p % 4 = 1 → (p : ℤ) ∣ a → (p : ℤ) ∣ b → False) :
    ∃ z : GaussianInt, (⟨a, b⟩ : GaussianInt) = z ^ 3 := by
  induction x using Nat.strong_induction_on generalizing a b with
  | h x ih =>
    by_cases odd : Odd x
    · by_cases cop : x.Coprime a.natAbs
      · exact primitive_cube x a b e odd cop
      obtain ⟨p, hp, px, pa⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
      have pa' : (p : ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using pa)
      have pb : (p : ℤ) ∣ b := by
        have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        apply prime.dvd_of_dvd_pow (n := 2)
        rw [eq_sub_of_add_eq' e]
        exact dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr px) (by decide))
          (dvd_pow pa' (by decide))
      have hr : p % 4 = 3 := by
        have hn : p ≠ 2 := by
          rintro rfl
          exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp odd) px
        have hp' := hp.eq_two_or_odd
        have hn' : p % 4 ≠ 1 := fun eq => h p hp eq pa' pb
        omega
      obtain ⟨t, rfl⟩ := px
      rw [Nat.cast_mul] at e
      obtain ⟨w, r, s, rfl, ha, hb, eq⟩ := peel_inert p t hp hr a b e
      have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
      have lt : w < p * (p * w) := by
        have h1 := Nat.mul_lt_mul_of_pos_right hp.one_lt hw
        have h2 := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hp.pos hw)
        omega
      obtain ⟨z, hz⟩ := ih w lt hw r s eq (fun q hq mod dr ds =>
        h q hq mod (ha.symm ▸ dvd_mul_of_dvd_right dr _) (hb.symm ▸ dvd_mul_of_dvd_right ds _))
      refine ⟨(p : GaussianInt) * z, ?_⟩
      rw [mul_pow, ← hz]
      ext <;> simp [pow_succ] <;> first | linear_combination ha | linear_combination hb
    · have even : 2 ∣ x := by rw [Nat.odd_iff] at odd; omega
      obtain ⟨t, rfl⟩ := even
      rw [Nat.cast_mul, Nat.cast_ofNat] at e
      obtain ⟨r, s, ha, hb, eq⟩ := peel_two a b t e
      obtain ⟨z, hz⟩ := ih t (by omega) (by omega) r s eq (fun q hq mod dr ds =>
        h q hq mod (ha.symm ▸ dvd_mul_of_dvd_right (dvd_sub dr ds) _)
          (hb.symm ▸ dvd_mul_of_dvd_right (dvd_add dr ds) _))
      refine ⟨(⟨-1, 1⟩ : GaussianInt) * z, ?_⟩
      rw [mul_pow, ← hz]
      ext <;> simp [pow_succ] <;> first | linear_combination ha | linear_combination hb

/- A cube in the Gaussian integers has real coordinate r(r²−3s²).
For each |r| ≤ 1000 it suffices to test a short interval around |r|/√3. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem cube_bounds (k x : ℕ) (hk : 0 < k) (hk' : k ≤ 1000)
    (u v : ℤ) (realpart : (k : ℤ) = u * (u ^ 2 - 3 * v ^ 2))
    (norm : (x : ℤ) = u ^ 2 + v ^ 2) :
    (Odd k → x < 65536) ∧ ((k = 2 ∨ k = 10 ∨ k = 80) → x < 256) := by
  let gap (r s : ℕ) := (r ^ 2 - 3 * s ^ 2) + (3 * s ^ 2 - r ^ 2)
  let lo (r : ℕ) := ((r ^ 2 - 1000) / 3).sqrt
  let hi (r : ℕ) := ((r ^ 2 + 1000) / 3).sqrt
  have table : ∀ i : Fin 1001, let r := i.val;
      (List.range (hi r + 1 - lo r)).all (fun t =>
        let s := lo r + t
        let m := r * gap r s
        decide (m ≤ 1000 → (m % 2 = 1 → r ^ 2 + s ^ 2 < 65536) ∧
            ((m = 2 ∨ m = 10 ∨ m = 80) → r ^ 2 + s ^ 2 < 256))) = true := by decide +kernel
  let r := u.natAbs
  let s := v.natAbs
  have ur : ((r ^ 2 : ℕ) : ℤ) = u ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq u
  have vs : ((s ^ 2 : ℕ) : ℤ) = v ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq v
  have xn : x = r ^ 2 + s ^ 2 := by omega
  have kn : k = r * gap r s := by
    have d : (u ^ 2 - 3 * v ^ 2).natAbs = gap r s := by dsimp [gap]; omega
    have e := congrArg Int.natAbs realpart
    rwa [Int.natAbs_natCast, Int.natAbs_mul, d] at e
  have hr : r ≤ 1000 := le_trans (Nat.le_of_dvd hk ⟨_, kn⟩) hk'
  have hd : gap r s ≤ 1000 := le_trans (Nat.le_of_dvd hk
    ⟨_, kn.trans (mul_comm _ _)⟩) hk'
  dsimp [gap] at hd
  have lower : lo r ≤ s := by
    have h := Nat.sqrt_le_sqrt (show (r ^ 2 - 1000) / 3 ≤ s ^ 2 by omega)
    rwa [Nat.sqrt_eq'] at h
  have upper : s ≤ hi r := Nat.le_sqrt'.mpr (by omega)
  have bound := List.all_eq_true.mp (table ⟨r, by omega⟩) (s - lo r)
    (List.mem_range.mpr (show s - lo r < hi r + 1 - lo r by omega))
  simp only [decide_eq_true_eq] at bound
  rw [Nat.add_sub_of_le lower] at bound
  rw [xn, kn, Nat.odd_iff]
  exact bound (kn ▸ hk')

theorem small_if_no_split (k x : ℕ) (hk : 0 < k) (hk' : k ≤ 1000) (y : ℤ)
    (he : y ^ 2 + (k : ℤ) ^ 2 = (x : ℤ) ^ 3)
    (h : ∀ p : ℕ, p.Prime → p % 4 = 1 → p ∣ k → (p : ℤ) ∣ y → False) :
    (Odd k → x < 65536) ∧ ((k = 2 ∨ k = 10 ∨ k = 80) → x < 256) := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by
    rintro rfl
    norm_num at he
    nlinarith [sq_nonneg y, sq_pos_of_pos (show (0 : ℤ) < k by omega)])
  obtain ⟨⟨u, v⟩, hc⟩ := cube_descent x hx k y ((add_comm _ _).trans he)
    (fun p hp hr dk dy => h p hp hr (Int.natCast_dvd_natCast.mp dk) dy)
  have hk0 := congrArg Zsqrtd.re hc
  have hy0 := congrArg Zsqrtd.im hc
  simp [pow_succ] at hk0 hy0
  refine cube_bounds k x hk hk' u v ?_ ?_
  · linear_combination hk0
  · apply (show Odd 3 by decide).pow_injective
    change (x : ℤ) ^ 3 = (u ^ 2 + v ^ 2) ^ 3
    rw [← he, hk0, hy0]
    ring

theorem remove_split (p m : ℕ) (hp : p.Prime) (x y : ℤ)
    (eq : y ^ 2 + ((p : ℤ) * m) ^ 2 = x ^ 3) (dy : (p : ℤ) ∣ y) :
    ∃ X Y : ℤ, x = p * X ∧ Y ^ 2 + (m : ℤ) ^ 2 = p * X ^ 3 := by
  have pi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have dx : (p : ℤ) ∣ x := by
    apply pi.dvd_of_dvd_pow (n := 3)
    rw [← eq]
    exact dvd_add (dvd_pow dy (by decide)) (dvd_pow (dvd_mul_right _ _) (by decide))
  obtain ⟨X, rfl⟩ := dx
  obtain ⟨Y, rfl⟩ := dy
  refine ⟨X, Y, rfl, mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) ?_⟩
  linear_combination eq

theorem coordinate_bounds (h1 : H1) (h2 : H2) (k : ℕ) (hk : k ≤ 1000) (z : ℤ × ℤ)
    (hz : z ∈ solutions k) (nonneg : 0 ≤ z.1) :
    (Odd k → z.1 < 65536) ∧ ((k = 2 ∨ k = 10 ∨ k = 80) → z.1 < 256) := by
  by_cases split : ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ k ∧ (p : ℤ) ∣ z.2
  · obtain ⟨p, hp, hr, dk, dy⟩ := split
    have eq : z.2 ^ 2 + (k : ℤ) ^ 2 = z.1 ^ 3 := eq_sub_iff_add_eq.mp hz.2
    constructor
    · intro ho
      obtain ⟨m, rfl⟩ := dk
      rw [Nat.cast_mul] at eq
      obtain ⟨X, Y, hx, e⟩ := remove_split p m hp z.1 z.2 eq dy
      rw [hx]
      exact h1 p m hp hr (Nat.odd_mul.mp ho).2 hk X Y e
    intro even
    have hp5 : p = 5 := by
      have d : p ∣ 80 := dk.trans (by rcases even with rfl | rfl | rfl <;> decide)
      have d' : p ∣ 2 ^ 4 * 5 := d
      have hh : p = 2 ∨ p = 5 := by
        rcases hp.dvd_mul.mp d' with d2 | d5
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp
            (hp.dvd_of_dvd_pow d2))
        · exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp d5)
      omega
    subst p
    have hk' : k = 10 ∨ k = 80 := by omega
    rcases hk' with rfl | rfl
    · obtain ⟨X, Y, hx, e⟩ := remove_split 5 2 hp z.1 z.2 (by norm_num; exact eq) dy
      have bound := h2 (4 * X) (8 * Y) (by norm_num at e; linear_combination 64 * e)
      omega
    · obtain ⟨X, Y, hx, e⟩ := remove_split 5 16 hp z.1 z.2 (by norm_num; exact eq) dy
      have bound := h2 X Y (by norm_num at e; exact e)
      omega
  · by_cases pos : 0 < k
    · have eq : z.2 ^ 2 + (k : ℤ) ^ 2 = (z.1.toNat : ℤ) ^ 3 := by
        rw [Int.toNat_of_nonneg nonneg]
        exact eq_sub_iff_add_eq.mp hz.2
      have pair := small_if_no_split k z.1.toNat pos hk z.2 eq
        (fun p hp hr dk dy => split ⟨p, hp, hr, dk, dy⟩)
      exact ⟨fun ho => by have := pair.1 ho; omega, fun he => by have := pair.2 he; omega⟩
    · rw [Nat.odd_iff]
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
theorem bounded_counts (h1 : H1) (h2 : H2) :
    ∀ k : ℕ, k ≤ 1000 → (k % 2 = 1 ∨ k = 2 ∨ k = 10 ∨ k = 80) →
      (solutions k).Finite ∧ (solutions k).ncard ≤
        if k < 2 then 1 else if k < 10 then 2 else if k < 80 then 3 else 4 := by
  let pairs : List (ℕ × List ℕ) :=
    [(1, [1]), (2, [2, 5]), (5, [5]), (7, [65]), (9, [13]), (10, [5, 10, 34]), (11, [5]), (17,
     [17]), (27, [9]), (35, [25]), (37, [37, 185]), (39, [13]), (47, [17]), (51, [85]), (65,
     [29, 65]), (73, [1825]), (75, [25]), (80, [20, 40, 136, 185]), (95, [10685]), (97,
     [12545]), (101, [101]), (107, [37]), (115, [41]), (117, [25]), (125, [25]), (135, [45,
     2701]), (143, [157]), (145, [29, 125, 145, 865]), (187, [389]), (189, [585]), (191, [65]),
     (197, [197]), (205, [41]), (215, [365]), (219, [73]), (243, [117]), (257, [257]), (259,
     [53]), (265, [305, 1325]), (285, [85]), (297, [45, 97]), (299, [101, 233]), (305, [61]),
     (323, [85]), (325, [325]), (327, [109]), (341, [1285]), (343, [49]), (369, [7585]), (371,
     [53]), (377, [65]), (401, [401]), (413, [85]), (415, [61, 65]), (431, [145]), (445, [89,
     1865]), (455, [65]), (459, [153]), (481, [65, 221]), (485, [485]), (495, [289]), (505,
     [65]), (549, [73]), (577, [577]), (587, [197]), (595, [85]), (609, [1885]), (615, [205]),
     (621, [85]), (625, [125]), (663, [3757]), (677, [677]), (729, [81]), (755, [85]), (765,
     [85]), (767, [257, 4637]), (781, [185]), (785, [785]), (791, [113]), (793, [205]), (795,
     [265]), (803, [137]), (809, [4045]), (815, [30365]), (835, [89]), (845, [169]), (851,
     [185]), (873, [97, 109]), (875, [1625]), (901, [901]), (909, [505]), (915, [6649]), (925,
     [821]), (935, [1105]), (945, [225]), (955, [64585]), (971, [325]), (975, [481]), (999,
     [145, 333, 1665])]
  let xs (k : ℕ) := (pairs.lookup k).getD []
  -- Unroll Newton iteration. Its accuracy need not be assumed: band checks
  -- both inequalities used to confine y.
  let root (a : ℕ) :=
    let step (r : ℕ) := (r + a / r) / 2
    let start := 1 <<< (a.log2 / 2 + 1)
    let mid := step (step (step (step start)))
    min mid (step mid)
  let check (x y : ℕ) : Bool :=
    let d := x ^ 3 - y ^ 2
    if d % 8 = 1 ∧ d ≤ 1000000 then
      let k := d.sqrt
      if k ^ 2 = d then decide (x ∈ xs k) else true
    else true
  let lowerEdge (x : ℕ) := if x < 6400 then root (x ^ 3 - 1000000) else root (x ^ 3)
  let band (x : ℕ) : Bool :=
    let lo := lowerEdge x
    let hi := root (x ^ 3)
    decide (x ^ 3 < (hi + 1) ^ 2 ∧ (lo = 0 ∨ (lo - 1) ^ 2 + 1000000 < x ^ 3)) &&
      (List.range (hi / 4 + 1 - lo / 4)).all fun i =>
        check x (4 * (lo / 4 + i) + x % 8 / 2)
  -- Eight independent blocks keep peak memory down.
  have cert : ∀ (i : Fin 8) (j : Fin 32) (l : Fin 64),
      band (4 * (2048 * i.val + 64 * j.val + l.val) + 1) = true := by
    intro i
    fin_cases i <;> decide +kernel
  let small (k x : ℕ) := (x ^ 3 - k ^ 2).sqrt ^ 2 + k ^ 2 = x ^ 3 → x ∈ xs k
  have evenCert : ∀ x : Fin 256, small 2 x.val ∧ small 10 x.val ∧ small 80 x.val := by
    unfold small
    decide +kernel
  have caps : ∀ k : Fin 1001, (xs k.val).length ≤
      if k.val < 2 then 1 else if k.val < 10 then 2 else if k.val < 80 then 3 else 4 :=
    by decide +kernel
  intro k hk hk'
  have project : ∀ p ∈ solutions k, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      p.2.toNat ^ 2 + k ^ 2 = p.1.toNat ^ 3 := by
    rintro ⟨a, b⟩ ⟨hb, e⟩
    change 0 ≤ b at hb
    change b ^ 2 = a ^ 3 - (k : ℤ) ^ 2 at e
    have ha : 0 ≤ a := by
      by_contra! hn
      have neg : a ^ 3 < 0 := by
        rw [pow_succ]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn.ne) hn
      nlinarith [sq_nonneg b, sq_nonneg (k : ℤ)]
    refine ⟨ha, hb, ?_⟩
    have e' : (b.toNat : ℤ) ^ 2 + (k : ℤ) ^ 2 = (a.toNat : ℤ) ^ 3 := by
      rw [Int.toNat_of_nonneg hb, Int.toNat_of_nonneg ha]
      omega
    change b.toNat ^ 2 + k ^ 2 = a.toNat ^ 3
    exact_mod_cast e'
  let f : ℤ × ℤ → ℕ := fun p => p.1.toNat
  have hinj : Set.InjOn f (solutions k) := by
    intro p hp q hq he
    obtain ⟨hp1, hp2, hep⟩ := project p hp
    obtain ⟨hq1, hq2, heq⟩ := project q hq
    change p.1.toNat = q.1.toNat at he
    rw [he] at hep
    have h : p.2.toNat = q.2.toNat := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)
    exact Prod.ext (by omega) (by omega)
  have maps : Set.MapsTo f (solutions k) (↑(xs k).toFinset : Set ℕ) := by
    intro p hp
    obtain ⟨hp1, hp2, he⟩ := project p hp
    let x := p.1.toNat
    let y := p.2.toNat
    change y ^ 2 + k ^ 2 = x ^ 3 at he
    apply Finset.mem_coe.mpr
    apply List.mem_toFinset.mpr
    change x ∈ xs k
    rcases hk' with odd | even
    · have hx : x < 65536 := by
        have he' := (coordinate_bounds h1 h2 k hk p hp hp1).1 (Nat.odd_iff.mpr odd)
        dsimp [x]
        omega
      have parity : k ^ 2 % 8 = 1 := by
        rw [Nat.pow_mod]
        have h : ∀ r : Fin 8, r.val % 2 = 1 → r.val ^ 2 % 8 = 1 := by decide +kernel
        exact h ⟨k % 8, by omega⟩ (show k % 8 % 2 = 1 by omega)
      have rem : x % 4 = 1 ∧ y % 4 = x % 8 / 2 := by
        have residues : ∀ a b : Fin 8, (b.val ^ 2 % 8 + 1) % 8 = a.val ^ 3 % 8 →
            a.val % 4 = 1 ∧ b.val % 4 = a.val / 2 := by decide +kernel
        have e := congrArg (· % 8) he
        change (y ^ 2 + k ^ 2) % 8 = x ^ 3 % 8 at e
        rw [Nat.add_mod, parity, Nat.pow_mod, Nat.pow_mod x] at e
        have r : x % 8 % 4 = 1 ∧ y % 8 % 4 = x % 8 / 2 :=
          residues ⟨x % 8, by omega⟩ ⟨y % 8, by omega⟩ e
        omega
      have test := cert ⟨x / 8192, by omega⟩ ⟨x / 256 % 32, by omega⟩ ⟨x / 4 % 64, by omega⟩
      change band (4 * (2048 * (x / 8192) + 64 * (x / 256 % 32) + x / 4 % 64) + 1) = true at test
      rw [show 4 * (2048 * (x / 8192) + 64 * (x / 256 % 32) + x / 4 % 64) + 1 = x by omega] at test
      simp only [band, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at test
      let lo := lowerEdge x
      have hk2 : k ^ 2 ≤ 1000000 := Nat.pow_le_pow_left hk 2
      have lower : lo ≤ y := by
        by_contra! hy
        have hn : lo ≠ 0 := by omega
        have hl : (lo - 1) ^ 2 + 1000000 < x ^ 3 := test.1.2.resolve_left hn
        have h := Nat.pow_le_pow_left (show y ≤ lo - 1 by omega) 2
        omega
      have upper : y ≤ root (x ^ 3) := by
        have h := test.1.1
        by_contra! hy
        have h' := Nat.pow_le_pow_left (show root (x ^ 3) + 1 ≤ y by omega) 2
        omega
      have result := test.2 (y / 4 - lo / 4) (List.mem_range.mpr
        (show y / 4 - lo / 4 < root (x ^ 3) / 4 + 1 - lo / 4 by omega))
      change check x (4 * (lo / 4 + (y / 4 - lo / 4)) + x % 8 / 2) = true at result
      rw [show 4 * (lo / 4 + (y / 4 - lo / 4)) + x % 8 / 2 = y by omega] at result
      simp only [check, show x ^ 3 - y ^ 2 = k ^ 2 by omega, parity, hk2, and_self,
        Nat.sqrt_eq', if_true, decide_eq_true_eq] at result
      exact result
    · have hx : x < 256 := by
        have hx' := (coordinate_bounds h1 h2 k hk p hp hp1).2 even
        dsimp [x]
        omega
      have s : small k x := by
        obtain ⟨s2, s10, s80⟩ := evenCert ⟨x, hx⟩
        rcases even with rfl | rfl | rfl
        · exact s2
        · exact s10
        · exact s80
      apply s
      rw [show x ^ 3 - k ^ 2 = y ^ 2 by omega, Nat.sqrt_eq']
      exact he
  have fin := (xs k).toFinset.finite_toSet
  refine ⟨Set.Finite.of_injOn maps hinj fin, ?_⟩
  have card := Set.ncard_le_ncard_of_injOn f maps hinj fin
  rw [Set.ncard_coe_finset] at card
  exact card.trans ((List.toFinset_card_le _).trans (caps ⟨k, by omega⟩))

theorem main : H1 → H2 → OMA.R_oeis_a392548_R1.H1 := by
  intro h1 h2 n hn k hk least
  have upper := bounded_counts h1 h2
  have count2 : (solutions 2).ncard = 2 := by
    obtain ⟨fin, bound⟩ := upper 2 (by decide) (by decide)
    let s : Finset (ℤ × ℤ) := {(2, 2), (5, 11)}
    have sub : (↑s : Set (ℤ × ℤ)) ⊆ solutions 2 := by
      intro p
      simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> norm_num [solutions]
    have lower := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset, show s.card = 2 by decide +kernel] at lower
    exact Nat.le_antisymm bound lower
  have count10 : (solutions 10).ncard = 3 := by
    obtain ⟨fin, bound⟩ := upper 10 (by decide) (by decide)
    let s : Finset (ℤ × ℤ) := {(5, 5), (10, 30), (34, 198)}
    have sub : (↑s : Set (ℤ × ℤ)) ⊆ solutions 10 := by
      intro p
      simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> norm_num [solutions]
    have lower := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset, show s.card = 3 by decide +kernel] at lower
    exact Nat.le_antisymm bound lower
  have count80 : (solutions 80).ncard = 4 := by
    obtain ⟨fin, bound⟩ := upper 80 (by decide) (by decide)
    let s : Finset (ℤ × ℤ) := {(20, 40), (40, 240), (136, 1584), (185, 2515)}
    have sub : (↑s : Set (ℤ × ℤ)) ⊆ solutions 80 := by
      intro p
      simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl) <;> norm_num [solutions]
    have lower := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset, show s.card = 4 by decide +kernel] at lower
    exact Nat.le_antisymm bound lower
  by_contra ne
  have odd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ne)
  have limit := (upper k hk (.inl odd)).2
  have eqn : (solutions k).ncard = n := least.1.2
  have nr : n = 2 ∨ n = 3 ∨ n = 4 := by split_ifs at limit <;> omega
  rcases nr with rfl | rfl | rfl
  · have h : k ≤ 2 := least.2 ⟨by decide, count2⟩
    split_ifs at limit <;> omega
  · have h : k ≤ 10 := least.2 ⟨by decide, count10⟩
    split_ifs at limit <;> omega
  · have h : k ≤ 80 := least.2 ⟨by decide, count80⟩
    split_ifs at limit <;> omega

end OMA.R_oeis_a392548_R1_H1_R1
