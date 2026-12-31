import OMAStatements.S_oeis_a262816

-- Credit: @huynd2210
-- A262816, part (i) of Sun's conjecture.
-- Earlier binary coefficient and pointwise factorization approaches:
-- https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/oeis-a262816.R1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/oeis-a262816.R1.H2.R1.lean

namespace OMA.R_oeis_a262816_R2
open Finset

/- Take the shifts whose residual is nonsquare modulo 3, 5 or 8, avoiding
the inert primes 13, 17 and 19. Further sift by inert primes p with p^12 ≤ n.
The first estimate is a lower sieve bound. The second is an upper bound
on a first moment, counting each prime of odd valuation separately. -/

/-- The lower estimate is needed only once the additional sieve starts. -/
def H1 : Prop :=
  ∀ n : ℕ, 23^12 ≤ n →
  ∀ X : Finset ℕ, (∀ x, x ∈ X ↔ x^3 ≤ n ∧
    (let r := ((n%120)+120-(x^3)%120)%120
     r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3) ∧
    24*x^3%13 ≠ (24*(n%13)+1)%13 ∧ 24*x^3%17 ≠ (24*(n%17)+1)%17 ∧
    24*x^3%19 ≠ (24*(n%19)+1)%19) →
  let P := (range (n+1)).filter (fun p => p.Prime ∧ 23 ≤ p ∧ 12 ≤ p%24 ∧ p^12 ≤ n)
  let S := X.filter (fun x => ∀ p ∈ P, 24*x^3%p ≠ (24*n+1)%p)
  let V := ∏ p ∈ P, (1 - (((range p).filter (fun x => 24*x^3%p = (24*n+1)%p)).card : ℚ)/p)
  9*(X.card:ℚ)*V + 20 ≤ 10*(S.card:ℚ)

/-- Sum of inert primes counted with weight one at each odd valuation. -/
def H2 : Prop :=
  ∀ n : ℕ, 60^3 ≤ n →
  ∀ X : Finset ℕ, (∀ x, x ∈ X ↔ x^3 ≤ n ∧
    (let r := ((n%120)+120-(x^3)%120)%120
     r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3) ∧
    24*x^3%13 ≠ (24*(n%13)+1)%13 ∧ 24*x^3%17 ≠ (24*(n%17)+1)%17 ∧
    24*x^3%19 ≠ (24*(n%19)+1)%19) →
  let P := (range (n+1)).filter (fun p => p.Prime ∧ 23 ≤ p ∧ 12 ≤ p%24 ∧ p^12 ≤ n)
  let S := X.filter (fun x => ∀ p ∈ P, 24*x^3%p ≠ (24*n+1)%p)
  let V := ∏ p ∈ P, (1 - (((range p).filter (fun x => 24*x^3%p = (24*n+1)%p)).card : ℚ)/p)
  5 * (∑ x ∈ S, let N := 24*(n-x^3)+1
        ((N.primeFactors.filter (fun p => 12 ≤ p%24 ∧ Odd (N.factorization p))).card : ℚ))
    ≤ 9*(X.card:ℚ)*V


-- The reciprocity calculation, Thue's argument and even-coordinate lemma
-- are adapted from @perturbedmuffin and @JeremyDevs.
-- https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/oeis-a262816.R1.H1.lean#L18-L424

lemma mod3_eq_one_or_two_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h3
    · omega
    · exact hp3 h3.symm
  omega

private lemma prime_ge_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  have hge := hp.two_le
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  omega

private lemma prime_int_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ (p : ℤ) ∣ 2 := by
  have hp5 := prime_ge_five hp hp2 hp3
  intro h
  have hN : p ∣ 2 := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((2 : ℕ) : ℤ) from h)
  have hle := Nat.le_of_dvd (by decide) hN
  omega

private lemma prime_int_not_dvd_six {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ (p : ℤ) ∣ 6 := by
  have hp5 := prime_ge_five hp hp2 hp3
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  intro h
  have hN : p ∣ 6 := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((6 : ℕ) : ℤ) from h)
  have hle := Nat.le_of_dvd (by decide) hN
  have hp_eq5 : p = 5 := by omega
  rw [hp_eq5] at hN
  omega

private lemma legendreSym_neg_six {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    legendreSym p (-6) = (if p % 24 < 12 then (1:ℤ) else -1) := by
  have hp : p.Prime := Fact.out
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_mod3 := mod3_eq_one_or_two_of_prime hp hp3
  have h1_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  have h2_ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact prime_int_not_dvd_two hp hp2 hp3 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
  have hleg_neg1 : legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
    split_ifs with h4
    · rw [legendreSym.eq_one_iff p h1_ne]
      simpa using ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · rw [legendreSym.eq_neg_one_iff p]
      simpa using mt ZMod.exists_sq_eq_neg_one_iff.mp (by omega)
  have hleg_2 : legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
    split_ifs with h8
    · rw [legendreSym.eq_one_iff p h2_ne]
      simpa using (ZMod.exists_sq_eq_two_iff hp2).mpr h8
    · rw [legendreSym.eq_neg_one_iff p]
      simpa using mt (ZMod.exists_sq_eq_two_iff hp2).mp h8
  have hqr : legendreSym 3 p * legendreSym p 3 = (-1 : ℤ) ^ (p / 2) := by
    have h := legendreSym.quadratic_reciprocity (p := p) (q := 3) hp2 (by decide) hp3
    simpa using h
  have hpow_neg1 : (-1 : ℤ) ^ (p / 2) = if p % 4 = 1 then 1 else -1 := by
    split_ifs with h4
    · exact Even.neg_one_pow ⟨p / 4, by omega⟩
    · exact Odd.neg_one_pow ⟨p / 4, by omega⟩
  have hleg_3p : legendreSym 3 p = if p % 3 = 1 then 1 else -1 := by
    rw [legendreSym.mod 3 p]
    split_ifs with h3
    · have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
      have h1_3 : ((1 : ℤ) : ZMod 3) ≠ 0 := by
        intro h0
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 3).mp h0
        omega
      rw [hm, legendreSym.eq_one_iff 3 h1_3]
      exact ⟨1, by norm_num⟩
    · have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
      rw [hm, legendreSym.eq_neg_one_iff 3]
      rintro ⟨c, hc⟩
      have hdvd : ((3 : ℕ) : ℤ) ∣ (c.val : ℤ) * (c.val : ℤ) - 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ← hc]
        ring
      have hlt : c.val < 3 := ZMod.val_lt c
      rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2) with hc0 | hc1 | hc2
      · rw [hc0] at hdvd; omega
      · rw [hc1] at hdvd; omega
      · rw [hc2] at hdvd; omega
  have hmul : legendreSym p (-6) = legendreSym p (-1) * (legendreSym p 2 * legendreSym p 3) := by
    have h6 : (-6 : ℤ) = (-1) * (2 * 3) := by norm_num
    rw [h6, legendreSym.mul, legendreSym.mul]
  rw [hpow_neg1, hleg_3p] at hqr
  rw [hmul, hleg_neg1, hleg_2]
  set L : ℤ := legendreSym p 3
  have hcases :
      p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  all_goals
    have hp4 : p % 4 = (p % 24) % 4 := (Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)).symm
    have hp8 : p % 8 = (p % 24) % 8 := (Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)).symm
    have hp3' : p % 3 = (p % 24) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)).symm
    rw [h] at hp4 hp8 hp3' ⊢
    norm_num [hp4, hp8, hp3'] at hqr ⊢
    omega

private lemma exists_sq_add_six_dvd_of_chi_eq_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hchi : (if p % 24 < 12 then (1:ℤ) else -1) = 1) :
    ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 + 6 := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p (-6) = 1 := (legendreSym_neg_six hp2 hp3).trans hchi
  have h6_ne : ((-6 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ -6 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-6) p).mp h0
    exact prime_int_not_dvd_six hp hp2 hp3 (dvd_neg.mp hdvd)
  obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff p h6_ne).mp hleg
  refine ⟨(s.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hs]
  simp

private lemma thue_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {r : ℤ}
    (hr_dvd : (p : ℤ) ∣ r ^ 2 + 6) :
    ∃ x y : ℤ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ x ^ 2 + 6 * y ^ 2 = (k : ℤ) * (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  let A := Nat.sqrt (5 * p / 2)
  let B := Nat.sqrt (2 * p / 5)
  have hcard_gt : p < (A + 1) * (B + 1) := by
    have hA1 : 5 * p / 2 < (A + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (5 * p / 2)
    have hB1 : 2 * p / 5 < (B + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (2 * p / 5)
    set u := (A + 1) ^ 2
    set v := (B + 1) ^ 2
    have hu : 5 * p + 1 ≤ 2 * u := by omega
    have hv : 2 * p + 1 ≤ 5 * v := by omega
    set M := (A + 1) * (B + 1)
    have hM2 : M ^ 2 = u * v := by dsimp [M, u, v]; ring
    have hmul : (5 * p + 1) * (2 * p + 1) ≤ (2 * u) * (5 * v) := Nat.mul_le_mul hu hv
    nlinarith
  have hsum_lt : A ^ 2 + 6 * B ^ 2 < 5 * p := by
    have hA0 : A ^ 2 ≤ 5 * p / 2 := by rw [sq]; exact Nat.sqrt_le (5 * p / 2)
    have hB0 : B ^ 2 ≤ 2 * p / 5 := by rw [sq]; exact Nat.sqrt_le (2 * p / 5)
    set u0 := A ^ 2
    set v0 := B ^ 2
    have hu0 : 2 * u0 ≤ 5 * p - 1 := by omega
    have hv0 : 5 * v0 ≤ 2 * p := by omega
    omega
  let φ : Fin (A + 1) × Fin (B + 1) → ZMod p :=
    fun ij => (ij.1.1 : ZMod p) + (r : ZMod p) * (ij.2.1 : ZMod p)
  have hlt_fintype : Fintype.card (ZMod p) < Fintype.card (Fin (A + 1) × Fin (B + 1)) := by
    rw [ZMod.card p, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard_gt
  obtain ⟨ij₁, ij₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt_fintype
  let x : ℤ := (ij₁.1.1 : ℤ) - (ij₂.1.1 : ℤ)
  let y : ℤ := (ij₁.2.1 : ℤ) - (ij₂.2.1 : ℤ)
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    rw [not_or, Decidable.not_not, Decidable.not_not] at hboth
    apply hne
    ext
    · dsimp [x] at hboth; omega
    · dsimp [y] at hboth; omega
  have hnorm_pos : 0 < x ^ 2 + 6 * y ^ 2 := by
    rcases hxy_ne with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]
  have hx_sq : x ^ 2 ≤ (A : ℤ) ^ 2 := by
    have h1 := ij₁.1.2
    have h2 := ij₂.1.2
    have hxl : -(A : ℤ) ≤ x := by dsimp [x]; omega
    have hxr : x ≤ (A : ℤ) := by dsimp [x]; omega
    nlinarith
  have hy_sq : y ^ 2 ≤ (B : ℤ) ^ 2 := by
    have h1 := ij₁.2.2
    have h2 := ij₂.2.2
    have hyl : -(B : ℤ) ≤ y := by dsimp [y]; omega
    have hyr : y ≤ (B : ℤ) := by dsimp [y]; omega
    nlinarith
  have hnorm_lt : x ^ 2 + 6 * y ^ 2 < 5 * (p : ℤ) := by
    have hsumZ : (A : ℤ) ^ 2 + 6 * (B : ℤ) ^ 2 < 5 * (p : ℤ) := by exact_mod_cast hsum_lt
    linarith
  have hnorm_dvd : (p : ℤ) ∣ x ^ 2 + 6 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hrel : (x : ZMod p) + (r : ZMod p) * (y : ZMod p) = 0 := by
      dsimp [φ] at heq
      dsimp [x, y]
      push_cast
      linear_combination heq
    have hx_eq : (x : ZMod p) = -(r : ZMod p) * (y : ZMod p) := by
      linear_combination hrel
    have hr0 : ((r ^ 2 + 6 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr_dvd
    push_cast at hr0 ⊢
    rw [hx_eq]
    linear_combination ((y : ZMod p) ^ 2) * hr0
  obtain ⟨kZ, hkZ⟩ := hnorm_dvd
  have hpZ_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hk1 : 1 ≤ kZ := by nlinarith
  have hk4 : kZ ≤ 4 := by nlinarith
  refine ⟨x, y, kZ.toNat, by omega, by omega, ?_⟩
  have hk_cast : ((kZ.toNat : ℕ) : ℤ) = kZ := Int.toNat_of_nonneg (by omega)
  rw [hk_cast]
  linarith

private lemma reduce_k_le_four {p k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {x y : ℤ}
    (hxy : x ^ 2 + 6 * y ^ 2 = (k : ℤ) * (p : ℤ)) :
    ∃ a b : ℤ, a ^ 2 + 6 * b ^ 2 = (p : ℤ) ∨ a ^ 2 + 6 * b ^ 2 = 2 * (p : ℤ) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact ⟨x, y, Or.inl (by simpa using hxy)⟩
  · exact ⟨x, y, Or.inr (by push_cast at hxy; linarith)⟩
  · push_cast at hxy
    set qx := x / 3
    set rx := x % 3
    have hx_div : x = 3 * qx + rx := by omega
    have hrx : 0 ≤ rx ∧ rx < 3 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
    have hrx0 : rx = 0 := by
      have hexp : x ^ 2 + 6 * y ^ 2 = 3 * (3 * qx ^ 2 + 2 * qx * rx + 2 * y ^ 2) + rx ^ 2 := by
        rw [hx_div]; ring
      rcases (by omega : rx = 0 ∨ rx = 1 ∨ rx = 2) with h0 | h1 | h2
      · exact h0
      · rw [h1] at hexp; omega
      · rw [h2] at hexp; omega
    have hx3 : x = 3 * qx := by omega
    rw [hx3] at hxy
    exact ⟨2 * y, qx, Or.inr (by nlinarith)⟩
  · push_cast at hxy
    set qx := x / 2
    set rx := x % 2
    set qy := y / 2
    set ry := y % 2
    have hx_div : x = 2 * qx + rx := by omega
    have hy_div : y = 2 * qy + ry := by omega
    have hrx : rx = 0 ∨ rx = 1 := Int.emod_two_eq_zero_or_one x
    have hry : ry = 0 ∨ ry = 1 := Int.emod_two_eq_zero_or_one y
    have hboth0 : rx = 0 ∧ ry = 0 := by
      rcases hrx with hx0 | hx1 <;> rcases hry with hy0 | hy1
      · exact ⟨hx0, hy0⟩
      · exfalso
        have hexp : x ^ 2 + 6 * y ^ 2 = 4 * (qx ^ 2 + 6 * qy ^ 2 + 6 * qy + 1) + 2 := by
          rw [hx_div, hy_div, hx0, hy1]; ring
        omega
      · exfalso
        have hexp : x ^ 2 + 6 * y ^ 2 = 4 * (qx ^ 2 + qx + 6 * qy ^ 2) + 1 := by
          rw [hx_div, hy_div, hx1, hy0]; ring
        omega
      · exfalso
        have hexp : x ^ 2 + 6 * y ^ 2 = 4 * (qx ^ 2 + qx + 6 * qy ^ 2 + 6 * qy + 1) + 3 := by
          rw [hx_div, hy_div, hx1, hy1]; ring
        omega
    have hx2 : x = 2 * qx := by omega
    have hy2 : y = 2 * qy := by omega
    rw [hx2, hy2] at hxy
    exact ⟨qx, qy, Or.inl (by nlinarith)⟩

private lemma even_of_sq_add_six_sq_even {x y k : ℤ} (h : x ^ 2 + 6 * y ^ 2 = 2 * k) :
    (2 : ℤ) ∣ x := by
  rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
  · exact Int.dvd_of_emod_eq_zero hx0
  · exfalso
    have hx_div : x = 2 * (x / 2) + x % 2 := by omega
    rw [hx1] at hx_div
    set qx := x / 2
    have hodd : x ^ 2 + 6 * y ^ 2 = 2 * (2 * qx ^ 2 + 2 * qx + 3 * y ^ 2) + 1 := by nlinarith
    omega


open Finset

private lemma norm_mul {m n : ℕ}
    (hm : ∃ a b : ℤ, a^2+6*b^2 = (m:ℤ) ∨ a^2+6*b^2 = 2*(m:ℤ))
    (hn : ∃ a b : ℤ, a^2+6*b^2 = (n:ℤ) ∨ a^2+6*b^2 = 2*(n:ℤ)) :
    ∃ a b : ℤ, a^2+6*b^2 = ((m*n:ℕ):ℤ) ∨ a^2+6*b^2 = 2*((m*n:ℕ):ℤ) := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc⟩ := hn
  rw [Nat.cast_mul]
  have hid : (a*c-6*b*d)^2+6*(a*d+b*c)^2 =
      (a^2+6*b^2)*(c^2+6*d^2) := by ring
  rcases ha with ha|ha <;> rcases hc with hc|hc
  · exact ⟨a*c-6*b*d,a*d+b*c,Or.inl (by rw [ha,hc] at hid; exact hid)⟩
  · refine ⟨a*c-6*b*d,a*d+b*c,Or.inr ?_⟩
    rw [hid,ha,hc]; ring
  · refine ⟨a*c-6*b*d,a*d+b*c,Or.inr ?_⟩
    rw [hid,ha,hc]; ring
  · obtain ⟨s,rfl⟩ := even_of_sq_add_six_sq_even ha
    obtain ⟨t,rfl⟩ := even_of_sq_add_six_sq_even hc
    refine ⟨2*s*t-3*b*d,s*d+b*t,Or.inl ?_⟩
    rw [ha,hc] at hid
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hid

private lemma inert_pair (N : ℕ) (hN : N%24=1)
    (hc : (N.primeFactors.filter (fun p => 12 ≤ p%24 ∧ Odd (N.factorization p))).card ≤ 1) :
    ∀ p ∈ N.primeFactors, 12 ≤ p%24 → Even (N.factorization p) := by
  classical
  let c : ℕ → ℤ := fun i =>
    if i=1 ∨ i=5 ∨ i=7 ∨ i=11 then 1
    else if i=13 ∨ i=17 ∨ i=19 ∨ i=23 then -1 else 0
  let χ : ℕ → ℤ := fun n => c (n%24)
  have tab : ∀ i j : Fin 24, c ((i.val*j.val)%24) = c i.val * c j.val := by
    unfold c
    decide +kernel
  have mul (a b : ℕ) : χ (a*b) = χ a * χ b := by
    unfold χ
    rw [Nat.mul_mod]
    exact tab ⟨a%24,by omega⟩ ⟨b%24,by omega⟩
  have pow (a k : ℕ) : χ (a^k) = χ a ^ k := by
    induction k with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ k ih => rw [pow_succ,mul,ih,pow_succ]
  let S := N.primeFactors.filter (fun p => 12 ≤ p%24 ∧ Odd (N.factorization p))
  have hprod : (1:ℤ) = (-1:ℤ)^S.card := by
    have hne : N ≠ 0 := by omega
    have h1 : χ N = 1 := by unfold χ; rw [hN]; rfl
    calc
      (1:ℤ) = χ N := h1.symm
      _ = ∏ p ∈ N.primeFactors, χ (p^N.factorization p) :=
        Nat.multiplicative_factorization χ (fun a b _ => mul a b) (by rfl) hne
      _ = ∏ p ∈ N.primeFactors, if 12 ≤ p%24 ∧ Odd (N.factorization p) then (-1:ℤ) else 1 := by
        apply prod_congr rfl
        intro p hp
        obtain ⟨hpri,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
        have hp2 : p ≠ 2 := by rintro rfl; omega
        have hp3 : p ≠ 3 := by rintro rfl; omega
        have hodd : p%2 = 1 := hpri.eq_two_or_odd.resolve_left hp2
        have h3 := mod3_eq_one_or_two_of_prime hpri hp3
        rw [pow]
        by_cases h : 12 ≤ p%24
        · have e : χ p = -1 := by
            have hh : p%24=13 ∨ p%24=17 ∨ p%24=19 ∨ p%24=23 := by omega
            unfold χ
            rcases hh with hh|hh|hh|hh <;> rw [hh] <;> rfl
          rw [e]
          by_cases ho : Odd (N.factorization p)
          · rw [if_pos ⟨h,ho⟩,ho.neg_one_pow]
          · rw [if_neg (fun ha => ho ha.2),(Nat.not_odd_iff_even.mp ho).neg_one_pow]
        · have e : χ p = 1 := by
            have hh : p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11 := by omega
            unfold χ
            rcases hh with hh|hh|hh|hh <;> rw [hh] <;> rfl
          rw [e,one_pow,if_neg (fun ha => h ha.1)]
      _ = (-1:ℤ)^S.card := by rw [← prod_filter,prod_const]
  change S.card ≤ 1 at hc
  intro p hp h
  by_contra hb
  have hs : p ∈ S := mem_filter.mpr ⟨hp,h,Nat.not_even_iff_odd.mp hb⟩
  have hs' := card_pos.mpr (show S.Nonempty from ⟨p,hs⟩)
  rw [show S.card=1 by omega] at hprod
  norm_num at hprod

private lemma binary_norm (N : ℕ) (hN : N%24=1)
    (hc : (N.primeFactors.filter (fun p => 12 ≤ p%24 ∧ Odd (N.factorization p))).card ≤ 1) :
    ∃ a b : ℤ, a^2+6*b^2 = (N:ℤ) := by
  let Q : ℕ → Prop := fun m => ∃ a b : ℤ, a^2+6*b^2 = (m:ℤ) ∨ a^2+6*b^2 = 2*(m:ℤ)
  have one : Q 1 := ⟨1,0,Or.inl (by norm_num)⟩
  have powers (p : ℕ) (hp : p ∈ N.primeFactors) : Q (p^N.factorization p) := by
    obtain ⟨hpri,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hp3 : p ≠ 3 := by rintro rfl; omega
    by_cases h : 12 ≤ p%24
    · obtain ⟨k,hk⟩ := inert_pair N hN hc p hp h
      rw [hk,pow_add]
      exact ⟨(p:ℤ)^k,0,Or.inl (by push_cast; ring)⟩
    have he := exists_sq_add_six_dvd_of_chi_eq_one hpri hp2 hp3 (if_pos (by omega))
    obtain ⟨r,hr⟩ := he
    obtain ⟨x,y,k,hk,hk',hxy⟩ := thue_step hpri hp2 hr
    have hQ : Q p := reduce_k_le_four hk hk' hxy
    suffices ∀ i : ℕ, Q (p^i) from this _
    intro i
    induction i with
    | zero => rwa [pow_zero]
    | succ i ih => rw [pow_succ]; exact norm_mul ih hQ
  have aux (S : Finset ℕ) (hs : S ⊆ N.primeFactors) :
      Q (∏ p ∈ S, p^N.factorization p) := by
    induction S using Finset.induction_on with
    | empty => rw [prod_empty]; exact one
    | @insert p S hp ih =>
      rw [prod_insert hp]
      exact norm_mul (powers p (hs (mem_insert_self _ _)))
        (ih (fun _ hx => hs (mem_insert_of_mem hx)))
  have final := aux _ (Subset.refl N.primeFactors)
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : N ≠ 0)] at final
  obtain ⟨a,b,ha|ha⟩ := final
  · exact ⟨a,b,ha⟩
  · have e : (a^2+6*b^2)%3 ≠ 2 := by
      rw [Int.add_emod,sq,Int.mul_emod a,Int.mul_emod 6]
      have h : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
      rcases h with h|h|h <;> rw [h] <;> norm_num
    omega

private lemma uncomplete (r : ℕ)
    (hbad : r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3)
    (h : ∃ a b : ℤ, a^2+6*b^2 = ((24*r+1:ℕ):ℤ)) :
    ∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (y:ℤ)^2 + z*(3*z-1)/2 = (r:ℤ) := by
  obtain ⟨a,b,ha⟩ := h
  push_cast at ha
  have ht : ∀ i j : Fin 24,
      ((i.val:ℤ)^2+6*(j.val:ℤ)^2)%24=1 →
        ((i.val:ℤ)%6=1 ∨ (i.val:ℤ)%6=5) ∧ (j.val:ℤ)%2=0 := by decide +kernel
  have e : ((a%24)^2+6*(b%24)^2)%24=1 := by
    have e' : (a^2+6*b^2)%24=1 := by omega
    rw [sq,sq,Int.add_emod,Int.mul_emod a,Int.mul_emod 6,Int.mul_emod b] at e'
    rw [sq,sq,Int.add_emod,Int.mul_emod 6]
    exact e'
  have tab := ht ⟨(a%24).toNat,by omega⟩ ⟨(b%24).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ a%24 by omega),
    Int.toNat_of_nonneg (show 0 ≤ b%24 by omega)] at tab
  specialize tab e
  have hz : ∃ z : ℤ, a = 6*z-1 ∨ a = -(6*z-1) := by
    rcases tab.1 with h|h
    · exact ⟨-(a/6),Or.inr (by omega)⟩
    · exact ⟨a/6+1,Or.inl (by omega)⟩
  obtain ⟨z,hz⟩ := hz
  have hb : b = 2*(b/2) := by omega
  let y := (b/2).natAbs
  have bysq : b^2 = 4*(y:ℤ)^2 := by
    unfold y
    rw [Int.natCast_natAbs,sq_abs]
    exact (congrArg (fun x : ℤ => x^2) hb).trans (by ring)
  have eq : 2*(y:ℤ)^2 + z*(3*z-1) = 2*(r:ℤ) := by
    apply mul_left_cancel₀ (by decide : (12:ℤ) ≠ 0)
    rw [bysq] at ha
    rcases hz with hz|hz <;> rw [hz] at ha <;> linear_combination ha
  refine ⟨y,z,?_,by omega⟩
  rintro rfl
  have hsq : y*y=r := by
    have e' : (y:ℤ)^2 = (r:ℤ) := by nlinarith
    rw [sq] at e'
    exact_mod_cast e'
  have sqmod : ∀ i : Fin 120, i.val*i.val%3≠2 ∧
      (i.val*i.val%8=0 ∨ i.val*i.val%8=1 ∨ i.val*i.val%8=4) ∧
      i.val*i.val%5≠2 ∧ i.val*i.val%5≠3 := by decide +kernel
  have hm (d : ℕ) (hd : d ∣ 120) : y*y%d = (y%120)*(y%120)%d := by
    rw [Nat.mul_mod y y,Nat.mul_mod (y%120),Nat.mod_mod_of_dvd y hd]
  specialize sqmod ⟨y%120,by omega⟩
  rw [← hsq,hm 3 (by decide),hm 8 (by decide),hm 5 (by decide)] at hbad
  dsimp only at sqmod
  omega


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma many (n : ℕ) (hn : 60^3 ≤ n) (X : Finset ℕ)
    (hx : ∀ x, x ∈ X ↔ x^3 ≤ n ∧
    (let r := ((n%120)+120-(x^3)%120)%120
     r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3) ∧
    24*x^3%13 ≠ (24*(n%13)+1)%13 ∧ 24*x^3%17 ≠ (24*(n%17)+1)%17 ∧
    24*x^3%19 ≠ (24*(n%19)+1)%19) : 13 ≤ X.card := by
  let A (i : ℕ) := (range 60).filter fun x =>
    let r := (i+120-(x^3)%120)%120
    r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3
  let B (p i : ℕ) := (range 60).filter fun x => 24*x^3%p = (24*i+1)%p
  have t : ∀ i : Fin 120, 42 ≤ (A i.val).card := by unfold A; decide +kernel
  have t13 : ∀ i : Fin 13, (B 13 i.val).card ≤ 15 := by unfold B; decide +kernel
  have t17 : ∀ i : Fin 17, (B 17 i.val).card ≤ 4 := by unfold B; decide +kernel
  have t19 : ∀ i : Fin 19, (B 19 i.val).card ≤ 10 := by unfold B; decide +kernel
  have sub : A (n%120) ⊆ X ∪ (B 13 (n%13) ∪ (B 17 (n%17) ∪ B 19 (n%19))) := by
    intro x h
    obtain ⟨hl,hr⟩ := mem_filter.mp h
    have hc : x^3 ≤ n := (Nat.pow_le_pow_left (mem_range.mp hl).le 3).trans hn
    simp only [mem_union,B,mem_filter,hl,true_and,hx,hc]
    by_cases h1 : 24*x^3%13 = (24*(n%13)+1)%13
    · exact Or.inr (Or.inl h1)
    by_cases h2 : 24*x^3%17 = (24*(n%17)+1)%17
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : 24*x^3%19 = (24*(n%19)+1)%19
    · exact Or.inr (Or.inr (Or.inr h3))
    exact Or.inl ⟨hr,h1,h2,h3⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := card_union_le (B 13 (n%13)) (B 17 (n%17) ∪ B 19 (n%19))
  have h'' := card_union_le (B 17 (n%17)) (B 19 (n%19))
  specialize t ⟨n%120,by omega⟩
  specialize t13 ⟨n%13,by omega⟩
  specialize t17 ⟨n%17,by omega⟩
  specialize t19 ⟨n%19,by omega⟩
  dsimp only at t t13 t17 t19
  omega


private lemma two_good (S : Finset ℕ) (w : ℕ → ℕ)
    (h : 2*(S.card:ℚ) > (∑ x ∈ S, (w x:ℚ)) + 2) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ w x ≤ 1 ∧ w y ≤ 1 := by
  let G := S.filter fun x => w x ≤ 1
  have two : 1 < G.card := by
    have inS : G ⊆ S := filter_subset _ _
    have est : (∑ x ∈ S, (2:ℚ)) ≤
        (∑ x ∈ S, ((w x:ℚ) + if w x ≤ 1 then 2 else 0)) := by
      apply sum_le_sum
      intro x _
      split
      · linarith [(show 0 ≤ (w x:ℚ) from Nat.cast_nonneg _)]
      · have lb : 2 ≤ w x := by omega
        have lbr : (2:ℚ) ≤ w x := by exact_mod_cast lb
        linarith
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const] at est
    change S.card • (2:ℚ) ≤ _ + G.card • (2:ℚ) at est
    simp only [nsmul_eq_mul] at est
    by_contra! hsmall
    have h' : (G.card:ℚ) ≤ 1 := by exact_mod_cast hsmall
    linarith
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨xs,xw⟩ := mem_filter.mp hx
  obtain ⟨ys,yw⟩ := mem_filter.mp hy
  exact ⟨x,xs,y,ys,ne,xw,yw⟩

set_option maxHeartbeats 1400000 in
private lemma large (h1 : H1) (h2 : H2) (n : ℕ) (hn : 60^3 ≤ n) :
    ∃ x x' : ℕ, x ≠ x' ∧
      (∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ)) ∧
      (∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (x':ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ)) := by
  let Q : ℕ → Prop := fun x => x^3 ≤ n ∧
    (let r := ((n%120)+120-(x^3)%120)%120
     r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3) ∧
    24*x^3%13 ≠ (24*(n%13)+1)%13 ∧ 24*x^3%17 ≠ (24*(n%17)+1)%17 ∧
    24*x^3%19 ≠ (24*(n%19)+1)%19
  let X := (range (n+1)).filter (fun x => x^3 ≤ n ∧
    (let r := ((n%120)+120-(x^3)%120)%120
     r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3) ∧
    24*x^3%13 ≠ (24*(n%13)+1)%13 ∧ 24*x^3%17 ≠ (24*(n%17)+1)%17 ∧
    24*x^3%19 ≠ (24*(n%19)+1)%19)
  have hx : ∀ x, x ∈ X ↔ Q x := by
    intro x
    unfold X
    rw [mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    apply mem_range.mpr
    have hle : x ≤ x^3 := by
      cases x with
      | zero => simp
      | succ x => exact le_self_pow₀ (by omega) (by decide)
    exact Nat.lt_succ_of_le (hle.trans h.1)
  let P := (range (n+1)).filter (fun p => p.Prime ∧ 23 ≤ p ∧ 12 ≤ p%24 ∧ p^12 ≤ n)
  let S := X.filter (fun x => ∀ p ∈ P, 24*x^3%p ≠ (24*n+1)%p)
  let V : ℚ := ∏ p ∈ P, (1 - (((range p).filter (fun x => 24*x^3%p = (24*n+1)%p)).card : ℚ)/p)
  let w := fun x : ℕ => let N := 24*(n-x^3)+1
                        (N.primeFactors.filter (fun p => 12 ≤ p%24 ∧ Odd (N.factorization p))).card
  have upper : 5 * (∑ x ∈ S, (w x:ℚ)) ≤ 9*(X.card:ℚ)*V := h2 n hn X hx
  have lower : 9*(X.card:ℚ)*V + 10 < 10*(S.card:ℚ) := by
    by_cases h : 23^12 ≤ n
    · have h' : 9*(X.card:ℚ)*V + 20 ≤ 10*(S.card:ℚ) := h1 n h X hx
      linarith only [h']
    · have he : P = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨_,_,hl,_,hu⟩ := mem_filter.mp hp
        exact h ((Nat.pow_le_pow_left hl 12).trans hu)
      have hs : S = X := by simp [S,he]
      have hv : V = 1 := by simp [V,he]
      have hm : (13:ℚ) ≤ X.card := by exact_mod_cast many n hn X hx
      rw [hs,hv]
      linarith only [hm]
  obtain ⟨x,xs,y,ys,hne,xw,yw⟩ := two_good S w (by linarith only [upper,lower])
  have conv (i : ℕ) (hi : i ∈ S) (hw : w i ≤ 1) :
      ∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (i:ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ) := by
    have hi' : Q i := (hx i).mp (mem_filter.mp hi).1
    have hle := hi'.1
    have hr := hi'.2.1
    let r := n-i^3
    have hc : r%3=2 ∨ (r%8≠0 ∧ r%8≠1 ∧ r%8≠4) ∨ r%5=2 ∨ r%5=3 := by
      have e : (n%120+120-i^3%120)%120=r%120 := by unfold r; omega
      dsimp only at hr
      rw [e,Nat.mod_mod_of_dvd r (by decide : 3 ∣ 120),
        Nat.mod_mod_of_dvd r (by decide : 8 ∣ 120),
        Nat.mod_mod_of_dvd r (by decide : 5 ∣ 120)] at hr
      exact hr
    obtain ⟨y,z,hz,he⟩ := uncomplete r hc (binary_norm (24*r+1) (by omega) hw)
    unfold r at he
    rw [Nat.cast_sub hle,Nat.cast_pow] at he
    exact ⟨y,z,hz,by omega⟩
  exact ⟨x,y,hne,conv x xs xw,conv y ys yw⟩


open Finset

-- The shift-and-decode strategy is also used in the supporting work on
-- constrained square sums. The second mask retains distinct cube indices.
private lemma readMask (n : ℕ) (l : List ℕ) (f : ℕ → ℕ)
    (h : (l.foldr (fun i r => r ||| f i) 0).testBit n = true) :
    ∃ i ∈ l, (f i).testBit n = true := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,hj,b⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,b⟩
    · exact ⟨i,List.mem_cons_self,h⟩

private lemma readTwice (n : ℕ) (l : List ℕ) (f : ℕ → ℕ) (hl : l.Nodup) :
    let b := l.foldr (fun i (r : ℕ × ℕ) => (r.1 ||| f i, r.2 ||| (r.1 &&& f i))) (0,0)
    (b.1.testBit n = true → ∃ j ∈ l, (f j).testBit n = true) ∧
    (b.2.testBit n = true → ∃ j ∈ l, ∃ k ∈ l, j ≠ k ∧
      (f j).testBit n = true ∧ (f k).testBit n = true) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨h1,h2⟩ := ih (List.nodup_cons.mp hl).2
    dsimp only [List.foldr_cons]
    rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · obtain ⟨j,hj,b⟩ := h1 h
        exact ⟨j,List.mem_cons_of_mem _ hj,b⟩
      · exact ⟨i,List.mem_cons_self,h⟩
    · rintro (h|⟨h,g⟩)
      · obtain ⟨j,hj,k,hk,b⟩ := h2 h
        exact ⟨j,List.mem_cons_of_mem _ hj,k,List.mem_cons_of_mem _ hk,b⟩
      · obtain ⟨j,hj,b⟩ := h1 h
        exact ⟨i,List.mem_cons_self,j,List.mem_cons_of_mem _ hj,
          fun e => (List.nodup_cons.mp hl).1 (e.symm ▸ hj),g,b⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma initial_cases (n : ℕ) (hn : 0 < n) (hu : n < 60^3)
    (hp : n ≠ 1) (hq : n ≠ 4) (hr : n ≠ 5) (hs : n ≠ 216) :
    ∃ x x' : ℕ, x ≠ x' ∧
      (∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ)) ∧
      (∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (x':ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ)) := by
  let Z := fun i : ℕ => if i%2=0 then (i:ℤ)/2+1 else -((i:ℤ)/2+1)
  let T := fun i : ℕ => (Z i * (3*Z i-1) / 2).toNat
  let P := (List.range 760).foldr (fun i a => a ||| ((1:ℕ) <<< T i)) 0
  let Y := (List.range 465).foldr (fun (i a : ℕ) => a ||| (P <<< (i*i))) 0
  let F := fun x : ℕ => Y <<< (x*x*x)
  let B := (List.range 60).foldr (fun i (r : ℕ × ℕ) =>
    (r.1 ||| F i, r.2 ||| (r.1 &&& F i))) (0,0)
  let E : ℕ := 2^0 ||| 2^1 ||| 2^4 ||| 2^5 ||| 2^216
  let L : ℕ := (1 <<< (60^3))-1
  have full : (B.2 ||| E) &&& L = L := by
    unfold B F Y P T Z E L
    decide +kernel
  have bit := congrArg (fun m : ℕ => m.testBit n) full
  have hL : L.testBit n = true := by
    unfold L
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hu
  have hE : E.testBit n = false := by
    simp only [E,Nat.testBit_or,Nat.testBit_two_pow]
    simp [hn.ne',hp,hq,hr,hs,Ne.symm hp,Ne.symm hq,Ne.symm hr,Ne.symm hs,hn.ne]
  have hB : B.2.testBit n = true := by
    simpa [Nat.testBit_or,Nat.testBit_and,hL,hE] using bit
  obtain ⟨x,_,u,_,hne,hx,hu'⟩ :=
    (readTwice n _ F (List.nodup_range (n:=60))).2 hB
  have decode (a : ℕ) (h : (F a).testBit n = true) :
      ∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (a:ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ) := by
    unfold F Y P at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨y,_,hy⟩ := readMask _ _ _ h.2
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hy
    obtain ⟨i,_,hi⟩ := readMask _ _ _ hy.2
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hi
    have hz : Z i ≠ 0 := by unfold Z; split <;> omega
    have hg : 0 ≤ Z i * (3*Z i - 1) := by
      rcases lt_or_gt_of_ne hz with hneg|hpos
      · exact mul_nonneg_of_nonpos_of_nonpos hneg.le (by omega)
      · exact mul_nonneg hpos.le (by omega)
    have hc : (T i : ℤ) = Z i * (3*Z i-1)/2 := Int.toNat_of_nonneg (by omega)
    refine ⟨y,Z i,hz,?_⟩
    rw [← hc,show (a:ℤ)^3 = ((a*a*a:ℕ):ℤ) by push_cast; ring,
      show (y:ℤ)^2 = ((y*y:ℕ):ℤ) by push_cast; ring]
    omega
  exact ⟨x,u,hne,decode _ hx,decode _ hu'⟩


-- Finiteness from @perturbedmuffin, R1 linked above.
/-- Bound the three coordinates to make the representation set finite. -/
lemma representations_finite (n : ℕ) :
    Set.Finite {v : ℕ × ℕ × ℤ | v.2.2 ≠ 0 ∧
      (v.1 : ℤ)^3 + (v.2.1 : ℤ)^2 + v.2.2 * (3 * v.2.2 - 1) / 2 = (n : ℤ)} := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hz, he⟩
  change z ≠ 0 at hz
  change (x : ℤ)^3 + (y : ℤ)^2 + z * (3 * z - 1) / 2 = (n : ℤ) at he
  change x ≤ n ∧ y ≤ n ∧ -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)
  have hx : (x : ℤ) ≤ (x : ℤ)^3 := by
    rcases x with _ | x
    · norm_num
    · exact le_self_pow₀ (by omega) (by decide)
  have hy : (y : ℤ) ≤ (y : ℤ)^2 := by
    rcases y with _ | y
    · norm_num
    · exact le_self_pow₀ (by omega) (by decide)
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have h := mul_nonneg_of_nonpos_of_nonpos hneg.le (show 3*z+1 ≤ 0 by omega)
    have hnum : -2*z ≤ z*(3*z-1) := by nlinarith only [h]
    omega
  · have h := mul_nonneg hpos.le (show 0 ≤ z-1 by omega)
    have hnum : 2*z ≤ z*(3*z-1) := by nlinarith only [h]
    omega


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262816.main := by
  intro h1 h2 n hn
  classical
  let T := {v : ℕ × ℕ × ℤ | v.2.2 ≠ 0 ∧
      (v.1 : ℤ)^3 + (v.2.1 : ℤ)^2 + v.2.2 * (3 * v.2.2 - 1) / 2 = (n : ℤ)}
  have ht : T.Finite := representations_finite n
  let S := ht.toFinset
  have ha : OMA.S_oeis_a262816.a n = S.card := Set.ncard_eq_toFinset_card T ht
  rw [ha]
  by_cases ex : n ∈ ({1,4,216} : Finset ℕ)
  · refine ⟨card_pos.mpr ?_,fun _ => ex⟩
    simp only [mem_insert,mem_singleton] at ex
    rcases ex with h|h|h
    · exact ⟨(0,0,1), ht.mem_toFinset.mpr (by norm_num [T,h])⟩
    · exact ⟨(1,1,-1), ht.mem_toFinset.mpr (by norm_num [T,h])⟩
    · exact ⟨(2,14,3), ht.mem_toFinset.mpr (by norm_num [T,h])⟩
  suffices 1 < S.card by omega
  by_cases hf : n=5
  · exact one_lt_card.mpr ⟨(0,2,1), ht.mem_toFinset.mpr (by norm_num [T,hf]),
      (0,0,2), ht.mem_toFinset.mpr (by norm_num [T,hf]),by decide⟩
  have pair : ∃ x x' : ℕ, x ≠ x' ∧
      (∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ)) ∧
      (∃ (y : ℕ) (z : ℤ), z ≠ 0 ∧ (x':ℤ)^3 + (y:ℤ)^2 + z*(3*z-1)/2 = (n:ℤ)) := by
    rcases lt_or_ge n (60^3) with h|h
    · simp only [mem_insert,mem_singleton] at ex
      exact initial_cases _ hn h (by omega) (by omega) hf (by omega)
    exact large h1 h2 n h
  obtain ⟨x,u,ne,⟨y,z,hz,h⟩,⟨v,w,hw,e⟩⟩ := pair
  exact one_lt_card.mpr ⟨(x,y,z),ht.mem_toFinset.mpr ⟨hz,h⟩,
    (u,v,w),ht.mem_toFinset.mpr ⟨hw,e⟩,fun hh => ne (congrArg Prod.fst hh)⟩

end OMA.R_oeis_a262816_R2

