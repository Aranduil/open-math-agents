import OMAReductions.R_oeis_a350755_R1_H2_R1

-- Reduction oeis-a350755.R1.H2.R1.H2.R2
-- Credit: @kumagi

namespace OMA.R_oeis_a350755_R1_H2_R1_H2_R2

open Polynomial

/-- The cyclotomic complement fixes one residue class for s.
The strict totient bound leaves only its least representative. -/
def H1 : Prop :=
  ∀ m p s k : ℕ, 1 < m → p.Prime → 9 < s → 0 < k →
    10^m = 1 + p*s → p = 1 + s*k →
    let D := 10^m - 1
    let C := Nat.gcd D ((cyclotomic m ℤ).eval 10).natAbs
    let F := D / C
    let B := F * Nat.lcm m F
    0 < B ∧ s % B = D % B ∧ (4*m.totient < 3*m → s < B)

/-- Test the single least representative, including all widths of low totient. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → ¬m.Prime → ¬IsPrimePow m → ¬2 ∣ m → ¬3 ∣ m →
    let D := 10^m - 1
    let C := Nat.gcd D ((cyclotomic m ℤ).eval 10).natAbs
    let F := D / C
    let B := F * Nat.lcm m F
    let s := D % B
    9 < s → 9 ∣ s → s^2 < D → s^2 ∣ D-s → ¬ (D/s).Prime

/-- Remaining positive indices in the progression, restricted to high totients. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → ¬m.Prime → ¬IsPrimePow m → ¬2 ∣ m → ¬3 ∣ m →
    3*m ≤ 4*m.totient →
    let D := 10^m - 1
    let C := Nat.gcd D ((cyclotomic m ℤ).eval 10).natAbs
    let F := D / C
    let B := F * Nat.lcm m F
    ∀ j : ℕ, 0 < j → (B*j)^2 < D →
    let s := D % B + B*j
    9 < s → 9 ∣ s → s^2 < D → s^2 ∣ D-s → ¬ (D/s).Prime

/-- The cyclotomic estimate from the parent gives a fourth-power cutoff. -/
theorem cutoff {m C F : ℕ} (hm : 1 < m) (hc : 8*C ≤ 9*10^m.totient)
    (eq : F*C = 10^m-1) (low : 4*m.totient < 3*m) : 10^m-1 ≤ (F^2)^2 := by
  let D := 10^m-1
  have ten : 10 ≤ (10:ℕ)^m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ m by omega)
  have h1 := Nat.pow_le_pow_left hc 4
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm m.totient] at h1
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 10) low
  rw [pow_succ] at h2
  have h3 := Nat.pow_le_pow_left (show 9*10^m ≤ 10*D by unfold D; omega) 3
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 3] at h3
  have h4 : C^4 ≤ D^3 := by omega
  have pos : 0 < D := by unfold D; omega
  apply le_of_mul_le_mul_right _ (show 0 < D^3 by positivity)
  change D * D^3 ≤ (F^2)^2 * D^3
  calc
    _ = D^4 := by ring
    _ = F^4 * C^4 := by rw [← mul_pow, eq]
    _ ≤ _ := by rw [show (F^2)^2 = F^4 by ring]; exact Nat.mul_le_mul_left _ h4

-- The comparison with Φ_m uses the same cast argument as KaprekarTotient.parameter_bounds.
-- Credit: @AlexxRussell
theorem cyclo {m p s k : ℕ} (hm : 1 < m) (hp : p.Prime) (hk : 0 < k)
    (e : 10^m = 1+p*s) (g : p = 1+s*k) :
    p ∣ ((cyclotomic m ℤ).eval 10).natAbs ∧
    0 < ((cyclotomic m ℤ).eval 10).natAbs ∧
    8*((cyclotomic m ℤ).eval 10).natAbs ≤ 9*10^m.totient := by
  let : Fact p.Prime := ⟨hp⟩
  have h : 0 < m := by omega
  have cast (R : Type) [CommRing R] :
      (((cyclotomic m ℤ).eval 10 : ℤ) : R) = (cyclotomic m R).eval 10 := by
    simpa using (eval_map_apply (p := cyclotomic m ℤ) (Int.castRingHom R) (10 : ℤ)).symm
  have ord := KaprekarScout.orderOf_ten_eq_of_parameters hp h hk e g
  have root := IsPrimitiveRoot.isRoot_cyclotomic h (IsPrimitiveRoot.iff_orderOf.mpr ord)
  change (cyclotomic m (ZMod p)).eval 10 = 0 at root
  have div : (p : ℤ) ∣ (cyclotomic m ℤ).eval 10 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((cast (ZMod p)).trans root)
  have pos : 0 < (cyclotomic m ℝ).eval 10 := lt_of_lt_of_le (by positivity)
    (sub_one_pow_totient_le_cyclotomic_eval (q := (10 : ℝ)) (by norm_num) m)
  have bound : 8*(cyclotomic m ℝ).eval 10 ≤ 9*10^m.totient := by
    linarith [KaprekarTotient.cyclotomic_decimal_bound h]
  rw [← cast ℝ] at pos bound
  have ip : 0 < (cyclotomic m ℤ).eval 10 := by exact_mod_cast pos
  constructor
  · simpa using Int.natAbs_dvd_natAbs.mpr div
  · refine ⟨Int.natAbs_pos.mpr ip.ne', ?_⟩
    have b : (8:ℤ)*(cyclotomic m ℤ).eval 10 ≤ 9*10^m.totient := by exact_mod_cast bound
    rw [← Int.natAbs_of_nonneg ip.le] at b
    exact_mod_cast b

theorem progression : H1 := by
  intro m p s k hm hp hs hk e g
  let D := 10^m-1
  let X := ((cyclotomic m ℤ).eval 10).natAbs
  let C := Nat.gcd D X
  let F := D / C
  let B := F * Nat.lcm m F
  change 0 < B ∧ s % B = D % B ∧ (4*m.totient < 3*m → s < B)
  have eq : D = p*s := by unfold D; omega
  have dp : 0 < D := by rw [eq]; have := hp.pos; positivity
  obtain ⟨div, xp, bound⟩ := cyclo hm hp hk e g
  have pc : p ∣ C := Nat.dvd_gcd (by rw [eq]; exact dvd_mul_right p _) div
  have cp : 0 < C := lt_of_lt_of_le hp.pos (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left X dp) pc)
  have fc : F*C = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D X)
  have fp : 0 < F := Nat.pos_of_mul_pos_right (fc.symm ▸ dp)
  have fs : F ∣ s := by
    obtain ⟨u, hu⟩ := pc
    refine ⟨u, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    rw [← eq, ← fc, hu]
    ring
  have pm : m ∣ p-1 := by
    let : Fact p.Prime := ⟨hp⟩
    have hm0 : 0 < m := by omega
    have ord := KaprekarScout.orderOf_ten_eq_of_parameters hp hm0 hk e g
    have nz : (10 : ZMod p) ≠ 0 := by
      intro he
      rw [he, orderOf_zero] at ord
      omega
    exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have lp : Nat.lcm m F ∣ p-1 := Nat.lcm_dvd pm (fs.trans ⟨k, by omega⟩)
  have bp : 0 < B := Nat.mul_pos fp (Nat.lcm_pos (by omega) fp)
  refine ⟨bp, (Nat.modEq_iff_dvd' (show s ≤ D by rw [eq, g]; nlinarith)).mpr ?_, ?_⟩
  · have iden : D - s = s*(p-1) := by rw [eq, mul_comm p, Nat.mul_sub, mul_one]
    rw [iden]
    exact Nat.mul_dvd_mul fs lp
  · intro low
    have bd : 8*C ≤ 9*10^m.totient := (Nat.mul_le_mul_left _
      (Nat.le_of_dvd xp (Nat.gcd_dvd_right D X))).trans bound
    have small : D ≤ (F^2)^2 := cutoff hm bd fc low
    have le : F^2 ≤ B := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.lcm_pos (by omega : 0 < m) fp)
        (Nat.dvd_lcm_right _ _))
    have lt : s^2 < D := by rw [eq]; nlinarith [Nat.le_mul_of_pos_right s hk]
    exact lt_of_not_ge fun h => (not_lt_of_ge
      (small.trans (Nat.pow_le_pow_left (le.trans h) 2))) lt

/-- Every proper decimal block divides s. For mixed widths the full
width is the period on both sides of the factorization. -/
theorem cofactor_period {m p s k : ℕ} (hm : 1 < m) (mixed : ¬ IsPrimePow m)
    (hp : p.Prime) (hk : 0 < k) (e : 10^m = 1+p*s) (g : p = 1+s*k)
    (t : ℕ) : s ∣ 10^t-1 ↔ m ∣ t := by
  have ord := KaprekarScout.orderOf_ten_eq_of_parameters hp (by omega : 0 < m) hk e g
  have hsm : s ∣ 10^m-1 := ⟨p, by rw [mul_comm]; omega⟩
  refine ⟨?_, fun ht => hsm.trans (Nat.pow_sub_one_dvd_pow_sub_one 10 ht)⟩
  intro ht
  have block (d : ℕ) (hd : d ∣ m) (lt : d < m) : d ∣ t := by
    have dp := Nat.pos_of_dvd_of_pos hd (by omega : 0 < m)
    have nd : ¬p ∣ 10^d-1 := by
      intro div
      have zero := (ZMod.natCast_eq_zero_iff _ _).mpr div
      rw [Nat.cast_sub (by exact Nat.one_le_pow d 10 (by decide)), Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at zero
      have h := orderOf_dvd_of_pow_eq_one zero
      rw [ord] at h
      exact (not_le_of_gt lt) (Nat.le_of_dvd dp h)
    have D : 10^d-1 ∣ p*s := by
      rw [show p*s = 10^m-1 by omega]
      exact Nat.pow_sub_one_dvd_pow_sub_one 10 hd
    have div := ((hp.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left D).trans ht
    rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one] at div
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra ne
    have := one_lt_pow₀ (by decide : 1 < (10 : ℕ)) ne
    omega
  have aux (q) (hq : q ∈ m.primeFactors) : m ∣ q*t := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have h := block (m/q) (Nat.div_dvd_of_dvd dv) (Nat.div_lt_self (by omega) pr.one_lt)
    simpa only [Nat.mul_div_cancel' dv] using Nat.mul_dvd_mul_left q h
  obtain ⟨q,hq,r,hr,ne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hm).mp mixed
  have h := Nat.dvd_gcd (aux q hq) (aux r hr)
  have cop := (Nat.coprime_primes (Nat.mem_primeFactors.mp hq).1
    (Nat.mem_primeFactors.mp hr).1).mpr ne
  rwa [Nat.gcd_mul_right, cop.gcd_eq_one, one_mul] at h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a350755_R1_H2_R1.H2 := by
  intro prog first tail m p s k hm hc mix h2 h3 hp h9 hs hk e g _ _ _
  let D := 10^m - 1
  let C := Nat.gcd D ((cyclotomic m ℤ).eval 10).natAbs
  let F := D/C
  let B := F * Nat.lcm m F
  obtain ⟨bp, mod, low⟩ := prog m p s k hm hp hs hk e g
  change s % B = D % B at mod
  have prod : D = p*s := by unfold D; omega
  have small : s^2 < D := by rw [prod]; nlinarith [Nat.le_mul_of_pos_right s hk]
  have div : s^2 ∣ D-s := by
    refine ⟨k, ?_⟩
    rw [prod, g, add_mul, one_mul, Nat.add_sub_cancel_left]
    ring
  have prime : (D/s).Prime := by rwa [prod, Nat.mul_div_cancel _ (by omega : 0 < s)]
  by_cases h : s < B
  · have eq : D % B = s := mod.symm.trans (Nat.mod_eq_of_lt h)
    have test := first m hm hc mix h2 h3
    change 9 < D%B → 9 ∣ D%B → (D%B)^2 < D → (D%B)^2 ∣ D-D%B → ¬(D/(D%B)).Prime at test
    rw [eq] at test
    exact test hs h9 small div prime
  · have large : 3*m ≤ 4*m.totient := le_of_not_gt (fun w => h (low w))
    have pos : 0 < s/B := Nat.div_pos (by omega) bp
    have bound := (Nat.pow_le_pow_left (Nat.mul_div_le s B) 2).trans_lt small
    have test := tail m hm hc mix h2 h3 large (s/B) pos bound
    have eq : D%B+B*(s/B) = s := by rw [← mod, Nat.mod_add_div]
    let y := D%B+B*(s/B)
    change 9 < y → 9 ∣ y → y^2 < D → y^2 ∣ D-y → ¬(D/y).Prime at test
    unfold y at test
    rw [eq] at test
    exact test hs h9 small div prime

/-- The period grows by the entire factor s on passing to s². -/
theorem square_period {m p s k : ℕ} (hm : 1 < m) (mixed : ¬ IsPrimePow m)
    (hp : p.Prime) (hs : 9 < s) (hk : 0 < k) (e : 10^m = 1+p*s) (g : p = 1+s*k)
    (t : ℕ) : s^2 ∣ 10^t-1 ↔ m*s ∣ t := by
  have step : 10^m ≡ 1+s [MOD s^2] := by
    symm
    apply (Nat.modEq_iff_dvd' (show 1+s ≤ 10^m by rw [e]; nlinarith [hp.pos])).mpr
    refine ⟨k, ?_⟩
    rw [Nat.sub_eq_iff_eq_add (by rw [e]; nlinarith [hp.pos]), e, g]
    ring
  have lift (i : ℕ) : 10^(m*i) ≡ 1+s*i [MOD s^2] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Nat.mul_succ, pow_add]
      refine (ih.mul step).trans ?_
      rw [show (1+s*i)*(1+s) = s^2*i+(1+s*(i+1)) by ring]
      exact Nat.ModEq.modulus_mul_add
  have aux (i : ℕ) : s^2 ∣ 10^(m*i)-1 ↔ s ∣ i := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow (m*i) 10 (by decide))]
    have iff : 1 ≡ 10^(m*i) [MOD s^2] ↔ 1 ≡ 1+s*i [MOD s^2] :=
      ⟨fun h => h.trans (lift i), fun h => h.trans (lift i).symm⟩
    rw [iff, Nat.modEq_iff_dvd' (Nat.le_add_right 1 _), Nat.add_sub_cancel_left,
      sq, Nat.mul_dvd_mul_iff_left (by omega : 0 < s)]
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := (cofactor_period hm mixed hp hk e g t).mp
      ((dvd_pow_self s (by decide : 2 ≠ 0)).trans h)
    exact Nat.mul_dvd_mul_left m ((aux i).mp h)
  · rintro ⟨i,rfl⟩
    rw [mul_assoc]
    exact (aux _).mpr (dvd_mul_right _ _)

/-- A positive representative passing the three elementary tests really
does reconstruct all the parameters and the inherited bounds. -/
theorem reject (h : OMA.R_oeis_a350755_R1_H2_R1.H2)
    (m : ℕ) (hm : 1 < m) (hc : ¬m.Prime) (mix : ¬IsPrimePow m)
    (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m) (s : ℕ)
    (hs : 9 < s) (h9 : 9 ∣ s) (small : s^2 < 10^m-1)
    (div : s^2 ∣ 10^m-1-s) : ¬ ((10^m-1)/s).Prime := by
  intro prime
  obtain ⟨k, hk⟩ := div
  have lt : s < 10^m-1 := by nlinarith
  have kp : 0 < k := by
    by_contra! bad
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  have prod : 10^m-1 = (1+s*k)*s := by
    rw [Nat.sub_eq_iff_eq_add lt.le] at hk
    rw [hk]
    ring
  have g : (10^m-1)/s = 1+s*k := by rw [prod, Nat.mul_div_cancel _ (by omega : 0 < s)]
  have e : 10^m = 1+((10^m-1)/s)*s := by rw [g]; omega
  have pos : 0 < m := by omega
  obtain ⟨b1,b2⟩ := KaprekarTotient.parameter_bounds prime pos kp e g
  exact h m _ s k hm hc mix h2 h3 prime h9 hs kp e g b1 b2
    (fun dv => (not_lt_of_ge b2) (KaprekarWidths.excluded_multiples pos dv))

theorem exact_iff : OMA.R_oeis_a350755_R1_H2_R1.H2 ↔ H2 ∧ H3 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => main progression h.1 h.2⟩
  · intro m hm hc mix h2 h3
    exact reject h m hm hc mix h2 h3 _
  · intro m hm hc mix h2 h3 _
    dsimp only
    intro j _ _
    exact reject h m hm hc mix h2 h3 _

end OMA.R_oeis_a350755_R1_H2_R1_H2_R2
