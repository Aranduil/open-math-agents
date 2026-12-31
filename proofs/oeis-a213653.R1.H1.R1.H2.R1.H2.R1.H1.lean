import OMAReductions.R_oeis_a213653_R1_H1_R1_H2_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A213653
-- This proves the one-position statement for 601 through 1200.
-- Credit: @ddanila for the prior one-position verification for 29 through 300.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d6752ea3ac72181520c7ead8ea740da9872563af/proofs/oeis-a213653.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418997 (our decimal lift)
-- The prime and composite certificate checker is adapted from @charlesbreeze.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d6752ea3ac72181520c7ead8ea740da9872563af/proofs/oeis-a213653.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @JeremyDevs for the statement, Robert G. Wilson v and M. F. Hasler.
-- Source: https://oeis.org/A213653
-- Credit: @intellicoins1 for the decimal frontier, drawing on the observations
-- of @DomTheDeveloper (desk note 558777) and @bepolabs (desk note 459121).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/141069
-- Credit: @walterreade for the two interval splits.
-- Source: https://lefttosolve.com/r/142980
-- Source: https://lefttosolve.com/r/156909
-- Credit: @ddanila for the lower interval's verifier and two-position test.
-- Source: https://lefttosolve.com/r/149114
-- Credit: @survexman, @Pampasgras, @Alienchisel
-- Source: https://github.com/ddanila/lefttosolve/blob/0d972d4b2a526e049c7d499b66571f38fb73f92d/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
Among the 3600 cutoffs there are 2999 proper divisors and 599
nonunit base-two Fermat residues. In the two remaining cases the
positions 117 (k = 700, c = 3) and 140 (k = 785, c = 4) give,
respectively, 57259 and 59 times a prime. These witnesses prove
the conclusions irrespective of primality of the cutoffs. The
decimal recurrence uses N + 1 = 5 * c * 10^(k - 1) to test all
six columns in the same way, including odd leading digits.

PARI/GP primecert gave chains of 100 and 106 links. The initial
point in each link is multiplied by the recorded cofactor and then
scaled to equal coordinates for the public verifier. Lean checks
every order test and the Pocklington certificates at the base.
-/

namespace DecInterval.SemiprimeCert

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Product of the prime powers `f ^ e` of a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (prodF r) == 1) && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington's test: `F = prodF fs` divides `p - 1`, `F ^ 2 > p`, `a ^ (p - 1) ≡ 1`, and
`a ^ ((p - 1) / f) - 1` is coprime to `p` for each prime `f` of `fs`. -/
def pockOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let F := prodF fs
  Nat.ble 3 p && Nat.blt p (2 ^ 1024) && ((p - 1) % F == 0) &&
    Nat.blt p (F * F) && (powMod p 1024 a (p - 1) 1 == 1) && copChain fs &&
    fs.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pock_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : pockOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [pockOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hpow⟩, hcop⟩, hall⟩ := h
  have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq' : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.minFac.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD p.minFac] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod p.minFac) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD p.minFac] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod p.minFac) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod p.minFac) ∣ p.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod p.minFac) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ p.minFac - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod p.minFac) * s := by
        rw [ht, show orderOf (a : ZMod p.minFac) * (x.1 * s) =
          (orderOf (a : ZMod p.minFac) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod p.minFac) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD p.minFac] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p.minFac) = ((1 : ℕ) : ZMod p.minFac) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3 : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD p.minFac] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
        calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD p.minFac] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod p.minFac) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  have hFq : prodF fs ∣ p.minFac - 1 := prodF_dvd _ fs hcop key
  have hFle : prodF fs ≤ p.minFac - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hFq
  have hm := Nat.mul_le_mul hFle hFle
  have h2 := hq.two_le
  have : (p.minFac - 1) * (p.minFac - 1) < p.minFac ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Check that `p` has no odd divisor `≥ d` up to `√p`, with fuel. -/
def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

/-- Entries checked in order; every factor is a small prime or an earlier entry (`acc`). -/
def seqOK : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => pockOK x.1 x.2.1 x.2.2 && x.2.2.all (fun f => smallOK f.1 || acc.contains f.1) &&
      seqOK r (x.1 :: acc)

theorem seq_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), seqOK L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime := pock_sound _ _ _ hp (fun f hf => (hfs f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seq_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

end DecInterval.SemiprimeCert

namespace DecInterval.MO239499


open WeierstrassCurve

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private abbrev RawPoint (N : ℕ) := Option (ZMod N × ZMod N)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def shortCurve {N : ℕ} (a b : ZMod N) : WeierstrassCurve.Affine (ZMod N) :=
  ⟨0, 0, 0, a, b⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def coordinates {p : ℕ} {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → RawPoint p
  | .zero => none
  | .some x y _ => some (x, y)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def reducePoint {N p : ℕ} (f : ZMod N →+* ZMod p) (P : RawPoint N) : RawPoint p :=
  P.map fun v => (f v.1, f v.2)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def affineResult {N : ℕ} (x u y t : ZMod N) : RawPoint N :=
  let z := t ^ 2 - x - u
  some (z, -(t * (z - x) + y))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStep {N : ℕ} (x u y num den : ZMod N) : Option (RawPoint N) :=
  if den.val.Coprime N then some (affineResult x u y (num * den⁻¹)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAdd {N : ℕ} (a : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStep x u y (3 * x ^ 2 + a) (2 * y)
      else none
    else checkedStep x u y (y - v) (x - u)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem inverse_reduces {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {z : ZMod N} (hc : z.val.Coprime N) :
    f z ≠ 0 ∧ f z⁻¹ = (f z)⁻¹ := by
  have hmul : z * z⁻¹ = 1 := by
    rw [← ZMod.natCast_zmod_val z]
    exact ZMod.coe_mul_inv_eq_one z.val hc
  have hm : f z * f z⁻¹ = 1 := by
    simpa only [map_mul, map_one] using congrArg f hmul
  have hn : f z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact zero_ne_one hm
  exact ⟨hn, mul_left_cancel₀ hn (hm.trans (mul_inv_cancel₀ hn).symm)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem affineResult_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b x u y v num den : ZMod N}
    (hP : (shortCurve (f a) (f b)).Nonsingular (f x) (f y))
    (hQ : (shortCurve (f a) (f b)).Nonsingular (f u) (f v))
    (hc : den.val.Coprime N)
    (hxy : ¬ (f x = f u ∧ f y = (shortCurve (f a) (f b)).negY (f u) (f v)))
    (hs : (shortCurve (f a) (f b)).slope (f x) (f u) (f y) (f v) =
      f num / f den) :
    coordinates (Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ) =
      reducePoint f (affineResult x u y (num * den⁻¹)) := by
  rw [Affine.Point.add_some hxy]
  simp only [coordinates, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [hs]
  simp [reducePoint, affineResult, shortCurve, div_eq_mul_inv, (inverse_reduces f hc).2]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAdd_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N}
    {U V R : RawPoint N} (P Q : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P = reducePoint f U) (hQ : coordinates Q = reducePoint f V)
    (hc : checkedAdd a U V = some R) :
    coordinates (P + Q) = reducePoint f R := by
  rcases U with _ | ⟨x, y⟩
  · have : P = 0 := by cases P <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst P
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hQ
  rcases V with _ | ⟨u, v⟩
  · have : Q = 0 := by cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst Q
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hP
  cases P with
  | zero => simp [coordinates, reducePoint] at hP
  | some x' y' hx' =>
    cases Q with
    | zero => simp [coordinates, reducePoint] at hQ
    | some u' v' hu' =>
      simp only [coordinates, reducePoint, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP hQ
      rcases hP with ⟨rfl, rfl⟩
      rcases hQ with ⟨rfl, rfl⟩
      by_cases hx : x = u
      · subst u
        by_cases hy : y = -v
        · subst y
          simp [checkedAdd] at hc
          subst R
          rw [Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, shortCurve])]
          rfl
        · by_cases hev : y = v
          · subst v
            by_cases hden : (2 * y).val.Coprime N
            · simp only [checkedAdd, if_true, if_neg hy, checkedStep, if_pos hden,
                Option.some.injEq] at hc
              subst R
              have hd := (inverse_reduces f hden).1
              have hyy : f y ≠ (shortCurve (f a) (f b)).negY (f x) (f y) := by
                intro he
                apply hd
                simp [shortCurve, Affine.negY] at he
                rw [map_mul, map_ofNat]
                linear_combination he
              apply affineResult_correct f hx' hu' hden (fun hh => hyy hh.2)
              rw [Affine.slope_of_Y_ne rfl hyy]
              simp [shortCurve, Affine.negY, sub_eq_add_neg, two_mul, map_ofNat]
            · simp [checkedAdd, hy, checkedStep, hden] at hc
          · simp [checkedAdd, hy, hev] at hc
      · by_cases hden : (x - u).val.Coprime N
        · simp only [checkedAdd, if_neg hx, checkedStep, if_pos hden, Option.some.injEq] at hc
          subst R
          have hd := (inverse_reduces f hden).1
          have hxx : f x ≠ f u := by
            intro he
            apply hd
            rw [map_sub, he, sub_self]
          exact affineResult_correct f hx' hu' hden (fun hh => hxx hh.1)
            (by rw [Affine.slope_of_X_ne hxx, map_sub, map_sub])
        · simp [checkedAdd, hx, checkedStep, hden] at hc

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMul {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAdd a Q Q
    if bit then checkedAdd a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMul_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N} {P : RawPoint N}
    (P' : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P' = reducePoint f P) (n : ℕ) :
    ∀ {R}, checkedMul a P n = some R → coordinates (n • P') = reducePoint f R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simp only [checkedMul, Nat.binaryRec_zero, Option.some.injEq] at h
    subst R
    rw [zero_nsmul]
    rfl
  | bit bit n ih =>
    intro R h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R at h
    cases hQ : checkedMul a P n with
    | none => simp [hQ] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAdd a Q Q with
      | none => simp [hQ, hT] at h
      | some T =>
        have hT' := checkedAdd_correct f (n • P') (n • P') hQ' hQ' hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simpa only [Nat.bit_false, two_mul, add_nsmul] using hT'
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          have hR := checkedAdd_correct f (n • P' + n • P') P' hT' hP h
          simpa only [Nat.bit_true, two_mul, add_nsmul, one_nsmul] using hR

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def pointTag {p : ℕ} (a b : ZMod p) :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem pointTag_injective {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointTag a b) := by
  intro P Q h
  rcases P with _ | ⟨x, y, hy⟩ <;> rcases Q with _ | ⟨u, v, hv⟩
  · rfl
  · simp [pointTag] at h
  · simp [pointTag] at h
  simp only [pointTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  rcases Affine.Y_eq_of_X_eq hy.1 hv.1 rfl with e | e
  · subst v
    rfl
  · have hn : y = -v := by simpa [shortCurve, Affine.negY] using e
    rw [hn, neg_neg] at hb
    have hi : (-v).val ≤ v.val ↔ v.val ≤ (-v).val := by
      simpa only [decide_eq_decide] using hb
    have hvv : -v = v := ZMod.val_injective p (by omega)
    simp only [Affine.Point.some.injEq]
    exact ⟨trivial, hn.trans hvv⟩

structure Triple (N : ℕ) where
  x : ZMod N
  y : ZMod N
  z : ZMod N

variable {N : ℕ}

/-- Homogeneous coordinates for the usual affine slope formula. -/
def slopeStep (P : Triple N) (u s t : ZMod N) : Triple N :=
  let t₂ := t * t
  let w := s * s * P.z - (P.x + u) * t₂
  ⟨t * w, s * (P.x * t₂ - w) - P.y * t * t₂, P.z * t * t₂⟩

def twice (a : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z)

def plusBase (v : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P (v * P.z) (P.y - v * P.z) (P.x - v * P.z)

def partialPoint (a v : ZMod N) : ℕ → ℕ → Triple N
  | 0, _ => ⟨0, 0, 0⟩
  | t+1, n =>
    if n = 1 then ⟨v,v,1⟩ else
      let U := twice a (partialPoint a v t (n / 2))
      if n % 2 = 0 then U else plusBase v U

def lastTest (N q A V : ℕ) : Bool :=
  let a : ZMod N := A
  let v : ZMod N := V
  let P := twice a (partialPoint a v (q.log2 + 1) (q / 2))
  (P.z.val.gcd N == 1) && (P.x == v * P.z) && (P.y == -(v * P.z))

variable {p : ℕ} [Fact p.Prime]

private def readPoint (f : ZMod N →+* ZMod p) (P : Triple N) : RawPoint p :=
  some (f P.x / f P.z, f P.y / f P.z)

private theorem readSlope (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (hz : f P.z ≠ 0) (ht : f t ≠ 0) :
    affineResult (f P.x / f P.z) (f u / f P.z) (f P.y / f P.z) (f s / f t) =
      readPoint f (slopeStep P u s t) := by
  simp only [affineResult, readPoint, slopeStep, map_mul, map_add, map_sub,
    Option.some.injEq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

private theorem factorNZ (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (h : f (slopeStep P u s t).z ≠ 0) : f P.z ≠ 0 ∧ f t ≠ 0 := by
  simp only [slopeStep, map_mul, mul_ne_zero_iff] at h
  exact ⟨h.1.1, h.1.2⟩

private theorem nz_coprime (d : ZMod p) (hd : d ≠ 0) : d.val.Coprime p := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [ZMod.natCast_zmod_val]
  exact isUnit_iff_ne_zero.mpr hd

private theorem readTwice (f : ZMod N →+* ZMod p) (a : ZMod N) (P : Triple N)
    (h : f (twice a P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (readPoint f P) =
      some (readPoint f (twice a P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  simp only [map_mul, map_ofNat, mul_ne_zero_iff] at hn
  have hd : 2 * (f P.y / f P.z) ≠ 0 := mul_ne_zero hn.1.1 (div_ne_zero hn.1.2 hz)
  have he : f P.y / f P.z ≠ -(f P.y / f P.z) := by
    intro he
    exact hd (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)
  have hs : (3 * (f P.x / f P.z)^2 + f a) * (2 * (f P.y / f P.z))⁻¹ =
      f (3 * P.x * P.x + a * P.z * P.z) / f (2 * P.y * P.z) := by
    simp only [map_add, map_mul, map_ofNat, ← div_eq_mul_inv]
    field_simp
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_pos rfl, if_neg he, if_pos rfl, checkedStep,
    if_pos (nz_coprime _ hd), hs, readSlope f P _ _ _ hz ht]
  rfl

private theorem readPlus (f : ZMod N →+* ZMod p) (a v : ZMod N) (P : Triple N)
    (h : f (plusBase v P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (some (f v, f v)) =
      some (readPoint f (plusBase v P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P (v * P.z) (P.y - v * P.z) (P.x - v * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  rw [map_sub, map_mul] at hn
  have he : f P.x / f P.z ≠ f v := fun e => hn (sub_eq_zero.mpr ((div_eq_iff hz).mp e))
  have hd := sub_ne_zero.mpr he
  have hs : (f P.y / f P.z - f v) * (f P.x / f P.z - f v)⁻¹ =
      f (P.y - v * P.z) / f (P.x - v * P.z) := by
    rw [← div_eq_mul_inv, div_eq_div_iff hd ht, map_sub, map_sub, map_mul]
    field_simp
  have hu : f (v * P.z) / f P.z = f v := by rw [map_mul, mul_div_cancel_right₀ _ hz]
  have hw := readSlope f P (v * P.z) (P.y - v * P.z) _ hz ht
  rw [hu] at hw
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_neg he, checkedStep, if_pos (nz_coprime _ hd), hs, hw]
  rfl

private theorem mulBit {r : ℕ} {a : ZMod r} {V Q T : RawPoint r} (n : ℕ) (b : Bool)
    (hq : checkedMul a V n = some Q) (ht : checkedAdd a Q Q = some T) :
    checkedMul a V (Nat.bit b n) = if b then checkedAdd a T V else some T := by
  rw [checkedMul, Nat.binaryRec_eq b n (Or.inl rfl)]
  change (do
    let P ← checkedMul a V n
    let S ← checkedAdd a P P
    if b then checkedAdd a S V else some S) = _
  rw [hq]
  simp [ht, Bind.bind, Option.bind]

private theorem readPartial (f : ZMod N →+* ZMod p) (a v : ZMod N) (t n : ℕ)
    (hn : 0 < n) (h : f (partialPoint a v t n).z ≠ 0) :
    checkedMul (f a) (some (f v, f v)) n = some (readPoint f (partialPoint a v t n)) := by
  induction t generalizing n with
  | zero => simp [partialPoint] at h
  | succ t ih =>
    rw [partialPoint] at h ⊢
    by_cases hn1 : n = 1
    · subst n
      have hh := mulBit (a := f a) (V := some (f v, f v)) (Q := none) (T := none)
        0 true (by simp [checkedMul]) (by rfl)
      simpa [Nat.bit_true, readPoint, checkedAdd] using hh
    rw [if_neg hn1] at h ⊢
    let P := partialPoint a v t (n / 2)
    have hpos : 0 < n / 2 := by omega
    by_cases hpar : n % 2 = 0
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_pos hpar] at h
      obtain ⟨hz, ht⟩ := readTwice f a P h
      have hm := mulBit (n / 2) false (ih (n / 2) hpos hz) ht
      rw [show Nat.bit false (n / 2) = n by change 2 * (n / 2) = n; omega] at hm
      simpa only [hpar, if_true, Bool.false_eq_true, if_false] using hm
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_neg hpar] at h
      obtain ⟨hu, ha⟩ := readPlus f a v (twice a P) h
      obtain ⟨hz, ht⟩ := readTwice f a P hu
      have hm := mulBit (n / 2) true (ih (n / 2) hpos hz) ht
      rw [show Nat.bit true (n / 2) = n by change 2 * (n / 2) + 1 = n; omega] at hm
      simpa only [hpar, if_false] using hm.trans ha

private theorem verifyTest [NeZero N] (f : ZMod N →+* ZMod p) (q A V : ℕ)
    (ho : q % 2 = 1) (hq : 2 ≤ q) (h : lastTest N q A V = true) :
    checkedMul (f A) (some (f V, f V)) q = some none := by
  let a : ZMod N := A
  let v : ZMod N := V
  let P := partialPoint a v (q.log2 + 1) (q / 2)
  let U := twice a P
  simp only [lastTest, Bool.and_eq_true, beq_iff_eq] at h
  have hz : f U.z ≠ 0 := (inverse_reduces f (z := U.z) h.1.1).1
  have hx : U.x = v * U.z := h.1.2
  have hy : U.y = -(v * U.z) := h.2
  have hu : readPoint f U = some (f v, -f v) := by
    simp [readPoint, hx, hy, mul_div_cancel_right₀ _ hz, neg_div]
  obtain ⟨hP, hd⟩ := readTwice f a P hz
  have hp := readPartial f a v (q.log2 + 1) (q / 2) (by omega) hP
  have hm := mulBit (q / 2) true hp hd
  rw [show Nat.bit true (q / 2) = q by change 2 * (q / 2) + 1 = q; omega] at hm
  change checkedMul (f a) (some (f v, f v)) q =
    if true then checkedAdd (f a) (readPoint f U) (some (f v, f v)) else some (readPoint f U) at hm
  rw [hu] at hm
  simpa [checkedAdd, a, v] using hm

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A prime-order point modulo every prime divisor gives a certificate for N
when the order exceeds the elementary point-count bound at sqrt N. -/
theorem prime_of_public_certificate {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (A V : ℕ) (ho : q % 2 = 1)
    (hy : (2 * (V : ZMod N)).val.Coprime N) (h : lastTest N q A V = true) :
    N.Prime := by
  let a : ZMod N := A
  let x : ZMod N := V
  let y := x
  let b := y ^ 2 - x ^ 3 - a * x
  have heq : y ^ 2 = x ^ 3 + a * x + b := by unfold b; ring
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom (Nat.minFac_dvd N) (ZMod p)
  have on : (shortCurve (f a) (f b)).Nonsingular (f x) (f y) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    constructor
    · simpa [shortCurve] using congrArg f heq
    · apply Or.inr
      simpa [shortCurve, y, x, map_ofNat] using (inverse_reduces f (z := 2 * y) hy).1
  let P := Affine.Point.some _ _ on
  have hzero : q • P = 0 := by
    have hcheck := verifyTest f q A V ho hq.two_le h
    have hcoords := checkedMul_correct (RingHom.id (ZMod p)) (a := f a) (b := f b)
      P (P := some (f x, f y)) rfl q hcheck
    generalize HE : q • P = Q at hcoords ⊢
    cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
  have horder : addOrderOf P = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_of_nsmul_eq_zero hzero) with he | he
    · exact (Affine.Point.some_ne_zero on (AddMonoid.addOrderOf_eq_one_iff.mp he)).elim
    · exact he
  let : Fintype (shortCurve (f a) (f b)).Point :=
    Fintype.ofInjective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hcard : Fintype.card (shortCurve (f a) (f b)).Point ≤ 2 * p + 1 := by
    simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm, add_comm] using
      Fintype.card_le_of_injective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hdvd : q ∣ Fintype.card (shortCurve (f a) (f b)).Point := by
    rw [← horder]
    exact addOrderOf_dvd_card
  have hc : q ≤ 2 * p + 1 := (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
  have hpbound : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hhalf : q / 2 ≤ p := by omega
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_left hhalf 2).trans hpbound)

end DecInterval.MO239499

namespace DecInterval.MO239499

variable {N : ℕ}

/- Check the homogeneous recurrence in natural numbers, reducing only
at the boundaries of arithmetic expressions. The map back into ZMod
below identifies the computations at every prefix of the multiplier. -/
private structure Coords where
  x : ℕ
  y : ℕ
  z : ℕ

private def Coords.read (N : ℕ) (P : Coords) : Triple N := ⟨P.x, P.y, P.z⟩

private def minus (N x y : ℕ) := x + (N - y % N)

private theorem minus_eq (N x y : ℕ) [NeZero N] :
    (minus N x y : ZMod N) = (x : ZMod N) - y := by
  unfold minus
  rw [Nat.cast_add, Nat.cast_sub (Nat.mod_lt y (NeZero.pos N)).le,
    ZMod.natCast_mod, ZMod.natCast_self, zero_sub, sub_eq_add_neg]

private def step (N : ℕ) (P : Coords) (u s t : ℕ) : Coords :=
  let t₂ := t * t % N
  let w := minus N (s * s * P.z % N) ((P.x + u) * t₂)
  ⟨t * w % N, minus N (s * minus N (P.x * t₂ % N) w % N) (P.y * t * t₂),
   P.z * t * t₂ % N⟩

private def dbl (N A : ℕ) (P : Coords) : Coords :=
  step N P P.x ((3 * P.x * P.x + A * P.z * P.z) % N) (2 * P.y * P.z % N)

private def inc (N V : ℕ) (P : Coords) : Coords :=
  let d := V * P.z
  step N P d (minus N P.y d) (minus N P.x d)

private def run (N A V : ℕ) : ℕ → ℕ → Coords
  | 0, _ => ⟨0,0,0⟩
  | t+1, n =>
    if n = 1 then ⟨V,V,1⟩ else
      let U := dbl N A (run N A V t (n / 2))
      if n % 2 = 0 then U else inc N V U

private theorem read_step [NeZero N] (P : Coords) (u s t : ℕ) :
    (step N P u s t).read N = slopeStep (P.read N) u s t := by
  simp only [step, Coords.read, slopeStep, ZMod.natCast_mod, Nat.cast_mul,
    minus_eq, Nat.cast_add]

private theorem read_dbl [NeZero N] (A : ℕ) (P : Coords) :
    (dbl N A P).read N = twice A (P.read N) := by
  rw [dbl, read_step]
  simp only [twice, Coords.read, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat]

private theorem read_inc [NeZero N] (V : ℕ) (P : Coords) :
    (inc N V P).read N = plusBase V (P.read N) := by
  simp only [inc, read_step]
  simp only [Coords.read, plusBase, minus_eq, Nat.cast_mul]

private theorem read_run [NeZero N] (A V t n : ℕ) :
    (run N A V t n).read N = partialPoint A V t n := by
  induction t generalizing n with
  | zero => simp [run, Coords.read, partialPoint]
  | succ t ih =>
    rw [run, partialPoint]
    by_cases h : n = 1
    · simp [h, Coords.read]
    simp only [if_neg h]
    by_cases hp : n % 2 = 0 <;> simp only [hp, if_true, if_false,
      read_inc, read_dbl, ih]

private def fast (N q A V : ℕ) : Bool :=
  let P := dbl N A (run N A V (q.log2 + 1) (q / 2))
  (P.z.gcd N == 1) && (P.x % N == V * P.z % N) && ((P.y + V * P.z) % N == 0)

private theorem fast_sound [NeZero N] (q A V : ℕ) (h : fast N q A V = true) :
    lastTest N q A V = true := by
  let P := dbl N A (run N A V (q.log2 + 1) (q / 2))
  have er : P.read N = twice (N := N) A (partialPoint A V (q.log2 + 1) (q / 2)) := by
    unfold P
    rw [read_dbl, read_run]
  simp only [fast, Bool.and_eq_true, beq_iff_eq] at h
  change (P.z.gcd N = 1 ∧ P.x % N = V * P.z % N) ∧ (P.y + V * P.z) % N = 0 at h
  simp only [lastTest, Bool.and_eq_true, beq_iff_eq, ← er, Coords.read]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ZMod.val_natCast, ← Nat.gcd_rec N P.z, Nat.gcd_comm]
    exact h.1.1
  · simpa only [ZMod.natCast_mod, Nat.cast_mul] using
      congrArg (fun x : ℕ => (x : ZMod N)) h.1.2
  · apply eq_neg_of_add_eq_zero_left
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] using
      congrArg (fun x : ℕ => (x : ZMod N)) h.2

def linkOK (N q A V : ℕ) : Bool :=
  Nat.blt 1 N && Nat.blt N ((q / 2) ^ 2) && (q % 2 == 1) &&
    ((2 * (V : ZMod N)).val.gcd N == 1) && fast N q A V

theorem link {N q : ℕ} (hq : q.Prime) (A V : ℕ) (h : linkOK N q A V = true) :
    N.Prime := by
  simp only [linkOK, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hN, hs⟩, ho⟩, hy⟩, hc⟩ := h
  let : NeZero N := ⟨by omega⟩
  exact prime_of_public_certificate hN hq hs A V ho hy (fast_sound q A V hc)

/- Each group begins with a prime already checked. Every link supplies
a new candidate and two point parameters, using the previous prime
as its order. The proof checks every link before advancing. -/
def ladder (target : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | q, [] => q == target
  | q, (n,A,V) :: ls => linkOK n q A V && ladder target n ls

theorem ladder_sound {q : ℕ} (hq : q.Prime) (n : ℕ) (ls : List (ℕ × ℕ × ℕ))
    (h : ladder n q ls = true) : n.Prime := by
  induction ls generalizing q with
  | nil =>
    have hn : q = n := eq_of_beq h
    exact hn ▸ hq
  | cons l ls ih =>
    rcases l with ⟨m,A,V⟩
    rw [ladder, Bool.and_eq_true] at h
    exact ih (link hq A V h.1) h.2

end DecInterval.MO239499

namespace DecInterval.OnePosition

open DecInterval.SemiprimeCert

/-- For N + 1 = b * 10^k the Fermat test needs only k decimal lifts.
The inner reduction uses natural powers with fixed exponent ten. -/
def lift10 (N b : ℕ) : ℕ → ℕ
  | 0 => 2^b % N
  | k+1 => (lift10 N b k)^10 % N

lemma lift10_eq (N b k : ℕ) : lift10 N b k = 2^(b*10^k) % N := by
  induction k with
  | zero => simp [lift10]
  | succ k ih =>
    rw [lift10, ih, ← Nat.pow_mod, pow_succ 10, ← mul_assoc, ← pow_mul]

def compOK (N w b k : ℕ) : Bool :=
  match w == 0 with
  | true => Nat.blt 4 N && (lift10 N b k != 4)
  | false => Nat.blt 1 w && Nat.blt w N && (N % w == 0)

theorem comp_sound (N w b k : ℕ) (h : compOK N w b k = true)
    (he : N + 1 = b * 10^k) : ¬ N.Prime := by
  intro hp
  by_cases hw : w = 0
  · subst hw
    simp only [compOK, beq_self_eq_true, Bool.and_eq_true, Nat.blt_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨hl, hf⟩ := h
    have hc : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)
    have hpow := Nat.ModEq.pow_card_sub_one_eq_one hp hc
    have heq : b * 10^k = N-1+2 := by omega
    apply hf
    rw [lift10_eq, heq, pow_add]
    have heq : 2^(N-1) * 2^2 % N = 4 % N := hpow.mul_right (2^2)
    exact heq.trans (Nat.mod_eq_of_lt hl)
  · have hwf : (w == 0) = false := beq_false_of_ne hw
    simp only [compOK, hwf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases hp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

-- Row k - 601 contains a divisor per column c - 3. Zero requests
-- a Fermat test. One marks an omitted column or exceptional case.
set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
noncomputable def factors : List (List ℕ) :=
  [[7, 221591, 1, 0, 12016553, 1, 6061, 2737],
   [10229, 77713, 1, 13, 25452839, 1, 8663, 6350749],
   [0, 0, 1, 56729209, 39315763, 1, 11, 4049],
   [1541, 7, 1, 383, 1333, 1, 514465615823, 59],
   [705099248941, 29, 1, 7, 871, 1, 1529, 31],
   [669503, 433, 1, 55873, 0, 1, 11431, 146959],
   [94578463, 739, 1, 19, 29, 1, 67001, 7091609],
   [577, 19929997559, 1, 12779, 0, 1, 275114052220327, 0],
   [491929309, 31, 1, 0, 113081802563, 1, 86492387531, 0],
   [5412191, 7, 1, 514249, 259943, 1, 449, 83999],
   [241, 251, 1, 452143937, 3419, 1, 1441, 469289],
   [342653, 3879484207, 1, 3321337, 0, 1, 15630142703, 0],
   [55489, 7776218939, 1, 17, 1787963, 1, 11, 7],
   [92957, 152609, 1, 1001533, 1109, 1, 62417, 43891],
   [3763, 243883249428960289, 1, 10159697, 449, 1, 4499, 0],
   [6197, 7, 1, 14456353, 111539, 1, 1999, 0],
   [6599, 0, 1, 3830407, 247, 1, 305239, 6625631],
   [0, 5848533839, 1, 21228793, 548407, 1, 4721017, 418811],
   [779665243, 0, 1, 47059, 66467689, 1, 81301, 328223],
   [43, 113, 1, 1417, 0, 1, 0, 1713057799],
   [2239261, 1831, 1, 71, 15488583277, 1, 70169, 0],
   [0, 399833, 1, 25537, 0, 1, 0, 686531],
   [17, 3638729, 1, 2423751263773, 1910129, 1, 20801, 1633],
   [255911, 83452307643235943, 1, 0, 61, 1, 7, 0],
   [19004083, 0, 1, 1138364917, 109523765803, 1, 11, 7],
   [23, 0, 1, 21981947, 1920301, 1, 337278811625759, 29],
   [101111, 56999, 1, 103, 37496003513, 1, 1458462266789, 49961],
   [1646608518629544289, 7, 1, 9661, 543149, 1, 65297, 8759],
   [0, 0, 1, 70844627, 141739, 1, 19905919, 977],
   [6691, 52235794265423, 1, 12742907, 19051, 1, 1416751, 66426761],
   [413, 234251, 1, 1253653, 5879, 1, 11, 2681],
   [12409, 0, 1, 13, 0, 1, 223, 7989242373302984869],
   [15826712947, 29, 1, 367, 1291, 1, 569710361, 26503],
   [524339748437, 3177839, 1, 270131, 205189, 1, 17535189193, 826121],
   [2393, 1609, 1, 46464551, 7163, 1, 25285139, 3937],
   [40831243, 294810953663, 1, 0, 278569, 1, 3727146135041, 0],
   [388801, 663164659, 1, 14767, 398538947, 1, 138706943192059, 1148441],
   [0, 42007169, 1, 7998757, 43349, 1, 1429274581853524447, 57266184881],
   [95384748061, 5549, 1, 432847, 23936659, 1, 11, 337],
   [1523593, 1057, 1, 23, 32191, 1, 0, 0],
   [549239, 0, 1, 1099, 221, 1, 781, 14321],
   [3629, 0, 1, 235427, 0, 1, 3143, 0],
   [7, 0, 1, 1697897, 0, 1, 2203861, 32599],
   [28513, 0, 1, 13, 0, 1, 30986670287, 269],
   [91608385501, 9511, 1, 191777, 0, 1, 11, 19465660679],
   [2683, 119, 1, 5437, 21629, 1, 154313, 3617239],
   [559619, 569, 1, 7, 134251, 1, 47179, 0],
   [6070919, 3837897552721, 1, 205716419, 0, 1, 7, 1082299],
   [23166731, 19, 1, 0, 3205106647, 1, 3911149, 119],
   [25489, 0, 1, 1391, 0, 1, 165761, 31],
   [0, 37039, 1, 46070890282687, 48054667379, 1, 37071016301, 132343],
   [1963991, 161, 1, 181, 113, 1, 0, 541],
   [203831, 432656401, 1, 7, 139434217, 1, 68861881, 0],
   [53, 31, 1, 352850989, 167, 1, 3526999, 29],
   [119, 0, 1, 467, 107, 1, 209, 7],
   [264628352630268149, 0, 1, 32796959, 383, 1, 154153, 0],
   [0, 4142381, 1, 2383, 17, 1, 18821, 67289],
   [0, 7, 1, 719, 1291855463, 1, 42001, 71],
   [0, 1861, 1, 7, 7033, 1, 11, 0],
   [173254901, 47, 1, 8789437, 1783, 1, 119, 0],
   [39137, 765570666579721, 1, 37448018897, 1993, 1, 5269, 679],
   [22193560500581, 4554511317497, 1, 417783431, 0, 1, 359, 59],
   [461531573, 109, 1, 0, 9569645417, 1, 242310431, 1099993],
   [3331, 42553, 1, 59, 18606727, 1, 0, 19],
   [143167, 0, 1, 50865941, 56849, 1, 11, 7235422292812039],
   [182093, 127, 1, 79771809828913, 16363357, 1, 7, 0],
   [114554697602352039383323, 19, 1, 8627, 43, 1, 4631, 161],
   [0, 16932944111, 1, 218592673, 0, 1, 31, 0],
   [457571, 61349, 1, 579481229, 3611, 1, 6281, 709622728035418991],
   [4963561, 7, 1, 97, 3634611187, 1, 127679, 4519],
   [4097, 1629521, 1, 581, 166813903451, 1, 11, 148633],
   [2207, 3410666239, 1, 47, 0, 1, 161, 181],
   [7, 61, 1, 19818803, 18037, 1, 209, 244447],
   [82897417, 23, 1, 304811, 0, 1, 115393, 270229],
   [19577, 18358065749, 1, 706109, 7609163, 1, 4741, 122833],
   [0, 313873, 1, 263, 0, 1, 368329327, 941],
   [0, 0, 1, 119, 677261, 1, 11, 8391017],
   [19, 764201, 1, 61, 0, 1, 1233169, 11161],
   [2970948534491, 0, 1, 19, 13919, 1, 11, 171200113],
   [8333137, 267348439, 1, 13, 1847, 1, 0, 117149],
   [7079, 691, 1, 257, 0, 1, 203576879, 17],
   [0, 679, 1, 6317109013489, 134279, 1, 751, 551],
   [3277914082451, 379, 1, 6139, 2470425162472027319, 1, 100489631, 192377417],
   [29210569, 15593, 1, 4616629, 9943, 1, 110873, 3093403919829109],
   [1669423, 19, 1, 25091491, 348163, 1, 681824539, 1152669427973119],
   [77024614532279, 4337, 1, 414661, 1949261, 1, 0, 966507811],
   [354396228583362113, 1021, 1, 22699, 0, 1, 3839, 6296363840681],
   [0, 1799, 1, 1632083, 3943601423, 1, 0, 251],
   [13335851951, 468707251, 1, 7, 216336679, 1, 2892438791, 8534863],
   [621769, 0, 1, 0, 0, 1, 3310561303, 199],
   [7, 88193069, 1, 71, 725029, 1, 499301, 772622742647],
   [23, 0, 1, 13, 11549, 1, 42489447641, 179939],
   [53, 26431, 1, 2631112075041659899, 0, 1, 53581, 71],
   [0, 119, 1, 2112318155855389, 31, 1, 8809, 1129],
   [0, 53531, 1, 306180253969541, 330574439, 1, 11, 2759],
   [4009, 23, 1, 38787923, 0, 1, 7, 0],
   [198709636909, 131, 1, 38057, 48131, 1, 136081, 2682403946327],
   [0, 9601, 1, 76239291011, 445673, 1, 241583, 691],
   [0, 18837283622065169, 1, 0, 0, 1, 4609, 10798583],
   [1, 292313, 1, 531169, 23729371, 1, 0, 19],
   [134237, 0, 1, 3874661, 13, 1, 3183244361, 0],
   [3409051, 367391, 1, 2269, 0, 1, 16177, 13099],
   [7973, 487141, 1, 107, 0, 1, 10266509, 2177],
   [13515889, 337, 1, 13, 67, 1, 193057, 0],
   [0, 0, 1, 113, 1649, 1, 25729, 0],
   [2540449, 23359, 1, 1298350667, 876699949327841609911, 1, 7384703, 61],
   [456565493, 132491, 1, 58153798213, 82961378669, 1, 11, 13679],
   [20978715632794483, 127, 1, 887, 107, 1, 556087, 60941],
   [1981, 454771, 1, 113300752567, 1333, 1, 209, 1057],
   [0, 75533655247, 1, 28069847, 115931, 1, 558967, 224605261],
   [44273, 24387808312669, 1, 2915383, 449, 1, 781, 73913927],
   [29, 623, 1, 114623, 1457089, 1, 0, 0],
   [13019055593, 1341349, 1, 7, 995371, 1, 499898839, 47039],
   [986299823, 25351087, 1, 0, 4203653029607, 1, 7, 119771],
   [725118653, 65081, 1, 5111, 3086381, 1, 1441429, 1337],
   [1151, 0, 1, 794989, 0, 1, 11201, 0],
   [79379, 15711649, 1, 2404820741, 0, 1, 1991, 4999],
   [0, 159551, 1, 47, 12681467, 1, 0, 45239],
   [9290628163, 409, 1, 13430674358507, 30370842151, 1, 380369, 5969],
   [71, 291271993, 1, 0, 0, 1, 16009, 59],
   [13069, 3678684383849, 1, 5446729, 17, 1, 11, 7],
   [17332712497, 0, 1, 767, 0, 1, 263, 0],
   [272111701, 6091, 1, 15746559119, 25353193681, 1, 6839789, 67009],
   [613267, 150922180338097, 1, 295349629, 31, 1, 17, 1569679],
   [9775921, 188011, 1, 2127839, 1077932082253, 1, 1582141, 253177],
   [65621, 7463, 1, 71, 0, 1, 354697, 320462070601],
   [7, 365129, 1, 563, 0, 1, 209, 7],
   [30682517, 147023, 1, 40088300744869, 184757, 1, 31, 2023429],
   [16125071, 804557348629, 1, 43481759, 0, 1, 144580381, 17],
   [32649403, 354468550751, 1, 56801713, 43, 1, 47, 0],
   [6291038213, 0, 1, 7, 256061, 1, 2279189, 3607],
   [319219, 113, 1, 0, 0, 1, 52489087, 131],
   [848281, 61, 1, 19, 0, 1, 496969, 50891617],
   [966643, 78977, 1, 11916229, 9508610933137, 1, 10645005278736727, 2179],
   [10489, 0, 1, 0, 163717979, 1, 202291239029, 8910458314999],
   [623327292743, 209713, 1, 0, 947, 1, 2596824991, 19],
   [122811363537403, 1531, 1, 18708874597, 14807, 1, 7711, 352323033044009],
   [568151, 613903, 1, 61, 0, 1, 659781703, 7279],
   [7, 19, 1, 3049, 455996081, 1, 11, 623],
   [151873, 23, 1, 6383, 0, 1, 17, 759501209],
   [0, 71, 1, 522019, 7013, 1, 1307282716934711, 0],
   [149, 119, 1, 7307, 0, 1, 0, 684809],
   [163, 154351, 1, 21149208493, 110903, 1, 2891339, 0],
   [0, 15916428390311, 1, 0, 61, 1, 32724828073, 4861],
   [7250453, 67831, 1, 0, 0, 1, 5655331, 119],
   [43, 4447, 1, 13, 0, 1, 1432567, 0],
   [59, 5651, 1, 12853, 4553, 1, 11, 0],
   [208854604599889, 168866721390893407, 1, 433151, 11658641, 1, 136053481, 23098545209],
   [0, 0, 1, 7, 13, 1, 11, 167],
   [2160189743, 60833, 1, 17776631, 3253, 1, 7, 0],
   [119, 1200045331349, 1, 4237, 31521967, 1, 11, 6167],
   [416507827, 146593, 1, 13, 0, 1, 0, 16811],
   [491, 785221, 1, 249083, 17, 1, 11, 2969],
   [119183, 7, 1, 2443417, 31, 1, 97, 19],
   [1960807, 18749, 1, 193097059078664923609, 13, 1, 252131, 713],
   [699645217421, 48261407, 1, 170879, 9055165199, 1, 171241, 0],
   [791, 207585065139939368591, 1, 14073671, 81857, 1, 11, 2505749687],
   [1219, 17, 1, 13, 229, 1, 5921, 3115119551],
   [0, 110123265059, 1, 0, 0, 1, 11, 478937],
   [5144046961780847, 10801, 1, 0, 367, 1, 60007, 0],
   [326528100026573, 251, 1, 73793815991, 2880761, 1, 16291, 25685623],
   [0, 443647, 1, 1187, 179, 1, 7, 0],
   [7, 71809, 1, 9678601, 0, 1, 209, 61055953],
   [2141, 291983, 1, 620683739, 79408603, 1, 601537, 0],
   [0, 0, 1, 0, 408328306547543, 1, 29909, 1171799673791],
   [3677, 41167, 1, 97, 6482677, 1, 0, 1753079],
   [2674729, 21953671, 1, 8267, 13, 1, 11, 0],
   [371313941, 1913, 1, 9203, 2083, 1, 5089, 0],
   [104587, 929, 1, 7771, 5233637, 1, 217047919, 7],
   [160624153, 11743, 1, 13, 10454747, 1, 1504035207313, 5356979025823081],
   [3979283831, 369336581, 1, 0, 0, 1, 94515949, 343490929],
   [790411, 7, 1, 65159, 43, 1, 17, 10811],
   [0, 29, 1, 3038633120971, 13, 1, 20119, 0],
   [0, 527, 1, 0, 8670333883, 1, 5663, 1181],
   [165431, 6775229, 1, 0, 40261041024833, 1, 613099091, 348761],
   [0, 77978961551591, 1, 6879769, 839, 1, 356401, 341569],
   [225710531, 343589, 1, 757, 1906664323, 1, 60841, 391],
   [1355335609, 131047, 1, 56773, 509, 1, 212561, 59],
   [0, 0, 1, 7, 5158411444430021531, 1, 3163721, 0],
   [35233580423, 0, 1, 10486295557, 0, 1, 7, 0],
   [3787, 0, 1, 8702526844643, 303019, 1, 14839, 127462601],
   [16608479, 103373711633, 1, 21885959797, 0, 1, 23, 0],
   [17, 0, 1, 208207, 0, 1, 344276449, 89],
   [55703, 644310247, 1, 914773, 124231477, 1, 0, 27029],
   [787587653, 1, 1, 203, 158346721, 1, 979, 49035340409466293359],
   [518537181457, 2630705706744212297, 1, 0, 0, 1, 2191, 1122325249],
   [7, 321595489, 1, 15713, 0, 1, 158411, 1375073],
   [159917, 240768343, 1, 13, 0, 1, 527, 159923430391],
   [0, 31, 1, 106573, 0, 1, 45302741, 3013147394009],
   [2875003, 1803519579622999, 1, 0, 0, 1, 27102937, 3048521101],
   [6130799, 0, 1, 9989, 4919531287969909, 1, 11, 0],
   [540791, 127, 1, 0, 2347, 1, 7, 7806569],
   [7, 1159, 1, 654664453, 376183823, 1, 1199, 119],
   [64014047, 71441, 1, 24817, 2551181, 1, 521251069784114447, 29],
   [0, 0, 1, 9157, 121442987969, 1, 36619, 45631],
   [29, 523103, 1, 2135756893, 38237, 1, 10657, 0],
   [53, 355691261, 1, 35204267, 388037, 1, 229361, 1151],
   [907, 7701937, 1, 61, 347, 1, 637679, 71],
   [233637744529, 117259, 1, 54037, 31, 1, 2609319229, 161],
   [152502523, 89, 1, 13, 36579043, 1, 977, 215791],
   [81050759, 196069, 1, 1559, 65348221, 1, 11, 0],
   [1743655164047, 7, 1, 743, 6271, 1, 937961, 4247681],
   [3745009, 6779, 1, 41027, 7776210481, 1, 263093315309, 168529],
   [19, 31967479, 1, 146101, 1524329, 1, 82692737407, 2789],
   [502621, 0, 1, 323, 0, 1, 11, 7],
   [0, 391, 1, 2951, 1399, 1, 0, 902329819],
   [0, 0, 1, 0, 335987149, 1, 325642654475809, 10412087857],
   [954677, 7, 1, 5113, 0, 1, 0, 19],
   [85097, 0, 1, 749, 9347, 1, 72061, 2924153],
   [13374073, 36008009, 1, 47, 0, 1, 1478519, 1784131],
   [2219, 589500859, 1, 0, 43187909, 1, 11, 1802302540367],
   [1009, 72851384591, 1, 3330587, 41883421, 1, 0, 30700592161279],
   [18482028179, 0, 1, 122641, 0, 1, 11231, 0],
   [0, 146447, 1, 73609, 343233325035534106879603, 1, 142673, 0],
   [17, 0, 1, 15967, 247, 1, 11, 31],
   [211, 6599, 1, 23, 14947, 1, 465689, 359],
   [36659, 179, 1, 42149, 17, 1, 209, 7],
   [6961, 7407167, 1, 13, 38069, 1, 31, 0],
   [3012787, 40293720919, 1, 1321, 903938449, 1, 4134581, 1753],
   [210437, 291805409, 1, 0, 7849, 1, 787559, 6421],
   [26269, 0, 1, 119, 11219, 1, 214159, 11569],
   [2226485227, 17, 1, 284173, 166487, 1, 2163833, 29],
   [228907, 0, 1, 161052367352449, 23, 1, 400279, 7],
   [29245949, 0, 1, 10907, 132554581, 1, 0, 396679],
   [71, 0, 1, 896209, 20567, 1, 319, 38063],
   [42821, 1164121, 1, 1153, 0, 1, 334351, 399068039],
   [710887, 3705859, 1, 3985009, 5323487, 1, 22121, 89],
   [0, 23, 1, 0, 0, 1, 237097, 379],
   [2513, 158516143546861, 1, 6121, 768677781229, 1, 11024519, 50113],
   [9476039, 0, 1, 13, 0, 1, 193, 2609921],
   [17, 0, 1, 2241723943004059, 230173, 1, 299189, 361769],
   [50233, 7, 1, 181, 0, 1, 155134327, 1019],
   [30480599, 0, 1, 7, 4199, 1, 59783779, 19210967],
   [16610621, 89944158886913, 1, 1861, 0, 1, 3143, 3061],
   [196985876101, 1975666129, 1, 25276073, 1413367, 1, 89785094660847289, 456407],
   [53, 1609, 1, 1417, 416807, 1, 17, 59],
   [0, 543601, 1, 17, 6266914889, 1, 11, 0],
   [100799, 119, 1, 242903, 1553161, 1, 6841, 251],
   [1031, 0, 1, 7, 75431551, 1, 11, 0],
   [939246534869, 0, 1, 140797, 0, 1, 166327, 0],
   [33464291, 2081, 1, 501961, 20173, 1, 3949, 39224423],
   [1651204163519, 7827560327, 1, 13, 0, 1, 0, 0],
   [184133, 0, 1, 5552506523, 0, 1, 78331, 79170761],
   [67905185089771, 3308753, 1, 0, 31, 1, 13198841, 5996989],
   [557357, 59, 1, 7, 1081483, 1, 11, 9633839],
   [4853, 184442593, 1, 1934778049, 281469341651, 1, 7, 21227471],
   [119, 1023285481951, 1, 2657, 0, 1, 11, 3207617],
   [54269, 0, 1, 5629, 0, 1, 713, 43709],
   [53, 31, 1, 123517, 1863557, 1, 11, 2297],
   [283, 267743, 1, 0, 8629, 1, 738663439, 29],
   [411835986222893, 3604608751, 1, 163793, 9580741963, 1, 781, 196039],
   [705295051, 234809, 1, 6048239, 0, 1, 119, 181],
   [2923081, 3825358861, 1, 17, 0, 1, 153885389779, 2433225127319],
   [383, 17, 1, 13, 1337491, 1, 223, 4799],
   [4698163, 0, 1, 419537, 61015139, 1, 11, 6343],
   [12269, 7, 1, 47, 688959730717, 1, 2616343, 2462821],
   [719, 29, 1, 7, 7840001, 1, 11, 799],
   [7172329, 0, 1, 162958633, 293, 1, 7, 311],
   [1659583373, 0, 1, 19, 899, 1, 105772711, 1057],
   [30770563836479, 1084582841, 1, 299, 0, 1, 566977, 31],
   [0, 251, 1, 0, 47680433, 1, 4169, 0],
   [53, 22169, 1, 10379, 2351, 1, 0, 107239137527050316731],
   [116507477, 257459, 1, 177247, 13, 1, 190557961, 2089],
   [0, 6695631689, 1, 167051, 61, 1, 2082073, 0],
   [1000367061715553, 2869, 1, 111961, 7683209381, 1, 11, 161],
   [409, 0, 1, 923, 48551, 1, 449, 1789],
   [84233, 0, 1, 0, 2461, 1, 16621, 31567],
   [381897050593, 15911, 1, 1259, 6883, 1, 10963079, 52469],
   [245520804315823, 0, 1, 142522849, 1803841, 1, 1661, 1310929],
   [0, 60500569, 1, 1439641031, 2045233, 1, 161, 12379],
   [7, 10670987110009, 1, 3943, 132646921009, 1, 27379, 623],
   [1502853311, 23, 1, 13, 0, 1, 23321, 0],
   [98453, 34631, 1, 11383, 52337, 1, 979, 577462103],
   [32779, 49506569, 1, 1321, 9641, 1, 209201, 0],
   [19801489, 0, 1, 1099, 13, 1, 1103987819, 18631],
   [67111433737, 127, 1, 26458657, 134131, 1, 56389823, 0],
   [695841713, 0, 1, 23901734405251, 11051, 1, 14069, 7],
   [19978606387, 719, 1, 239161, 1667, 1, 5021629271, 29],
   [208267, 3379, 1, 1232164061, 78283, 1, 52909614876472871, 599],
   [4367594213, 7, 1, 1081476661, 94351, 1, 0, 238736624488391],
   [74951, 2622101, 1, 7, 221, 1, 2017244620831, 17183],
   [0, 457, 1, 3936874189, 4147859, 1, 33607, 0],
   [7, 19, 1, 0, 577, 1, 11, 53039],
   [0, 2649238313, 1, 5189951, 0, 1, 8005351, 419],
   [0, 134059748521, 1, 4025950829, 1061, 1, 11, 0],
   [1145813, 119, 1, 13381, 312578165873, 1, 187937, 148901],
   [7837051961732563, 0, 1, 3501504923, 7163, 1, 72742719731, 2921],
   [26659, 2299755029147881, 1, 2910490997123, 0, 1, 7, 337705189],
   [7, 6971, 1, 1597, 713, 1, 337308845071, 12624353],
   [1086359, 47, 1, 12463070087, 128489, 1, 9023141174143, 74517064091],
   [0, 0, 1, 55313, 0, 1, 11, 7529],
   [0, 116235347711, 1, 3077919108133, 2123352013, 1, 23, 0],
   [43, 199, 1, 7, 109759, 1, 173569, 0],
   [7615661111, 713, 1, 1117, 1163, 1, 7, 13218172321],
   [11009047, 0, 1, 29507, 9791, 1, 1562907841, 278977657],
   [0, 383, 1, 767, 12941, 1, 0, 0],
   [70489, 0, 1, 21083, 22383521053, 1, 840817219, 313],
   [0, 7, 1, 0, 10019, 1, 11673058447, 19],
   [3163, 191, 1, 721, 1878461, 1, 11, 18121],
   [1150997, 0, 1, 2699, 0, 1, 43238735561, 0],
   [24857, 490561, 1, 54458633, 0, 1, 1199, 7],
   [112589, 17, 1, 611, 67, 1, 67538595857, 223679],
   [0, 59, 1, 0, 70493, 1, 3421, 34030738264466089],
   [204255999911, 7, 1, 716197, 50747, 1, 0, 0],
   [63167879, 730619, 1, 7, 7215527761, 1, 11, 22446511],
   [1071339629, 174943, 1, 29160773281, 66287498759, 1, 681289, 1316281],
   [4706971843, 150889, 1, 359, 265957, 1, 1012177325599, 844991],
   [29, 4657, 1, 5012267, 0, 1, 14647773079, 1069],
   [0, 31, 1, 10459, 59, 1, 6305721013009, 1150529],
   [988849, 1786944341716515023, 1, 382094073563, 0, 1, 2017, 0],
   [2598621188453, 173441, 1, 7, 299, 1, 11, 0],
   [660307, 14969, 1, 757, 37203931, 1, 321671, 110021],
   [641603561895076123, 7061421671, 1, 19, 17, 1, 11, 7],
   [2279, 599, 1, 187828026084647, 1475153021, 1, 80148583, 0],
   [22619, 4409, 1, 107, 6430981043, 1, 11, 14863],
   [0, 21387401, 1, 229, 0, 1, 139961, 118591141],
   [76147, 9542513371, 1, 25077703, 497081, 1, 8583016648679, 63487],
   [0, 2159, 1, 227713, 14986151, 1, 85780644850749401, 0],
   [810024913781153, 1755896609, 1, 2766032909, 18124801, 1, 12480589, 7],
   [599722609, 0, 1, 19331, 145028600556985665292807, 1, 1801, 31],
   [59, 1789, 1, 15273543149, 97841, 1, 781, 552727919],
   [0, 56119, 1, 0, 0, 1, 356833595113, 479],
   [40620170827, 47280809, 1, 7, 36683699, 1, 3099349, 0],
   [714723101, 31863164713, 1, 6016379, 12731981, 1, 8035490276527, 2351],
   [57617, 709, 1, 66323, 0, 1, 2254397519, 121289],
   [53881, 255137033, 1, 299, 58907, 1, 4457, 679361],
   [172091, 33265051, 1, 1109, 81895927, 1, 303001732759, 487],
   [2861, 181993, 1, 105337, 405947579, 1, 0, 1203031],
   [109, 0, 1, 768186174959, 1759823, 1, 167044889, 127],
   [1349, 431, 1, 0, 349, 1, 39877859119, 1319],
   [7133, 76394913559, 1, 11154007, 0, 1, 11, 161],
   [190397, 156017, 1, 5759, 0, 1, 330427106081, 87192071],
   [0, 0, 1, 11964583, 23, 1, 25421, 0],
   [17722030873564613, 212177, 1, 0, 6545681, 1, 5297, 29738616631],
   [43, 41201, 1, 888898898499941, 391079, 1, 5522099, 87823],
   [6119, 817001, 1, 8157971, 6522289, 1, 11709047, 0],
   [1303337, 19, 1, 63274171, 4001, 1, 319, 2329384030799],
   [2827900679, 79327, 1, 1677777495719, 23626723, 1, 31, 4081009],
   [0, 2534591, 1, 3896279, 0, 1, 12881, 9511],
   [53, 35970767, 1, 7187, 7697, 1, 167543, 0],
   [7254823, 20329, 1, 18137, 247, 1, 40799, 24227741207],
   [1031, 0, 1, 0, 0, 1, 1631, 20500574579],
   [27251, 2441, 1, 0, 152008111, 1, 28572181, 7],
   [6581, 211511, 1, 1417, 0, 1, 746393, 0],
   [0, 439, 1, 0, 17, 1, 1778915901961, 58049],
   [0, 1334543, 1, 0, 887, 1, 28245527, 61],
   [0, 181, 1, 894733, 13, 1, 1140578339989, 113],
   [40278906911, 12143, 1, 184722361, 0, 1, 22729, 0],
   [6349, 509, 1, 323, 31, 1, 11, 6159209],
   [0, 29007151, 1, 77379670903191527, 23854701473, 1, 0, 22626780061],
   [823, 6930724001, 1, 379531, 0, 1, 11, 839],
   [10716571, 187439, 1, 28220522825638777, 0, 1, 0, 1121],
   [53, 0, 1, 4303126807, 13, 1, 419089, 731561],
   [0, 3749918334948287, 1, 59, 0, 1, 5179414524952367, 721974959],
   [2569, 538669, 1, 0, 3013, 1, 48961, 7],
   [1187789, 113, 1, 2839657847, 4547, 1, 266065875913, 5237263501],
   [0, 131, 1, 0, 1157683538243, 1, 11, 0],
   [10559, 224623, 1, 8051, 4781633883721, 1, 23, 3121],
   [17, 0, 1, 7, 13186156221540289, 1, 11, 8458293089],
   [0, 680593, 1, 0, 99523, 1, 24119977, 46439],
   [7, 17341339, 1, 455311271, 399857, 1, 18601, 1895887],
   [0, 0, 1, 13, 447527, 1, 1290835937, 5191],
   [0, 269, 1, 1171237, 0, 1, 2142487171, 227177],
   [29, 7, 1, 5869, 24195461963, 1, 54553, 829789],
   [409985453, 66701, 1, 119, 877643, 1, 319, 31],
   [33641270933, 17, 1, 757, 434028223, 1, 4249, 24359],
   [19995163559, 265631, 1, 1957, 3947159, 1, 33451, 15449],
   [1685802337, 260081, 1, 1391, 67, 1, 155713, 0],
   [317, 899, 1, 5259577201, 0, 1, 132121, 46801],
   [1035800818579, 131047, 1, 23, 16094862671, 1, 0, 19],
   [1247691089776073, 33461, 1, 94927, 130819, 1, 452125592305244759, 127],
   [16603, 591287, 1, 253741, 199, 1, 34321, 40644949],
   [7, 511363549, 1, 91207, 34422221, 1, 1529, 255621623831],
   [643, 313, 1, 13, 596119, 1, 0, 0],
   [17, 0, 1, 1667, 0, 1, 11, 2522568151374890809],
   [4007, 4396626430063, 1, 0, 3889, 1, 22682315657, 726331],
   [43, 17939, 1, 945203, 10526893, 1, 11, 24239],
   [212957, 0, 1, 7304869499, 515720999, 1, 418106353, 144569],
   [6790808709713, 0, 1, 0, 10201511, 1, 209, 7],
   [26783, 0, 1, 13, 0, 1, 391, 31],
   [113, 0, 1, 615757, 157, 1, 11, 0],
   [571, 190514359, 1, 0, 259849, 1, 0, 0],
   [7258960400701, 216027269, 1, 1156081031, 81601, 1, 20801, 0],
   [19, 31, 1, 213192227, 26779, 1, 1841, 0],
   [79457, 8193929089781, 1, 19, 32213, 1, 11693969111, 119],
   [31459, 623593, 1, 407220888309833533, 10287367, 1, 30431, 0],
   [4931, 109, 1, 0, 11069, 1, 26050332781, 303292022087],
   [509, 146713, 1, 1163, 7840112361585671, 1, 35983, 327398102159],
   [0, 479, 1, 7, 13, 1, 11, 214463],
   [831769, 7529, 1, 0, 2081, 1, 2180182207, 127690738500229],
   [7509971, 9328031, 1, 11519, 5113, 1, 153779681, 45822038087],
   [1537, 199, 1, 299, 0, 1, 28279, 607125919],
   [46607819, 499, 1, 754729, 425826217, 1, 319, 206593],
   [0, 4589921, 1, 5999879, 10447, 1, 216349303, 5441],
   [1997, 179, 1, 7, 47347301807, 1, 3250951, 740787723202823],
   [6189263, 51179617, 1, 193, 114985711351681913279, 1, 6462595475119, 0],
   [10799509, 93874479561991, 1, 469489, 24124519, 1, 209, 161],
   [14491, 17, 1, 13, 659, 1, 389923098911, 499],
   [437453, 942059, 1, 302250544338133, 299483, 1, 11, 0],
   [109411, 985817, 1, 0, 63617, 1, 0, 191],
   [2335000932791, 951971, 1, 585358991, 871, 1, 1441, 5529233],
   [617443, 6519714797857, 1, 251941, 0, 1, 161, 2141],
   [88328023, 0, 1, 357985631, 43, 1, 1452869, 4669852005161],
   [601, 22651481, 1, 336011, 8309435171, 1, 1783, 262154155692641],
   [53, 38921, 1, 0, 1747, 1, 57761, 0],
   [293, 38297, 1, 11778971, 0, 1, 69889, 1159],
   [17, 0, 1, 7, 46994926927, 1, 15600487481381, 6246808991],
   [359, 47721127, 1, 22477415329379401, 163, 1, 8859596543, 2357981],
   [3419591, 19, 1, 29, 527, 1, 572581669451, 1057],
   [963643, 40648208066023, 1, 24349, 0, 1, 723031, 65919502949],
   [1977724031, 251, 1, 27259, 2647, 1, 161717373521, 0],
   [16173697, 7, 1, 1736010277, 63443, 1, 17, 0],
   [0, 3989, 1, 1243700773, 247, 1, 341, 15127351],
   [0, 527, 1, 23, 273727, 1, 34260583, 15559],
   [7, 151, 1, 0, 5351, 1, 209, 72121],
   [31996729, 647396797871273, 1, 2327, 0, 1, 86876701861127, 0],
   [141936731, 0, 1, 299209693, 5088977, 1, 71159, 17],
   [53, 7, 1, 1414507201, 39968239, 1, 670903, 29],
   [43, 59, 1, 7, 274987157497, 1, 230879, 23],
   [551, 1800559, 1, 17816403023, 0, 1, 117031332271, 0],
   [7, 71, 1, 937213, 23, 1, 6893909, 757897],
   [4393, 4980022412479, 1, 20761, 0, 1, 10922063, 171022559],
   [102871868443, 56832807259, 1, 4799, 9973, 1, 3033176311, 4513],
   [47, 6011403713, 1, 126311, 1333, 1, 1022327, 19],
   [61, 29, 1, 10031, 8239826543, 1, 140882731, 13609],
   [30470299, 19346982887, 1, 50341, 11751703, 1, 223153, 0],
   [608083, 19, 1, 34107823, 2400632093, 1, 11, 7],
   [0, 71056876682303, 1, 180113089, 0, 1, 527, 532849],
   [0, 31, 1, 17, 996133, 1, 33750299, 0],
   [0, 27617639, 1, 93349, 32479, 1, 495241, 2879],
   [139377848284603, 0, 1, 6405443471, 38295220684872307, 1, 38349091, 0],
   [11059, 0, 1, 227, 49043, 1, 2451005835607, 181],
   [70747243, 340100071, 1, 389, 0, 1, 297218691209, 119],
   [30669817, 457, 1, 8039996653, 67, 1, 0, 0],
   [16543, 0, 1, 2235203, 3712550197, 1, 3839, 0],
   [252221, 2485049, 1, 364058137019, 13789, 1, 109423, 0],
   [126671407, 1609, 1, 202452721541, 5305001, 1, 1969, 0],
   [103407937, 433, 1, 61, 14644771, 1, 7, 1635734119],
   [119, 0, 1, 33105581, 31, 1, 10681, 7],
   [534619, 337, 1, 50713, 0, 1, 0, 31],
   [0, 219799, 1, 258940888883, 17, 1, 44209, 55858513],
   [399887, 2457161, 1, 0, 0, 1, 97, 861061],
   [0, 631, 1, 15967, 299, 1, 3972991, 2053817],
   [59003257, 3937, 1, 131, 10504139, 1, 97408759, 0],
   [7217, 19, 1, 17, 43, 1, 156739, 679],
   [673, 144605927, 1, 13, 349, 1, 23, 29],
   [0, 0, 1, 267733489, 0, 1, 11, 89],
   [48143741, 215278073129, 1, 0, 0, 1, 366287, 10037431],
   [0, 38261, 1, 1638338401, 247, 1, 28391, 15623],
   [957289037, 8191, 1, 4463, 4651900527073, 1, 7, 9311],
   [7, 220559, 1, 0, 0, 1, 209, 7],
   [0, 593, 1, 16084367, 123386243, 1, 47, 46101109],
   [4243, 86159, 1, 1093, 7717669, 1, 121107783599, 1432503390431],
   [0, 629881, 1, 710137, 31, 1, 0, 12809],
   [7327, 89209, 1, 7, 72044300003, 1, 175549, 3937],
   [943874951, 71, 1, 979709053, 86077, 1, 5327, 569],
   [371, 4441, 1, 19, 2589521385953, 1, 8831009, 7],
   [5080905348325171, 0, 1, 8119311043646699, 24371, 1, 5257495410866969, 0],
   [186119, 12059, 1, 4905979807, 157, 1, 11, 13922617],
   [0, 7, 1, 0, 0, 1, 17, 68039],
   [2202437592261787, 53923343090727044990569, 1, 152379313035649, 69353538553, 1, 781, 0],
   [0, 66186117119, 1, 4079, 0, 1, 7, 0],
   [7, 116489, 1, 148411, 7654103, 1, 649, 161],
   [1009, 3420359, 1, 43271423, 346447, 1, 0, 109],
   [487, 0, 1, 29, 23, 1, 1529, 1330364825232089],
   [617177585082049559, 679, 1, 6227173, 768109, 1, 0, 61],
   [781259, 14333062769009, 1, 608465753, 3264174407, 1, 11, 33751],
   [0, 113, 1, 61022567, 569, 1, 161, 59],
   [2638741, 3121, 1, 69414481, 3204997, 1, 209, 441806281],
   [4413011442043, 93679, 1, 385801, 0, 1, 42163103, 31],
   [11509, 5569, 1, 0, 199, 1, 232297109, 12073],
   [1531, 3386033, 1, 0, 389927, 1, 11863, 8629],
   [16919213, 1759, 1, 4729781, 169062569, 1, 319879128019, 1471],
   [19, 1457, 1, 9752147714798081471, 5387, 1, 18697, 85931427766946911],
   [15001, 0, 1, 148674955901, 0, 1, 11, 7],
   [4496131, 774713, 1, 3432637, 0, 1, 5280920368369560023, 0],
   [27427, 9818131, 1, 3692383, 6037, 1, 57739, 0],
   [166631, 119, 1, 6355761767, 7561, 1, 19433, 1349],
   [4265885461, 19979, 1, 6629, 1391, 1, 11, 0],
   [331, 0, 1, 23, 0, 1, 41167, 72089],
   [4501, 551, 1, 83, 0, 1, 199331, 19873],
   [43, 676391, 1, 111553, 391823, 1, 0, 5945629],
   [8505968357, 6581, 1, 0, 4270278890467, 1, 11, 200639],
   [2069, 7, 1, 0, 31, 1, 2777, 3898669],
   [61, 534511, 1, 7, 1373228264941, 1, 11, 713],
   [439513, 127, 1, 16873, 9358939, 1, 36299293751, 184871],
   [73423, 5433749, 1, 0, 309557, 1, 458913251925125371, 3033098047],
   [23, 56737, 1, 82667, 1723, 1, 300607, 115711],
   [179, 12605809, 1, 0, 37158996389, 1, 5489, 0],
   [0, 1057, 1, 1619, 2857, 1, 4471591, 0],
   [3123111617929, 14129, 1, 7, 13, 1, 9460121, 89],
   [95795473, 5129, 1, 0, 0, 1, 90953055529, 0],
   [1640501569, 61, 1, 9367, 10771, 1, 979, 3199],
   [212298071, 50201, 1, 1470335087, 872411, 1, 151, 0],
   [371641, 109, 1, 0, 449, 1, 11, 273703],
   [588989, 3834271, 1, 0, 37428393271, 1, 71, 11549548981],
   [0, 107272079, 1, 7, 13793, 1, 1768403219, 104832454611154937],
   [3154919, 165799, 1, 165371, 233683, 1, 2131257404857, 0],
   [11168297, 88051111, 1, 277, 1132771, 1, 11, 7],
   [30104237, 8233, 1, 33527, 71027419781, 1, 15559200271, 43369],
   [0, 2969, 1, 757, 0, 1, 11, 0],
   [0, 7, 1, 23, 1370246777, 1, 0, 29],
   [731, 0, 1, 721, 27715129, 1, 14456493667121, 3219439],
   [4843, 1787119, 1, 0, 10382017, 1, 7, 3988564654819],
   [497, 5839, 1, 0, 17, 1, 2612291, 72583],
   [328273321, 13161241, 1, 13, 0, 1, 0, 0],
   [512467, 2749, 1, 5751323, 82818973, 1, 45221, 23],
   [983, 203582095297, 1, 40194241, 639004123, 1, 1425841, 0],
   [53, 37495231, 1, 115339224122381, 19999811, 1, 328786139, 15937],
   [1082449, 9775498689713, 1, 0, 1989929, 1, 111391, 0],
   [40864679149, 251, 1, 1641799447693, 1335313439, 1, 257422759561, 18977],
   [1123, 25121, 1, 7383961, 1237, 1, 205873, 0],
   [10587058178875909, 229, 1, 0, 0, 1, 1664494579, 1207],
   [0, 110267129, 1, 0, 31, 1, 0, 472795137229],
   [0, 0, 1, 7, 1937, 1, 2407223521769, 31],
   [732836549, 33756143, 1, 1019, 37451717801, 1, 7, 76306721],
   [1337, 19, 1, 35090527, 0, 1, 71960552059, 6204601879],
   [0, 0, 1, 22633, 7428204829, 1, 31, 45119],
   [6000273709, 31, 1, 0, 247337, 1, 6941, 4751],
   [0, 329, 1, 432227, 0, 1, 0, 0],
   [241, 150211, 1, 83140477, 4108683709, 1, 134285239, 433],
   [53, 181201, 1, 5998991, 8803, 1, 3143, 471049669],
   [7, 0, 1, 0, 0, 1, 209, 7],
   [43, 40169, 1, 2235623, 0, 1, 17, 122325769],
   [1686696301, 0, 1, 7327, 0, 1, 11, 0],
   [40609, 8449, 1, 3217, 591971, 1, 18871, 3599],
   [77657177366591, 909150149, 1, 749, 11516401, 1, 34309, 51959],
   [3079912369, 127, 1, 17202088439, 0, 1, 7, 0],
   [7, 4761119039, 1, 19, 1333, 1, 108981499, 2737],
   [0, 1419968569, 1, 401063, 233, 1, 30905297, 899],
   [4290539873869, 1471, 1, 93323, 8498293, 1, 102311, 38431],
   [698657502841, 7, 1, 47, 120803, 1, 116301313, 19],
   [0, 0, 1, 121933, 223847, 1, 1439156059, 1096008315285721],
   [0, 31, 1, 110749, 2957, 1, 439272239, 0],
   [6307, 1121, 1, 26003, 402653, 1, 38159, 125212409],
   [0, 23, 1, 13, 17497, 1, 20063, 811],
   [2038132937, 62089, 1, 103, 2669, 1, 979, 0],
   [389, 79062487, 1, 0, 0, 1, 18527, 251],
   [1087, 86629, 1, 20153, 7163, 1, 36203299, 127],
   [6887, 551713, 1, 0, 23668973, 1, 927132689, 179],
   [7, 363219247155301, 1, 2627231, 156881, 1, 209, 51470150767],
   [0, 27395449, 1, 4822259, 2447795871011, 1, 420461231, 0],
   [0, 839, 1, 23873, 547, 1, 11, 249499199],
   [2111, 7, 1, 229, 17468291579281, 1, 47, 0],
   [174446441957, 4077691, 1, 120298423, 95017, 1, 116479, 12825599],
   [617031953183, 0, 1, 123017379721, 99428831, 1, 7, 0],
   [7, 0, 1, 27266592637, 0, 1, 11, 8351],
   [13262238601, 0, 1, 545191839776077, 112152401, 1, 86831, 1938229],
   [2339, 31, 1, 38309, 7603, 1, 6589, 0],
   [0, 1949479, 1, 97, 81286791009929, 1, 0, 291061],
   [4097, 401, 1, 7, 34021, 1, 3839, 16721],
   [30610003, 31951, 1, 0, 167, 1, 7, 78689956139],
   [83387591, 1159, 1, 1911102443, 391, 1, 11, 7],
   [7199, 263, 1, 13, 1481, 1, 41399233657, 4639969],
   [0, 500471, 1, 748327051, 709, 1, 11, 2287],
   [4007873461223, 2177, 1, 0, 0, 1, 281129, 0],
   [0, 0, 1, 2953699, 333837649068694511, 1, 1529, 281959],
   [0, 391, 1, 61, 0, 1, 125503, 14047339],
   [7, 824861, 1, 997, 532220803, 1, 532741, 1057],
   [29, 0, 1, 1417, 0, 1, 0, 8672591],
   [9844408627, 153420989, 1, 458209, 653197103557181, 1, 19800649, 5138233],
   [47, 131047, 1, 0, 2806786089631, 1, 569, 4441],
   [445261, 261451, 1, 656147092531, 511823, 1, 318234499, 0],
   [11381, 13609, 1, 0, 303353, 1, 34829081, 0],
   [469, 4379, 1, 6061012939, 2003, 1, 11, 76053399280663],
   [43, 47, 1, 45851, 81941, 1, 501022505486698361713, 229],
   [241702073, 659, 1, 9803, 29, 1, 1723721791, 0],
   [189152932349, 7, 1, 123513474817, 768611, 1, 607, 5909],
   [135257, 0, 1, 7, 63462139, 1, 268178364509, 0],
   [0, 19399631, 1, 661, 10283210177, 1, 7, 761],
   [1603, 119909, 1, 5572403, 1356349, 1, 11, 247057680289],
   [601747, 0, 1, 13, 51551, 1, 17, 663701],
   [1613, 179, 1, 17, 26209, 1, 11, 37007],
   [10441, 367591, 1, 1837799, 52483, 1, 233, 76032251],
   [43807, 0, 1, 7, 5681, 1, 289052731, 18631],
   [4853, 0, 1, 3371, 0, 1, 1643047, 0],
   [5294795403806943272357, 0, 1, 11861, 557640439, 1, 209, 267633023],
   [193, 0, 1, 611, 130811, 1, 32988741047, 5221075081],
   [0, 31, 1, 72875334943, 0, 1, 2689274929, 4183],
   [3433, 107829911, 1, 69229, 0, 1, 1449385481, 269],
   [241, 11161, 1, 51152222569, 13, 1, 979, 254374588151],
   [7566108427, 56873, 1, 71617764707, 0, 1, 5257, 0],
   [119, 0, 1, 19, 433, 1, 1033769, 497],
   [16423151, 191, 1, 2171, 1880617, 1, 0, 59],
   [77167, 273479279, 1, 4916631943, 176443, 1, 171809, 199],
   [149, 65044528031, 1, 80653, 804619, 1, 115393, 33611],
   [35960001267191, 0, 1, 19031383, 12387479, 1, 10021, 0],
   [18647, 413434313, 1, 193, 11711789, 1, 119, 4850348849],
   [2318160858643, 19, 1, 5551856209, 16624966843, 1, 319, 7],
   [152591, 3383, 1, 299, 153763, 1, 40561, 5921],
   [274613, 165779, 1, 2789, 52055312941, 1, 123761, 95210016233],
   [0, 1631, 1, 412514910443, 43, 1, 14207, 5041579],
   [105173, 1711, 1, 1799, 86718983, 1, 341, 17],
   [0, 31, 1, 179, 645611, 1, 7, 2381],
   [676976923, 0, 1, 234373, 24331, 1, 209, 161],
   [0, 6319, 1, 33709, 172517327, 1, 0, 271429],
   [0, 0, 1, 0, 16517874787, 1, 11, 1303],
   [16422437, 7, 1, 2763071637553, 6489031, 1, 0, 709],
   [82909, 4861, 1, 7, 89007256421317, 1, 3949, 0],
   [974147387299, 257, 1, 1872660337393, 1605746743, 1, 161, 157047929]]

def exceptional (k c : ℕ) : Bool :=
  (k == 700 && c == 3) || (k == 785 && c == 4)

noncomputable def row (k : ℕ) : Bool :=
  let w := factors.getD (k - 601) []
  [3, 4, 6, 7, 9, 10].all fun c =>
    exceptional k c || compOK ((c * 10^k - 2) / 2) (w.getD (c-3) 0) (5*c) (k-1)

theorem row_mem {l k : ℕ} (h : (List.range' l 6).all row = true)
    (lo : l ≤ k) (hi : k < l + 6) : row k = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨k - l, by omega, by omega⟩


-- Separate proof fields keep the independent checks small when Lean
-- processes many decimal intervals and certificate links in a single file.
structure Checked (P : Prop) : Type where
  proof : P

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_601 : Checked ((List.range' 601 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_607 : Checked ((List.range' 607 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_613 : Checked ((List.range' 613 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_619 : Checked ((List.range' 619 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_625 : Checked ((List.range' 625 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_631 : Checked ((List.range' 631 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_637 : Checked ((List.range' 637 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_643 : Checked ((List.range' 643 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_649 : Checked ((List.range' 649 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_655 : Checked ((List.range' 655 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_661 : Checked ((List.range' 661 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_667 : Checked ((List.range' 667 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_673 : Checked ((List.range' 673 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_679 : Checked ((List.range' 679 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_685 : Checked ((List.range' 685 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_691 : Checked ((List.range' 691 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_697 : Checked ((List.range' 697 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_703 : Checked ((List.range' 703 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_709 : Checked ((List.range' 709 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_715 : Checked ((List.range' 715 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_721 : Checked ((List.range' 721 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_727 : Checked ((List.range' 727 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_733 : Checked ((List.range' 733 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_739 : Checked ((List.range' 739 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_745 : Checked ((List.range' 745 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_751 : Checked ((List.range' 751 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_757 : Checked ((List.range' 757 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_763 : Checked ((List.range' 763 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_769 : Checked ((List.range' 769 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_775 : Checked ((List.range' 775 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_781 : Checked ((List.range' 781 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_787 : Checked ((List.range' 787 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_793 : Checked ((List.range' 793 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_799 : Checked ((List.range' 799 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_805 : Checked ((List.range' 805 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_811 : Checked ((List.range' 811 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_817 : Checked ((List.range' 817 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_823 : Checked ((List.range' 823 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_829 : Checked ((List.range' 829 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_835 : Checked ((List.range' 835 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_841 : Checked ((List.range' 841 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_847 : Checked ((List.range' 847 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_853 : Checked ((List.range' 853 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_859 : Checked ((List.range' 859 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_865 : Checked ((List.range' 865 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_871 : Checked ((List.range' 871 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_877 : Checked ((List.range' 877 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_883 : Checked ((List.range' 883 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_889 : Checked ((List.range' 889 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_895 : Checked ((List.range' 895 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_901 : Checked ((List.range' 901 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_907 : Checked ((List.range' 907 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_913 : Checked ((List.range' 913 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_919 : Checked ((List.range' 919 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_925 : Checked ((List.range' 925 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_931 : Checked ((List.range' 931 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_937 : Checked ((List.range' 937 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_943 : Checked ((List.range' 943 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_949 : Checked ((List.range' 949 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_955 : Checked ((List.range' 955 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_961 : Checked ((List.range' 961 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_967 : Checked ((List.range' 967 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_973 : Checked ((List.range' 973 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_979 : Checked ((List.range' 979 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_985 : Checked ((List.range' 985 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_991 : Checked ((List.range' 991 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_997 : Checked ((List.range' 997 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1003 : Checked ((List.range' 1003 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1009 : Checked ((List.range' 1009 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1015 : Checked ((List.range' 1015 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1021 : Checked ((List.range' 1021 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1027 : Checked ((List.range' 1027 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1033 : Checked ((List.range' 1033 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1039 : Checked ((List.range' 1039 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1045 : Checked ((List.range' 1045 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1051 : Checked ((List.range' 1051 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1057 : Checked ((List.range' 1057 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1063 : Checked ((List.range' 1063 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1069 : Checked ((List.range' 1069 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1075 : Checked ((List.range' 1075 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1081 : Checked ((List.range' 1081 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1087 : Checked ((List.range' 1087 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1093 : Checked ((List.range' 1093 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1099 : Checked ((List.range' 1099 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1105 : Checked ((List.range' 1105 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1111 : Checked ((List.range' 1111 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1117 : Checked ((List.range' 1117 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1123 : Checked ((List.range' 1123 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1129 : Checked ((List.range' 1129 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1135 : Checked ((List.range' 1135 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1141 : Checked ((List.range' 1141 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1147 : Checked ((List.range' 1147 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1153 : Checked ((List.range' 1153 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1159 : Checked ((List.range' 1159 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1165 : Checked ((List.range' 1165 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1171 : Checked ((List.range' 1171 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1177 : Checked ((List.range' 1177 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1183 : Checked ((List.range' 1183 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1189 : Checked ((List.range' 1189 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def row_1195 : Checked ((List.range' 1195 6).all row = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
theorem table (k : ℕ) (lo : 601 ≤ k) (hi : k < 1201) : row k = true := by
  rcases lt_or_ge k 901 with h901 | h901
  · rcases lt_or_ge k 751 with h751 | h751
    · rcases lt_or_ge k 673 with h673 | h673
      · rcases lt_or_ge k 637 with h637 | h637
        · rcases lt_or_ge k 619 with h619 | h619
          · rcases lt_or_ge k 607 with h607 | h607
            · exact row_mem row_601.proof lo h607
            · rcases lt_or_ge k 613 with h613 | h613
              · exact row_mem row_607.proof h607 h613
              · exact row_mem row_613.proof h613 h619
          · rcases lt_or_ge k 625 with h625 | h625
            · exact row_mem row_619.proof h619 h625
            · rcases lt_or_ge k 631 with h631 | h631
              · exact row_mem row_625.proof h625 h631
              · exact row_mem row_631.proof h631 h637
        · rcases lt_or_ge k 655 with h655 | h655
          · rcases lt_or_ge k 643 with h643 | h643
            · exact row_mem row_637.proof h637 h643
            · rcases lt_or_ge k 649 with h649 | h649
              · exact row_mem row_643.proof h643 h649
              · exact row_mem row_649.proof h649 h655
          · rcases lt_or_ge k 661 with h661 | h661
            · exact row_mem row_655.proof h655 h661
            · rcases lt_or_ge k 667 with h667 | h667
              · exact row_mem row_661.proof h661 h667
              · exact row_mem row_667.proof h667 h673
      · rcases lt_or_ge k 709 with h709 | h709
        · rcases lt_or_ge k 691 with h691 | h691
          · rcases lt_or_ge k 679 with h679 | h679
            · exact row_mem row_673.proof h673 h679
            · rcases lt_or_ge k 685 with h685 | h685
              · exact row_mem row_679.proof h679 h685
              · exact row_mem row_685.proof h685 h691
          · rcases lt_or_ge k 697 with h697 | h697
            · exact row_mem row_691.proof h691 h697
            · rcases lt_or_ge k 703 with h703 | h703
              · exact row_mem row_697.proof h697 h703
              · exact row_mem row_703.proof h703 h709
        · rcases lt_or_ge k 727 with h727 | h727
          · rcases lt_or_ge k 715 with h715 | h715
            · exact row_mem row_709.proof h709 h715
            · rcases lt_or_ge k 721 with h721 | h721
              · exact row_mem row_715.proof h715 h721
              · exact row_mem row_721.proof h721 h727
          · rcases lt_or_ge k 739 with h739 | h739
            · rcases lt_or_ge k 733 with h733 | h733
              · exact row_mem row_727.proof h727 h733
              · exact row_mem row_733.proof h733 h739
            · rcases lt_or_ge k 745 with h745 | h745
              · exact row_mem row_739.proof h739 h745
              · exact row_mem row_745.proof h745 h751
    · rcases lt_or_ge k 823 with h823 | h823
      · rcases lt_or_ge k 787 with h787 | h787
        · rcases lt_or_ge k 769 with h769 | h769
          · rcases lt_or_ge k 757 with h757 | h757
            · exact row_mem row_751.proof h751 h757
            · rcases lt_or_ge k 763 with h763 | h763
              · exact row_mem row_757.proof h757 h763
              · exact row_mem row_763.proof h763 h769
          · rcases lt_or_ge k 775 with h775 | h775
            · exact row_mem row_769.proof h769 h775
            · rcases lt_or_ge k 781 with h781 | h781
              · exact row_mem row_775.proof h775 h781
              · exact row_mem row_781.proof h781 h787
        · rcases lt_or_ge k 805 with h805 | h805
          · rcases lt_or_ge k 793 with h793 | h793
            · exact row_mem row_787.proof h787 h793
            · rcases lt_or_ge k 799 with h799 | h799
              · exact row_mem row_793.proof h793 h799
              · exact row_mem row_799.proof h799 h805
          · rcases lt_or_ge k 811 with h811 | h811
            · exact row_mem row_805.proof h805 h811
            · rcases lt_or_ge k 817 with h817 | h817
              · exact row_mem row_811.proof h811 h817
              · exact row_mem row_817.proof h817 h823
      · rcases lt_or_ge k 859 with h859 | h859
        · rcases lt_or_ge k 841 with h841 | h841
          · rcases lt_or_ge k 829 with h829 | h829
            · exact row_mem row_823.proof h823 h829
            · rcases lt_or_ge k 835 with h835 | h835
              · exact row_mem row_829.proof h829 h835
              · exact row_mem row_835.proof h835 h841
          · rcases lt_or_ge k 847 with h847 | h847
            · exact row_mem row_841.proof h841 h847
            · rcases lt_or_ge k 853 with h853 | h853
              · exact row_mem row_847.proof h847 h853
              · exact row_mem row_853.proof h853 h859
        · rcases lt_or_ge k 877 with h877 | h877
          · rcases lt_or_ge k 865 with h865 | h865
            · exact row_mem row_859.proof h859 h865
            · rcases lt_or_ge k 871 with h871 | h871
              · exact row_mem row_865.proof h865 h871
              · exact row_mem row_871.proof h871 h877
          · rcases lt_or_ge k 889 with h889 | h889
            · rcases lt_or_ge k 883 with h883 | h883
              · exact row_mem row_877.proof h877 h883
              · exact row_mem row_883.proof h883 h889
            · rcases lt_or_ge k 895 with h895 | h895
              · exact row_mem row_889.proof h889 h895
              · exact row_mem row_895.proof h895 h901
  · rcases lt_or_ge k 1051 with h1051 | h1051
    · rcases lt_or_ge k 973 with h973 | h973
      · rcases lt_or_ge k 937 with h937 | h937
        · rcases lt_or_ge k 919 with h919 | h919
          · rcases lt_or_ge k 907 with h907 | h907
            · exact row_mem row_901.proof h901 h907
            · rcases lt_or_ge k 913 with h913 | h913
              · exact row_mem row_907.proof h907 h913
              · exact row_mem row_913.proof h913 h919
          · rcases lt_or_ge k 925 with h925 | h925
            · exact row_mem row_919.proof h919 h925
            · rcases lt_or_ge k 931 with h931 | h931
              · exact row_mem row_925.proof h925 h931
              · exact row_mem row_931.proof h931 h937
        · rcases lt_or_ge k 955 with h955 | h955
          · rcases lt_or_ge k 943 with h943 | h943
            · exact row_mem row_937.proof h937 h943
            · rcases lt_or_ge k 949 with h949 | h949
              · exact row_mem row_943.proof h943 h949
              · exact row_mem row_949.proof h949 h955
          · rcases lt_or_ge k 961 with h961 | h961
            · exact row_mem row_955.proof h955 h961
            · rcases lt_or_ge k 967 with h967 | h967
              · exact row_mem row_961.proof h961 h967
              · exact row_mem row_967.proof h967 h973
      · rcases lt_or_ge k 1009 with h1009 | h1009
        · rcases lt_or_ge k 991 with h991 | h991
          · rcases lt_or_ge k 979 with h979 | h979
            · exact row_mem row_973.proof h973 h979
            · rcases lt_or_ge k 985 with h985 | h985
              · exact row_mem row_979.proof h979 h985
              · exact row_mem row_985.proof h985 h991
          · rcases lt_or_ge k 997 with h997 | h997
            · exact row_mem row_991.proof h991 h997
            · rcases lt_or_ge k 1003 with h1003 | h1003
              · exact row_mem row_997.proof h997 h1003
              · exact row_mem row_1003.proof h1003 h1009
        · rcases lt_or_ge k 1027 with h1027 | h1027
          · rcases lt_or_ge k 1015 with h1015 | h1015
            · exact row_mem row_1009.proof h1009 h1015
            · rcases lt_or_ge k 1021 with h1021 | h1021
              · exact row_mem row_1015.proof h1015 h1021
              · exact row_mem row_1021.proof h1021 h1027
          · rcases lt_or_ge k 1039 with h1039 | h1039
            · rcases lt_or_ge k 1033 with h1033 | h1033
              · exact row_mem row_1027.proof h1027 h1033
              · exact row_mem row_1033.proof h1033 h1039
            · rcases lt_or_ge k 1045 with h1045 | h1045
              · exact row_mem row_1039.proof h1039 h1045
              · exact row_mem row_1045.proof h1045 h1051
    · rcases lt_or_ge k 1123 with h1123 | h1123
      · rcases lt_or_ge k 1087 with h1087 | h1087
        · rcases lt_or_ge k 1069 with h1069 | h1069
          · rcases lt_or_ge k 1057 with h1057 | h1057
            · exact row_mem row_1051.proof h1051 h1057
            · rcases lt_or_ge k 1063 with h1063 | h1063
              · exact row_mem row_1057.proof h1057 h1063
              · exact row_mem row_1063.proof h1063 h1069
          · rcases lt_or_ge k 1075 with h1075 | h1075
            · exact row_mem row_1069.proof h1069 h1075
            · rcases lt_or_ge k 1081 with h1081 | h1081
              · exact row_mem row_1075.proof h1075 h1081
              · exact row_mem row_1081.proof h1081 h1087
        · rcases lt_or_ge k 1105 with h1105 | h1105
          · rcases lt_or_ge k 1093 with h1093 | h1093
            · exact row_mem row_1087.proof h1087 h1093
            · rcases lt_or_ge k 1099 with h1099 | h1099
              · exact row_mem row_1093.proof h1093 h1099
              · exact row_mem row_1099.proof h1099 h1105
          · rcases lt_or_ge k 1111 with h1111 | h1111
            · exact row_mem row_1105.proof h1105 h1111
            · rcases lt_or_ge k 1117 with h1117 | h1117
              · exact row_mem row_1111.proof h1111 h1117
              · exact row_mem row_1117.proof h1117 h1123
      · rcases lt_or_ge k 1159 with h1159 | h1159
        · rcases lt_or_ge k 1141 with h1141 | h1141
          · rcases lt_or_ge k 1129 with h1129 | h1129
            · exact row_mem row_1123.proof h1123 h1129
            · rcases lt_or_ge k 1135 with h1135 | h1135
              · exact row_mem row_1129.proof h1129 h1135
              · exact row_mem row_1135.proof h1135 h1141
          · rcases lt_or_ge k 1147 with h1147 | h1147
            · exact row_mem row_1141.proof h1141 h1147
            · rcases lt_or_ge k 1153 with h1153 | h1153
              · exact row_mem row_1147.proof h1147 h1153
              · exact row_mem row_1153.proof h1153 h1159
        · rcases lt_or_ge k 1177 with h1177 | h1177
          · rcases lt_or_ge k 1165 with h1165 | h1165
            · exact row_mem row_1159.proof h1159 h1165
            · rcases lt_or_ge k 1171 with h1171 | h1171
              · exact row_mem row_1165.proof h1165 h1171
              · exact row_mem row_1171.proof h1171 h1177
          · rcases lt_or_ge k 1189 with h1189 | h1189
            · rcases lt_or_ge k 1183 with h1183 | h1183
              · exact row_mem row_1177.proof h1177 h1183
              · exact row_mem row_1183.proof h1183 h1189
            · rcases lt_or_ge k 1195 with h1195 | h1195
              · exact row_mem row_1189.proof h1189 h1195
              · exact row_mem row_1195.proof h1195 hi

theorem classify (k c : ℕ) (lo : 600 < k) (hi : k ≤ 1200)
    (cl : 3 ≤ c) (cu : c ≤ 10) (ex : ¬(c = 5 ∨ c = 8))
    (hp : ((c * 10^k - 2) / 2).Prime) :
    (k = 700 ∧ c = 3) ∨ (k = 785 ∧ c = 4) := by
  have hr := table k lo (Nat.lt_succ_of_le hi)
  simp only [row, List.all_eq_true, Bool.or_eq_true] at hr
  have hcm : c ∈ [3, 4, 6, 7, 9, 10] := by simp only [List.mem_cons, List.not_mem_nil]; omega
  rcases hr c hcm with he | h
  · simpa only [exceptional, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using he
  · refine False.elim (comp_sound _ _ _ _ h ?_ hp)
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ, ← Nat.mul_assoc]
      have hpos : 0 < c * 10^k := by positivity
      rw [Nat.mul_assoc 5 c]
      omega

open ArithmeticFunction in
theorem twoFactors {s p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s = p * q) : cardFactors s = 2 := by
  rw [hs, cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]

end DecInterval.OnePosition

namespace DecInterval.DigitCertificates

open DecInterval.SemiprimeCert

theorem terminalPrime (p : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : seqOK rows [] = true) (hp : (rows.map Prod.fst).contains p = true) : p.Prime := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  exact seq_sound rows [] h (by simp) entry he

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
theorem p3_0 : Nat.Prime 168547658646164659 :=
  terminalPrime _ [(76655981, 2, [(2, 2), (5, 1), (1123, 1), (3413, 1)]), (407043259111, 3, [(2, 1), (3, 2), (5, 1), (59, 1), (76655981, 1)]), (168547658646164659, 3, [(2, 1), (3, 1), (7, 1), (9859, 1), (407043259111, 1)])]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_4 : DecInterval.OnePosition.Checked (Nat.Prime 1265745274387128916979886033410295035146101642487252867257419) := ⟨
  DecInterval.MO239499.ladder_sound p3_0 _
    [(1651651615802715731947084533487, 0, 571059828918074974658487756523),
   (275044361749515096128373192208147002506226047197, 0, 158700639691170351667680776405746671407211252182),
   (6392652900945095540302454714204244032842888415700812696449, 0, 2953131592844434683761381428561170003417510700699494584106),
   (1265745274387128916979886033410295035146101642487252867257419, 82034437186132720946512407518918603930976583199316873501330, 502226577582894593103920369163011046904502508125260837105688)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_8 : DecInterval.OnePosition.Checked (Nat.Prime 107573099985999434660821801958625233977163652147433133004947342397858282795902093) := ⟨
  DecInterval.MO239499.ladder_sound p3_4.proof _
    [(170875612042262403792284614510386872299552337669734639814426543, 132205016820401866176321002853872223327867854760581662526180558, 69243965348562881067801003651287917580086755549395039477526309),
   (168312477861628467735400345292730325906118519404117753823219606207, 124814942436179284114983522422069074672074298877654587815622915151, 6571009540661822798026282930459232061784527142401302201212553439),
   (6835680243121270550983148119630503525268034292693015532093497719029045489943, 452564454512516800151173698529929690802621920649035148885841070807768197284, 6615620568433124607938595453454350662822756588109925781063936973589723501024),
   (107573099985999434660821801958625233977163652147433133004947342397858282795902093, 76831527757369679173560252011811687419540843836744073608955308580483622079155505, 18406437684145977811956615607707144126490520583741842821520414818253696058989063)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_12 : DecInterval.OnePosition.Checked (Nat.Prime 10631422366865004706757054474174066246359191947198772533813453866138113570033629677725969446235549753951143893913981628571) := ⟨
  DecInterval.MO239499.ladder_sound p3_8.proof _
    [(450879632246218324449240623471540674561970252673946416040926385933922915932010109637447, 333388352300216739692620833017846384469770496526106597189093578881586028212980728610134, 28020978241953885792776063702946844750586679075128353965686658484045865402406954682755),
   (174391946157219212568176110013592019885891893606322245391503279131449675448242668372978629031732819421, 0, 72742104545693699788550471341551639551695100880180733139879953192278329939494869967001268286303442484),
   (5005377762177497507889385345656340040658753270809214940590136288913115870776276166078507296501660758701188774186935477, 0, 3350283775036210507463488028032557814755553716498434232776405594835273341263977421647615020028340782308754004546036722),
   (10631422366865004706757054474174066246359191947198772533813453866138113570033629677725969446235549753951143893913981628571, 6888629704548502249066877030512727753433335678710837420013875179351624763467220956058005589378449641786893815093556833837, 3223638425986594658360454953856533097924901639652187425095910251476031933698541728174188983901436008539557457901742573337)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_16 : DecInterval.OnePosition.Checked (Nat.Prime 16295908180312537701213644175615040798604279951628472590118695464531564802346081373004749986787093695513885917904027813367474398641529665810562003021) := ⟨
  DecInterval.MO239499.ladder_sound p3_12.proof _
    [(3026904156337236085074921250505520923199664616862804124419629889500331993223599530274176138998216258962497988142874813631232207, 0, 1134492687772163874629757826534496885427367257523455111457630657684121344926272560330756891597867065465065075183093503762591253),
   (62605177163436514584648684256529392241092805701764009464587633978970348896025073677034475871293285254709368635142123124168781528413207, 0, 32812114725984408920286474571911058069130566913170727192116889788355984698587459203855927522276520694000403207765774848237777398377438),
   (4934905928677409202553241980010441854211191891769560334870108360355416011800342763657622936125313272605302100120059360529819775658302541385767, 2966291823860064302373214832799627680147654280581384351505596700762033405864974817455834628690067608536572715447320615055411029796882946527405, 615870103338245899320321300034770079998127265941896440903601727766425551750549700050291888805963781646691543781100213326315106062102744486092),
   (16295908180312537701213644175615040798604279951628472590118695464531564802346081373004749986787093695513885917904027813367474398641529665810562003021, 9561900389851423388370440161824427220467401204707880377918816201706290877474007845634450532487353435006273813371892544287475984895190421114168233767, 6636630758786361984904618811361344480270789672012399505816552335083374961697140728682594450024008823072363538083925098932647061901042124659190921514)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_20 : DecInterval.OnePosition.Checked (Nat.Prime 542572294332077944334401086585137068882817566031834089639099787037267938177999963653965242761884683530887365551780255185811558057791405599157003798341585516926789) := ⟨
  DecInterval.MO239499.ladder_sound p3_16.proof _
    [(43461187116893538049136789016365313809877614630993136397846560803905683327855397498456574702691005008583101909984256371011982720836029673774006053882557, 0, 16503371389320124294186082402807819062717612125141019434685668633393299162212385349199607202875107974907623379986285094738129255162617882886652977106519),
   (12690666638132913110347942392778671632484263472249995828171195754740459531733980792452031573910932040013924346801887809367964878893204372185313081696467869, 2423384136316321381480638596707090895334077914790489366986709483654145209767118714508598280325366573616105441477106065389682323905023276599763417890130363, 10679408811557725455835867373307571189345946045646488068538955255312325721261375308128083512009037993193203379683321708517635495904724767795652789700696384),
   (4264063990412658805076908643973633668514712526675998598265521773592794402662621623336521343262846630276592781222599415643990542949782411192150062642388229529, 0, 1585113578819118700066977985505647636032852946779713890707385269890292492047398097413323033506263069509708924219039778774014477361993123929206194446148296124),
   (542572294332077944334401086585137068882817566031834089639099787037267938177999963653965242761884683530887365551780255185811558057791405599157003798341585516926789, 0, 261846280870258505800992530083200125617506924636340374163860901496131541675936626996049344432016272089098672409439421664658037980278426733641475008827942083983600)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_24 : DecInterval.OnePosition.Checked (Nat.Prime 1039436076519559103888791185269325078206227414771734297386825562114962646877263854054460854247325706475578795831374148818810552431650821265848124668135142882679565113915479359074193353143340548449398751) := ⟨
  DecInterval.MO239499.ladder_sound p3_20.proof _
    [(156862057141719560673845103680428815587287465244577931731044542790767628946560999664461694781945715461516885559345396174474256817739610104430659712570936411525532706937365462453, 93743978191551857890611063367021268326592619476258898232859669460481482487941436126067728076502639922437292859626809786866446647044768473207579082807946380461400623642216091520, 6815108379491927755929416470889645973791244892160318013689242188789326252328465797302835004583231093729789585689126453446729579883604876575573630064992025504771673666251314750),
   (65920951684657183750639161339341125948767285085214511861660385763209226783709172112225608480311317828153048543931348693622529466629409366376996190716305129372011823867580612109489375922797, 7043647650637999354041206106578111962516053462169701315158070733567795680755554734228425953634353548875534483117206473841813897496503251672629559959423857257022577235581644245069344390128, 52965488708091013228477807769669642132309574771917849792749124333932681611473981180344634457202032243477624737308675942390993777815433579046320679151745238476549800178966654942896037037037),
   (131841903369314367501278322678682251897534570170429023723320771526418453567418344224451216960645226392538533560813877989913679964241387326493858513915545885653656957338163748675515531685221, 59092167721729967867825218211377722097925933935004067026643109938445832031534359441796297413104122528115009743845269539900644278817756574738532107550069989478797738130486632543262752229410, 126829680538139058463169300129809267003901421397279788848987803217928564645218869681294480626252834104820086710978615675123894429115088172968238475892540800191258239539516849810334160708035),
   (1039436076519559103888791185269325078206227414771734297386825562114962646877263854054460854247325706475578795831374148818810552431650821265848124668135142882679565113915479359074193353143340548449398751, 598628620991949080323904266703733732355357147266165052768658767850092952553840224362105470720412922801543068123112523252520558734189660193420196619591553109157741480074104690465327353166512989083128611, 998164776135964877055769841090735779746101247031797849949448667465633967066383655326740614468126451289443147427918649338413568556548408157143454183718575827501997085479280869152260106184448523791474002)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_28 : DecInterval.OnePosition.Checked (Nat.Prime 11404802027713554381031048869145252085825643495584812719444258227753062793265514480881132347527043540676909591412902874056849790991086249319771281791567460486762646880883371586919925317046377162294415906503292417121343230997703217) := ⟨
  DecInterval.MO239499.ladder_sound p3_24.proof _
    [(506205369265025283593841307226161313086432750993834602827384048749986809029227496924522436018447619054117067572265005809341542616465731132675967598066922645966016048311778853812410391560963467616736004737, 0, 180612208915301828909266215691589410466136906555272225218591279889958283113162959827644097236257560978953096641055068216037716301709189823841138803229000405595351940009674953781808619366269671218770315935),
   (2236119370567778635321583845964669031125136780693564553060969690757043511058172794243101777382579537114015427513215325304044702896873075708753074390292644339727713596703437369049994913839833317876135974884938573752221, 1106220166401819786730836535000365488415688778660899961874256993932483311558556108742286923432299806766853572631973978257147714497283577870687435676064781677450741351150671250924448520544966719269041406250989021797820, 171326940997701685782773940761374814830269958982797563717898621495574771564223469640859077418185350158686773185316971741887562574935459652667652392247050636936424964173824581562319953678982365129118784879918446869),
   (6853847372424011046292697637707483224654833831481257643896789800332369467106679375529526651158079050887565860224096633748095812819096822682228692311489394937197554404039185080998970908380424535357158961170741883980349047274869, 2716723397225292265421610358937108354615292718092823456378254692166807722593841495238422010859944955003571857988275750674772519671183774565356524456709120806391274992718263824602307552852172422049330694224679801244222337932112, 6639851924457328478254616200449720266862165607925623289662705416639176796785070658815672748155019945591600789247145970862130329075740908534981941516809125193341536881782896702912333623544503140532243568649719893012485877106713),
   (11404802027713554381031048869145252085825643495584812719444258227753062793265514480881132347527043540676909591412902874056849790991086249319771281791567460486762646880883371586919925317046377162294415906503292417121343230997703217, 1378950464342809079400014935229955070956235782265207733603734214124999829490869590954848952591875574885892469719773584722515666192179932463880201476827327995743359389328472932430551805782852411236789780799023839343290913791783548, 6972763304136332410399053025637869693554940818683343227215765427439749127589156219405231888387321265331261211124178243270209771401097983715839114800700627164448152108796579186170240361145793066711896803736858942558826814371327099)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_32 : DecInterval.OnePosition.Checked (Nat.Prime 3468369316903466309044757624889190188634358810628502356789795454744061347240872780006512551354986973336360262062905206402344437040170982630162528470598058392415706867910645549791272924527940445451640246557085058815607116118916185596673628159446863668337) := ⟨
  DecInterval.MO239499.ladder_sound p3_28.proof _
    [(33990598248148812351919793304427649830544688058797081793526400559797762275541500986470585701393259919588485100416821827631368403942859079542131790953152594116616905323561042668829912626299642095216131855077459136453005492934416871094327, 3206466958450256477245441569317457402695041959710647284915155183897270492233653329063439841147691316214532180708970155180225797327491567300777868052313543574707907534147964134094899130828377073668228714836351739104506775272899920207417, 31222588272549616595917159607178793182504033809344275403386337105445752916879134671261219317731858984711216542679839265659676682179530632672927501896633086967454641350482910800931756586842017572369929316884841859095327781607156438761186),
   (305915384233339311167278139739848848474902192529173736141737605038179860479873508878235271312539339276296365903751396426955393188488651042627035347648861471152578183282429730990271654324295664803410075511168983982999659399735470450608417, 66123090745766389348396447467753648738497496572047459655590818714492259866159908863295618107297967867208249439316710950820879149832884686095665732789124439109907606749902890802150952767893290024936758821424902965293006488531431370713555, 143253399336729883340254623765481096186887295240634052741663611101275972844532908814153841499517500020309316485451595183759454033986630110200633156558017181602034273480749087467600813868273325711248958403614042602556820820314073262462208),
   (436053472077378213357399751683327909056368972922869293033668022975114577224147948202981210881944552845909009562849535630166512168192079098535373370646996933888159423682902265579027334964557478462961959534808355516431427395117450953708176131195468929, 211522496888438408043453330141761939277649295030509097160722488850446715136089621115186142238597504987128233441144852199752018829277338580311896701766269035480047015056930774940958315237208503780736884722781706069438108669544249505023349965819378478, 212732528958917382294341205947138439086321999489308175612314379194423768816147306026246275205842946257883410279658462656506987027413731324452866637202209202073070523028494722178533532876789015007880567210762162759349139352426725829426658622519983946),
   (3468369316903466309044757624889190188634358810628502356789795454744061347240872780006512551354986973336360262062905206402344437040170982630162528470598058392415706867910645549791272924527940445451640246557085058815607116118916185596673628159446863668337, 707235043190119735838040036518211895405063912874896084932051515811854757165299831893619236880743674627102888997610176166249974934811149278485957968836218109123224179326739516732183364631551154438788408459182232470278072141718914401721497945093657863404, 2057340508277431739586567182673635650500863759367493349731072255691000278155115806690755211457282896270465953533699543618946666631880576049653480360012195428786035429315002865205491524678597989485348499231128400668151611792119701059585811049505102318511)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_36 : DecInterval.OnePosition.Checked (Nat.Prime 2692166292249270196724777789191800920297191164481390110576316170795290751161116087844222918051341142694016561701633208514354478506853683908189464672399759694756250154050410027016405705664551884767790924365281210482510115371100478599826228890574506744858599428369835446221018793028095830814923374538669) := ⟨
  DecInterval.MO239499.ladder_sound p3_32.proof _
    [(236227234513374354700396979250226403612555181079744705569227866633011232779083893015153335289250450109258102882139202169009416092811448014247739804791452803366450847693486985044966881596367669829342416208862675541698835373314586811137087386236103242130959137585089, 775694051231572772539654608834606668772246411511723082928984894516261084132703806485654198538759592585871291393474603466814832960726852738847378173743847072205853167852294185014503686815634013265079717348378380163836346645550160936899000114617933797453549381280, 155052203968870864249023623835630212110975155664240630230721809137286141976916781872531320399287733347090359993199973839393778693411577402200590479474096123607362724799175396935797776602262160475782131863093012565012173406588064938920533343279898968884209641016486),
   (17449249278420276565534642293941812825798129877671052836460977737983085855682132058783172374423833952610379310542837138237732901170923617876518376984170936685558046709594249940747445856136897839034378397573299940238426719200917562059415362852267699756044514265687043256966912717378997, 7791581210449464795808481233136679320710791317121011356492900422635508200436808262023525505693293338653446490266695978650881178262590884010584824486300978934188496772374791490757199371361935849434578004095070678039340791494227169524155322677711903818892227786649708520319542924492528, 620855759434742340751269181470281058349185603388442326278683373393941188119471523090359410765079689016752905650274553123255370124633848588996145035501815179868127352285064203707153120817733450920412103377947824938033341954635507408634028644518996351141485612976003262695912532323955),
   (10608114055572101355527695970821279631128540875961217532450923267007175198189251045948700596479600036983906608430722952657385577670752475175468452108544702970295634107597723475571106719144967906107357409856808928952969233398489761824955410262270271974263904845910539240323092575935975633971, 726206141528280030155472964893959383132822487726224965338172807080197937644361742683027589380327010206625553029241613239270498006673282340667354852703714615083909780769314449620354569741680142130703259922203606084682484888769911710396026752043845645775983310216294329555709846154276697350, 10561471891289689863986433136895580468027317265377382642005128620573911639706171761219650243898326883143440962134529287200944328976569625391484444014047503167823338701221077074423353342709015720756409946094837761580517465250641403571094204601700464647806047517196086071599378380990602039737),
   (2692166292249270196724777789191800920297191164481390110576316170795290751161116087844222918051341142694016561701633208514354478506853683908189464672399759694756250154050410027016405705664551884767790924365281210482510115371100478599826228890574506744858599428369835446221018793028095830814923374538669, 418468602928469532124150221729438836770132888594833321999301177979228580223169590785813086368242839930569291123815200975088420240183619281181346234193348516869068082302236046549464337510491724717565097480358302253058327892653238055791677767762706417507377354288148728694216105674483207928853030136070, 1356666896070483646091589512432602629767643770533660855631880089689784543781540127635288458874431414195666940049649706766707716947817131593995446248681778807123133835748714163914416257677405400521877299660620523483054591641942847851319850037302253385947011931207958859427169981592815121293703995150296)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_40 : DecInterval.OnePosition.Checked (Nat.Prime 223036998832930786668900064519558223224955734467610563648846006812402199247990853097672079702102238329728872748290262929688819596808804068925154218234247580481879477985818590183114982276908336568018782932467552714562391293476776916891296589345039757684943408612970213232706929268961669919650151305166854979661930876461979) := ⟨
  DecInterval.MO239499.ladder_sound p3_36.proof _
    [(901943012060811747657718678823983103322566469880377721795830325120692283907752917330010783120150566331062898584089665682521609161758655451341175401870729725134611082940786654760671440839174700255295318120721673755040925406350458679519376390699464275175105408183462209397269147479836347038893879252353209943, 328494791112654245216598746100007816394893316177361295994536746377276642949075191244842522036700128865579489690500292986929796337117746589491511246925627899612087931048810763826265235477108459786449418193900970960473889422031773114399789397135033021431462702564972249976467571341344053678779555368605983860, 300771273038579480828721682691586311223882322387767685048859910044863280431883172784746878225179494416625238133046333803692406817510028958636303182157660076076445003965559481480768895965290113053818352999616976133675857996567480448811493616728088233715391445344137286012011280006202095418458101294476104877),
   (153693795084198504236118236027643192755475294167026004927174874891541327254732820371785827476023016954512111107424631301298729765991160164874890312004977957405711943654557867121342098394425574988495053903463817527415377877684672805491599309430815662643365622263104975567016981079180141981664217514039026840226951, 149818299062824273832364484145119562282684214708176158572451990974960239923195853619729768229059334500044023025714227639639388049582367378380487040649670922424608309644348042355799937878697081356305187098922366756826062936559842893984030649364702906591629629825390901003421624598686170909146022957233077059454976, 40799135286952122567583995278455621622187893915693535573156922314372864698857079919295625421421929358431042652902292154254739448346251018851059714028297813991176030585437114275955773928912247686830690813977787184018902621337158499200641771137738005665241871964000827779117921998589740293049036550074482840868389),
   (28760412486515897700696333271380815373946580846887242250012379988704345486523643210531538323933235116663942327310156406149428703650393819332708474304867515213653489703792604000172392756811455642776430631972221624571658482238900846838526690896328019610112132433007099293905534113137910113743614690464057433567188125911, 27099195140197363623863027626667404855599869898144345025269024977535881179963624031820805860389552167776671358455147342838314167621432034702840731428477363495261844956482876517067003985078945210761599647476997277558554409977614127136620290247702522088710161823980808258997811160097327315494732264976237289436383031499, 24609711526434221414087254046207547606321720596663923871110999930050757983955028671065038311880021688109115136390086314564771239008711113440595481070209465484967100228534787192250174196523733350912983001306907585056792002686649966068887833834193170123973878683221202962648669087210785223315089760779054244131036031439),
   (223036998832930786668900064519558223224955734467610563648846006812402199247990853097672079702102238329728872748290262929688819596808804068925154218234247580481879477985818590183114982276908336568018782932467552714562391293476776916891296589345039757684943408612970213232706929268961669919650151305166854979661930876461979, 143630455629938704620159767661401376965709438886869253923949265569738285795052056609925914084525145947597222862161581195773741764925163358140982025754376872208806461819035695605187763630487615583113769004707022795753920259632878380884070556641304996449838423303616737464778320429542485447664828736727326026781791021191401, 31557431806649788395638565399701630820171909746869680531698806281116624445861684630931132154818044212515248434513161055110598412205975880037394813088566820936852849137870318741448033029529358084403284193197465429643259126268455002972791214345505659759856800366730438197036324744578694175638372733816799329637168079504133)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_44 : DecInterval.OnePosition.Checked (Nat.Prime 194400394497165049030350624109941138284762186564192427024856594146702391230094867598990861088904275911131035835200084223460975769420446396566998334647315511907554309652875329243904339166399865879432789246863519677426801585706882695074980344965801677232731951738890485739730379248850557470785532973197585953137040847500903337184220195237587860006156038457) := ⟨
  DecInterval.MO239499.ladder_sound p3_40.proof _
    [(2820314811270583209840468795622473787547960370269063606358965116456479144995985608673533369791373068018258742602118120056135517153664665114103183407742476121422612079241258606219683635525035395030112473019712814537783880532314606149722217049795375728711301931009938566948998155548833831731221431038984345401590263800863216958137791, 1328188594077873380380756657049095816831649427076902017490217006828082317962752878556541901760198580511366218992839246431342413332270429082021698981259841073637360051894767282078598098060076670502336414622441321851785671912149280035872921389056426690331412854510299170640988741600324248809408038726322736557796727571446011038339527, 2321237629966938886380664079806187307063186700207709242092812395609896768413222232318931839181766758469821181486920340498656380422567069650434151547354104530587776011883990992270982946770317968381532306235297939359566411742975730311549900598376382877745102448330110839083043637018674678541581318235124336678709849609724195175444429),
   (280835151529469131186347119987113850956172580553164518428160346745654055806436728703909371573739092799714685211998617735093779983293673572768222710126801185393647800064484824275288713533463235037232189445671136782351259353022110243659040936150651104393640350869352259510191193378354630843374820610895356274740157550444829664273801929131887, 256083380317556299278132114694478306599027426752867720355814593864184588693291276696525416591743782358496185244210672813295137023516318377394660655624189039170521811006177076672215616654444571553125023204391172422247717865684061623083261599353486569521002568660322663741482933858204469360201038221280686742818875399266558417869286981388721, 207896297034153280559591086444901382428369388603522439036141687563425773173695412481109960987437920241108206285061588108437501319908774215425376472764626937066093287890805805174863953044908599954158565139827741191322665886790126419722036503512579098317045773840107092602183009536064735293370676823740633500135429677054907873492424477786958),
   (1762949122934727648812311331702866902995945366391842987216700424383818485368190112483551269969693351049343329856081198800259111002065651607544691731943327357735888118804205002784316265149063394896454246903660798096200500687193233539454002417392749123084313694154494825586446421369287164064883539084338613568468491091957466528429693886931776726319, 1149569001410433129969203505335551463248783953392179846383139466228611523903790696902935697786207674799777807853585404592085902639685314668864266062843422629945247607489043738215315383305128052848282729280283672559155091649800635228081716374302168701366484726198351734115700710174606210679010217366730688501057025098919728268259723163574966481352, 131899594489711765920712608986891180252399048346856911114748566952138161076590863377616464368038807836305841096894297219866328942215018381406987655514727825910496399305834990175527745928022950312431895928250210324216443291202527433338711610719689893092628816540024034451631030320135265319761755070458919801480949556822684166370219398022637758881),
   (194400394497165049030350624109941138284762186564192427024856594146702391230094867598990861088904275911131035835200084223460975769420446396566998334647315511907554309652875329243904339166399865879432789246863519677426801585706882695074980344965801677232731951738890485739730379248850557470785532973197585953137040847500903337184220195237587860006156038457, 12156918122643085570243326730137765192425104781724105767262721027505212023837187794083967636886624744579676637536592878284484452727125865691687948716396695562506439450324917248477346615910576864019459821016978429225730252232719992251969995626767460571984217336926028371155200723924024231647557580707830555116763139401304651199017244447658246490862849968, 185110622347998091043407323497579691715710249333971732028291731456675649984066778855623564878380760806163878681357748407381630308028369378848696143346702721835787996767062704447741758564787802603344348135550225463310935206942393600048566861603754712669752300127150260623360779389797948205148463982433379759785631812108196609371124077874895078532633676823)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_48 : DecInterval.OnePosition.Checked (Nat.Prime 371042620740772800807440578765607436640915644714829600991535318779461129025025399327062977266388942858238888533204129368864976344209419768912198903099719958687980525454815916730901393901132507851707022104710135373128311291210439350892843961400182243113315701446059678009139188724107377317614092427238086325142826262485657552280003555763498559990143385860689424723029726458064907271) := ⟨
  DecInterval.MO239499.ladder_sound p3_44.proof _
    [(3661337029959606533437623654486631398455211021750000170586149094158992836427606736359393877748423132510241928920158386264664017641264687432942846634747540351266877868002253950979767632846814548812146183823140758629545163098588123400826909203747656911629155765814351513957818043962004572872146564729809996183980265275448875282521644450490317201939797946051171, 1755269997883893185827565816768787493528932974512525223414994135424905424913593860583293743987558903779630919350536250710751340568078577148422377352285436242089771100653207276826795587834565101005420250467458542686770475249688260159726288504948563781360316689729096078748579152387682636651147064176593942690762042566101186741527572084372740220067575227170731, 1905942185565717009115492166576955787528945142919614112927047069865639332971179922001114646480804673236056871927770938212486064525498817674406745860544745142763029988697792873293098090391917785750320815880314164166472748104439193897420980495823049192449172849639446954390227844816102468656868097589708829020743796779435625575366089978535206658699033352811841),
   (49200910122189653496525321036555782440753031665302032125080293822952362413649003804264482660524402674376975880414091856662967792069687315761016917643530313934033191975451437592997652167143283393537241710855666695700829258062181830200968618794907046827019603701380891376250266594239411745404662743935961712266850403107018743589566462341987368681888377390513389703766507, 40248570648049301692883955326039361733048788268238174312809696935680091191702688296620447105817232568030459990370002190437658633827872204836601160476160832308354988287127060723225066500160674872037535089674532050654582339229730930355530232940377317882401013374092827076475120051452393254463826131913936649212771801209448604718367137061322647251067480447905158993279875, 26720947486869214247700402933730288198558305110674699907840414603705250553462458098911803055033751305401910596433575458960842666210519963795812980953487337430297518074495813607594567099437840719413225149947223173822167362609328355891799304313049695071072386450024326272617503004521073826974434225289928019539463790212724322544744173662225024524123834018267608059710283),
   (590410921466275841958303852438669389289036379983624385500963525875428348963788045651173791926292832092523710564969102279955613504836247789132203011722363767208398303705417251115971825964761920788243628215910545820281435405919817700951551641207522107954553859237788214366664124763317232709797666605155394892069805703227968708540091643699331452426010114312221227426831537, 50108416233298105112096202022761618663679702390333673583149473016571593561765378315828350737395975816025144892856963522381218103539949752401300945077659008028821657748347137924524141818464854676904071749093473909776836526050439878745908391776799983732643946606730438278778076815338399684333052649357477959739326788411970530522406260186940002116697585406118594396533862, 545635409847679331866445404688102040367088195725806160670840962622243940480901011357940054980621050562498051583002538634299924769162924416957392812480986489087897118352036222582959640856839605736033159013609153095035200448950613860938797414498609310114654164267726582897050758421082116758756297275926282976558754989528999358568359891344811219407477080001455294769493442),
   (371042620740772800807440578765607436640915644714829600991535318779461129025025399327062977266388942858238888533204129368864976344209419768912198903099719958687980525454815916730901393901132507851707022104710135373128311291210439350892843961400182243113315701446059678009139188724107377317614092427238086325142826262485657552280003555763498559990143385860689424723029726458064907271, 99371343903224995963087776838496686123099875453090177197290651221094561564515418377779480835429504237559013605367379232914989754570940854299171851232971228538076218227990143329367684587830778912053028594658415750984405524385408712460547169592346793001176822053999138127843562483874538033096941924709219998979247536341079272467144006649863485778856492347561410587891342103079332145, 294886155089702510878268798047791015608858574097809066792602300469143960715033730315285607837099671529413851505920238437370767964680804650783416422388052592211682223253152593636411521020733472115948685771714570248804568464246729375300891151596925579132967928245943286878222486473551258217433105161603491128707128709800208086288681692939119580429593930617160444804463796291429764476)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_52 : DecInterval.OnePosition.Checked (Nat.Prime 718553079498013486887620482302637292553700931686960750900671602312772788373389673428983075171635424205477663761903712860940297216045801645670448882300361334661749252089787573647204445712685314529871877684547322017587842946942174090710363012675148929831794490358404339251139869958697937382243592687642065962406981690383160118326204859852654923839365711009847994212482867416968642724214024025585415203) := ⟨
  DecInterval.MO239499.ladder_sound p3_48.proof _
    [(10674984135813149042383856814503693401121626995453445035141906115155647414337559669659242369879622020210990225716865171320905790422298584384089194633318977845083408768719586715720298326165936819448274370664236214371759419438668352282493747278741961369979484101453196060182569975728885066273418249681754981719293997264082293339382965925780348258461290917289733112324095890204873239011291353, 5149798060871060407693841972234655399880487442242373194089467219817326371232461215583830088683955972039973768782728374929750809479157098181729855735820396547432883089488455516613370925923463031017077108558602463510229433892302864911001526362299802648482635021549091853206164961411572897332246696380696373111206965544154694676571683617724960316805484521515616682860502984173545882464549794, 3314324135186014029224943989788002572658276044901122964723906254587112864492603160316141844681060072842722789704398215905579661303568801715812566716400194863138102773130131806513130418387519621264231678535328336225765965966024045054999326630942747930907790626410520536274474924611802077599804041912250638942894110168625991762950206127101675774581785893507675120999173457367185547909521782),
   (93502186045587372462240201838237850500424330853176725062807955662648315702182685146545303917775609275028063387054022035599813818308913300620237255793240926945085577405214860042994093038887440601528151831692694034304254817142423568212325127689881747785079891897006247612172687980388192011988023960005947510533373382254348188122559764372940696898935477572282833336644576806168796604682161355227, 28466568512967314603878823394792917779155582259179706025275426349354363579233328824493091709828872353405988538301961987732082975971971657356141506149118527734875774330748023975330044722067928013402491103237767760075962759517747337339460124785539050317778090651149347861781772263571901838286089721461264053974495362346672663201777772300470322164652612021158427531583748425091431339634216297958, 2278537665023153080419945144385647360299119645254001093857339763265073370984241509964349496956341232618180590005771157109255377608319359677617805258649100540565546638630093336701709278748758267183767985285751923425561087966368086420610369737812103262479000393179717277248045807183746109714145036815650027970076266483608968256044505796175443960118307833829648509930811132822407901845333459123),
   (10265043992828764098394578318609104179338584738385153584295308604468182691048423906128329645309077488649680910884338755156289960229225737795292126890005161923739275029854108194960063510181218778998169110993521314299663519511970886806937725020948944884527290908167428691440121956921924742853606558914796729136403465016242894187087649008688602349032625746746609109649684634190800863051400152477331477, 8463067242510324657740121127764043494140333707878147429192979771843748432431612342485298163640260800506836311872216865768387232806074882701300321614964002583517408474298974746478810236930334888276500840049482551249707516975620737214913745050733232746734088120177991777093258917570766740741290315776130419566893464926356885710045546593154506573048602759079481542024577710623390847514238073423942118, 5240859328628668863155787238360083510753725203384737154955824733673676859814068689236112997103169347877058134232444833301957392606204917157004591406240740870227564287069570665396571726373533943876124670184968085676101681536994125317596305129302261244570091182320305568815629872175341675733173251053024397915523008547826874561344011427445851774017023844126859793341979984691360240997249764016793629),
   (718553079498013486887620482302637292553700931686960750900671602312772788373389673428983075171635424205477663761903712860940297216045801645670448882300361334661749252089787573647204445712685314529871877684547322017587842946942174090710363012675148929831794490358404339251139869958697937382243592687642065962406981690383160118326204859852654923839365711009847994212482867416968642724214024025585415203, 382471758401470645111204426037574888050933445626996673260834457905521040263831993046852268635590113197694873252504618219606377799170579621488018544422251705355467396565304304455832169805180965431965472245647024476465698410719580709918290126578703569767157809780632148920656326150297998561727368562810272528788168273594600443346065250661539964164158175693780452697911161481702306515331228105266677904, 376485292988939312061652796989408285009325041904124138834246987316384621167265404137730249024877464640582942676745617669274869708142217210420951638666885680144933844873497660047118278030380290844235518003961719500521729007447094577902454312056903731973821042067405839421467682019847908660456054774107671819925248553693629240959314936541204094235967010466653097719614601647067137903697189501482473144)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_56 : DecInterval.OnePosition.Checked (Nat.Prime 509659276475512068913693512726997798569158351726624169023924214347607916481842736572275873474931518037052197800501500716218043927784785380013516739500286914427981593770379190168741194834330362268258553807916698793784322932294786797716821182745330166000786907251370757379606535495899257579807081658462751428608168449005617460001255904954766077348303305623016221593409449931697053606822022897333250050020580394384668454829177) := ⟨
  DecInterval.MO239499.ladder_sound p3_52.proof _
    [(91256241096247712834727801252434936154320018324244015364385293493722144123420488525480850546797698874095663297761771533339417746437816809000147008052145889502042155015403021853194964605511034945293728267991580574329074936142648770107497032503650737889151411496439942578103216873932955895606785354717955513294709687340769929736075998340569831610589870853679112601193118608442084948900984979355369625589, 24655137190419459126727717969209492271273546350045531322032722915128894780565284761882797803006681628769251165287473151412691140815435337532334427619024901252895434550625583789595111982164802093072657233277451792900185102699027970905709735723529544776052890498004724835078842908558436727430992848160510280521240295669064141991271994873293066478103850910705530677452258164788181800747237756406769226396, 59585052286673199518974119291648078807497692530232421465851528634062489135863655421169003318389910945840684985415235649808029342011895935057640087741526023057039791760630722069594035500908072641205072951079835921608733030903298327964819880562977450903323740156975041144972112178079697728576820765030126002770561920172140448153964595746770807659384953511258826655611559188551545191612734619784723199163),
   (92129297989065811444991596660700975880180468497220565622545953425091814259190660985588552688888560744224909219179591597291764990561241030371206930495351936809107301838463338786829572457398836274088675670266937597140023887012619805400864829257800602643839664280576575900498565226940805898795078134436626512863532128188291091855742951697990642102562914343852467958526114108506943456803996889830134474436258339413974595881, 8783926357885740583483425082927760524832767900370779406074024767615996188258051996024825663401574178267672598090426257043576813638674353966254479411548353224808053172578889656690562536073499311195041859645171292571009371026448620744338193042737410626082967818247204118998403259326931953876023671701857412427104181106586826221691960461265168195007296399185736303145627083461765866683251995011661210710018255869317555109, 63100858528494084502702414074549521912001800081871866231620474224111910370523256351825849357782221205939432671537600342665231440913189850536320292603245858102769275156167122673076652429467151238286255743592040904647187707960954663972180936929469428065052799833623457485848267628696747244138182441250319441915918791836659108770031622962419736520532182647178603368222311367202420258163893837415745879398225403643691827745),
   (127414819118878017228423378181749449642289587931656042255981053586901979120460684143068968368732879509263049450125375179054510981946196345003379184875071728606995398442594797542185298708582590567064638451979174700064354271401955741578321483712987491709133206385262576971429610773913400467885140292722518301853392282902166086680333858923995501311888653388053539425436167027947189602886507704426931784979394126746907526128693, 76988116691156773691276862093653964747310521431400595816173159024609897332548147399871889504881979002479689233186449281380890733856455715045459650646108268173075666749596545899597947661575622653310832175245022712057709879692149244187202903215113706902243335710567687911177627577734863905080954951767806219697805615751181865154615223465989695856315609297804946344585998940221948822195800528165418757250266477432931212310333, 49134216701075177445165982051851998500718919434617114190847984198601656445837353714916735526371161946417483271927379503214947412862840258818250033297784387319425956910826800386029712098097921613596713055894196069888974908033292483789511447433906054435200507347838097722284861840802834289666624614984886724788517676786288879334703683931135762349732900494662855918556299414585794917986749700479883721509580358875530156649855),
   (509659276475512068913693512726997798569158351726624169023924214347607916481842736572275873474931518037052197800501500716218043927784785380013516739500286914427981593770379190168741194834330362268258553807916698793784322932294786797716821182745330166000786907251370757379606535495899257579807081658462751428608168449005617460001255904954766077348303305623016221593409449931697053606822022897333250050020580394384668454829177, 410431092475637999703095370688348761156082359883416679414688062953448839530698457097977891551038081570580870063453585233210201087180691892024750105088247681758465765187325811732545566723878254684067735943790687800463968357643221143286831969837899155280043817098831052501612590436031911164479145973918015251640215806837427392601769695068365006189416832805249034296396956422780624063404671885896232811113072851556660348410205, 17664440994252693758190825337465652174258472215670282733247476578789317573451531548148550639315914660700141209170783158576109706688948275920629720547840801160116823948114544253673818117229784129941330048301108638718653132954939890919254388639164371542586712049201030532286481077953034608305860635316346371858964606930150216711146507386785775095489118357498204165687203718884845865848339838869196138840038272606868066906315)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_60 : DecInterval.OnePosition.Checked (Nat.Prime 400338866406230493411393661737537178604598116868786677188356613427654875780124259870640339458707264972042514331086470090087589146851036216415246971852259123378883082328943011587733743769148640474540594990293957137407682112446542818752671651429162245964479180168199598353895760273652840306499456971126175004458426575162123655390719491752680070515060995818499756507484202948554330734778970963312739362853826003367761455633243292102957079417) := ⟨
  DecInterval.MO239499.ladder_sound p3_56.proof _
    [(142194938136667867226920490050832385800795180131728143157674855802982608698434123503664968699505893532337563186339918699824834255851955121023771170320580049125406864661935794057078793358778171072844136512408758962717937393255472860140643935459937493392803827884330568255675557374423402914730723761255236451972582378696592938445771825886427549329108434739108618959436758865726512313193735014873861078954833423257252662749839779, 536303602518377865711585931317995364685738069558399871070534258538114877135336833521909639207583773495356480710447613862032554468981805407644921904843747344267683393650777749507339976172565563245884983860899588034011779030498739657584571966285774397642135252109912589745371074724648218942295682706710513609917638059775921786020954422918147722012346704275814793926359509209158438294375532274675383511179046807341861873271995, 71637006417435639999655668932382763231493657601003252879452969443394127873551582654072609462441672065835514308043416857296466654109452391312122688659818152142708058818280842252367359918778217872266298503961044457571607650573561336312146413981015457205391399928231287713969429069497231011181705448250705441455004582934467346155603360343931618676937907326222290104251176986265457596990377609668608989966787617368846970551621564),
   (95866586783101171793916106737915991045162384307659644920583480226928849564206000926877475924019938930086808987329135557971165983441340090137750711650445192380000738105589801625415168527094980956547077344419051038651261641560648521292593509875916503464555418606326382346211125987915693518104434060709509281590659934344369280608317783039013651660116236666081093125020906747894144630217849289129691623584157309960332499630751247695687639, 45390109488563263811021232766119862921643013636374960639740989217284476845560334922292238251129894921589748973250377007831497840345066106700478946305920231257639231048683893887863010326801938028262414499039850274721404726194740357527502680122378044102119348060356519435997504023987994587069406543164148600152089581172333692390169859879652490948974574336599335540730481888723150582101037030781521620054238887963901950407342296577645174, 10243588462398968543326858915289771706919477371251560540771140118505075737539063634342483785100415815668857019397957339833385692750743539483796120697633222073901458017582004091506992547205707970579306053894541030275164803988167522074863447829996483305565020991432462775243927553119234277036075429997798247761000863628482606390338328361515418868876434388642439064325486150704105783414987634134501054271472736993213985211371027696723606),
   (3451197124191642184580979842564975677625845835075747217141005288169438584311416033367589133264717801483125123543848880086961975403888243244959025619416026925680026571801232858514946066975419314435694784399085837391445535586482074768178415061858362858163072742461338199322337837574520022700605880712401085366483587260553081516694699140954707420810596274035905038296381796634735581693637895047772480639019421343402894118654478633496302509, 880488819722645916503745985237760315251586424583096976890097809121821234432505110457601578742339765310202444589993324540287501830542556881114585906170191618580955753573136934577567382492505906297853191904754708979850303249486963282690464382287642769872222486688296028255841608291193250537287178664982480800649013521620234239744772351128394893062876977046093528439109857562696446073281007648615855182197252472719572747331074367881293342, 1065296256636704309418311957558541613275399529711159109496843484159463086803398355241748603708771198682764678646747521255547109180837561132057079599060015731031535147637716554985419387601454007577322431168737519845575017003457274798195680245563810475431414850491475590076659196501072670732221975573416249519525890493739073677194930908627033492725535739801907856606042094492809125577277570807461435920264439526407598361971645786559663782),
   (400338866406230493411393661737537178604598116868786677188356613427654875780124259870640339458707264972042514331086470090087589146851036216415246971852259123378883082328943011587733743769148640474540594990293957137407682112446542818752671651429162245964479180168199598353895760273652840306499456971126175004458426575162123655390719491752680070515060995818499756507484202948554330734778970963312739362853826003367761455633243292102957079417, 38316474634459671205252135050921971113151712631349794289629803728594126027397749779127000861819376444450241427669262005963827470915568426644855887909939982041306716267630604598487327018511583009949676530320826005518401232275183965221711767877189596126995853318014654925784593490903965071697249696615200268169635578658255377998005487057310340216295486220916093679394661117446868557873908373727495401502079317797602145441584767141794929317, 71281370353210672731303284840213498815429294825914414362354408759247805624367816719133763417605401389892663869998362757758921812529729247753095384283649616988097772787516314215104105632175067105639825317316300919499693051933102873289701310950694918661169172678466689889769751029302904617205919387573175902724643253021583890940907625219925903785615873921716538731298665733856918688559411147286004150779260282581722564590208926094239061522)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_64 : DecInterval.OnePosition.Checked (Nat.Prime 29758374726899122672252068731478669898527482263090666510148772164941056859473902945064101391406849996659184191663334017735697957349376837400728305044277723540435569635732714347815898096715932329930088208858090627975893197070801404951755202014139479155740815255747885953320748333505672615215001844021391488283352591324860040391448834942681018359199224063955805453514252085776410805862312656768693062534355310511629210670880446611774700187234272720105534907) := ⟨
  DecInterval.MO239499.ladder_sound p3_60.proof _
    [(275381896712586581963882180886723174121102115846766029210909240391707814712625634885737111584139883770848828417953112353808730121622715984257988765021957187716879063607774687266877585793971813620503188157163484884022897110417841431833810808167674113572829751101734802411674714971217055764118783404298224052468094404271510012258428311137696688375535547874359816478345989567408296172785027467429844564299254420951949435416184248030595280400418069, 233208497959490796494826740242157069165458912950452155791328499516753020750880738779593396059842312193180376227400117659801826040427129626581268326266562994511846451336041396168138765316830208199678604837298627889096635322091912322546732156559149637258836613295312776827937656078323381604588305734465758535994279307251406864520800023006145514060712196074966265734800342615122704762213036348006573235210172659004312896418364492960139756917346075, 147571032101187504880777044135809108606272023695786391742657538877818298763676920493816503193536017268583147486334081845529026578790111891084758352732178416241746512580363497471624259640761587824300419083990821665241024895251508351865415334045950519099541742859438745762927463289635973993596200083963359417750859959268944784333471376283241449072271221816892206282428978809280902354051964093177583761981184802005364352153413064128960060927406185),
   (13493712938916742516230226863449435531934003676491535431334552779193682920918656109401118467622854304771592592479702505336627775959513083228641449486075902198127074116780959676077001703904618867404656219701010759317121958404441760069077276041653660136197758729312805137875127119800122593695593075387242835261170786476347029696781036309224791576899355477580749492767795235191619363040003705124616713316054984714722406632941081130238283389176816411, 0, 5678418747709507014635361394947209451739775338336530703009822970432761955104977424047874512432864514338724574860556489578444305854158593369021642651223186196823113736666805154076123021264354785932696147511779934297289058262173483901579124205315554316920827061340188738420501853558164809277634550877784475203610453201900649338838239983157325270746909324743426187574364587967427301815510530885849528628532448117302039170744538211538330400829699801),
   (2374893477249346682856519927967100653620384647062510235914881289138088194081683475254596850301622357639800296276427640939246488568874302648240895109549358786870365044553448902989552299887212920663219494667377893639813464679255449305430162578549945949310846710982043708332458665357957274111475766439188271531152760054536833457243951347869986243124736312927540062486504106644797297887868198730708908381466418118265142013093932105640139665527040465993, 644472204936510688101605734978035964128904088782718407830092067946898597713962257089347342941403280396476188953668563976971053097534455932472902288855863174384933213367748235149792569720802513373206681311858183254533015321067020598299074863317251878767649951751429766580623362112590519110486979268162360421580357760422594916459515655521747069577566268741133993150971706289092671938665855145042321410594191695503575848534950088314128382101964732616, 1957606319212535126173544800324836165578491647867428816260597385902530567946902157417480061834167963421075674830870080253153615956532894051897425651827114349431148393390532517591935140073315875659613461533542108758250049280774498502040184732309222750881720778299400068491636570519826411429726273957129291358342148048826298009261864559094202508215586728230542263453372199556298159424514296083775024537784974663170539586389747462739653742326875576839),
   (29758374726899122672252068731478669898527482263090666510148772164941056859473902945064101391406849996659184191663334017735697957349376837400728305044277723540435569635732714347815898096715932329930088208858090627975893197070801404951755202014139479155740815255747885953320748333505672615215001844021391488283352591324860040391448834942681018359199224063955805453514252085776410805862312656768693062534355310511629210670880446611774700187234272720105534907, 0, 20303064500193740846642843067381639358949949005169916274883541645840641173938376168722091122647390120914302663721667592118049736434540676905963036070344460390308114787598474387807898406200346476624520034760560960706157923878132547212789203596648337763952857678007022601834302067035501854177160349800058041741092928529645321416308483351034465404748448963903348010614059992629558097997100933094273810603542978896854616748146110466550832778608242638853215592)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_68 : DecInterval.OnePosition.Checked (Nat.Prime 137087880794553161062161111712839421816478122209631471920396056541165442228114655865208562307769430370643820810984221374534078180373968565924942317557431749403313525999830424425047457889913238745455276429669914921137351004743540329286495265853055436718058864095792080309091736912865365202029555836938227324423960644776827464299687189550802916892018831559958152804582903989744372876693677350594027777232247761004200220774973278171312544204065216408816081686845930460479956879464625213241027) := ⟨
  DecInterval.MO239499.ladder_sound p3_64.proof _
    [(2884368157630544973859847931380746442492961179393227602302955521408081276221498211939457677287739170608708046830855523973429279731145153467216925582171986934281195859706638385136547285337993244100529648634411748565716432544243817717713424529365319721604311813366127426514163332970352422782861981738637399199058755504812354772434579232489927076045895468377043216874271850838312720515136245471246633234947184845900023235402329994213464578390693396949026415960336313087, 2699348695459428605160737524512417685809142550208868686080632362005607165568440595028887131670243348799799456735567945816491345996545258478723583282328340051397142330343320338837568830881717399231428488958189621278801557939083187356120703518283330846065707951077073987001729152913258981602291156308562160154851607275516537683873853432739534788522058257790200007965739582730861981771876978215329051135953514453950422667194987665920638981596877878119160525613309306444, 2818407580102372081573812377125818406116382586457566227669966203384917343543704979988075969813690724852641160327515481962086547172850687642639507005616034287890555909670171581980654350632576871551996445214780419805807171769208164409788016606358570618927156430391851964757224908720530976764503495523247470457205029688649283813426428586377504811621124504270942585461235204632950621542058072141051696615280532497268336095559297698313779631409628437179600415084881200217),
   (1150373336855929127432756040351220439222500065262841759584395577007086878393527264115327552965157235678925435886138846619025320407936708428811869512941411899779815469212072427349649910952213457478776635108926866240460294666490413854674066430351614257541573158149682845618129148622999108619889969392703659236350290148699748205648707249960038878211679653799655052066053453984192834988627435988941189864582330125081190816392771505782015056447571332258334549205793721529086432641, 439126861638411807642299922192828006743827635011508673629888449653779202850619265970963397234612820548332267888017875565714609311077892820357887756767055674832780962329038333924945918800767490726225731114157465901845678331093564717492824386335419752168510031890271321694801979452480219105195456638959161614365481281913982147028106958492633587590427768032481984978107056913644119591556587838473662761514184600327104030301939661397515309728809486353560421780892998314639990774, 1060709406726837391305786455569212603585049833624231156897997721202461173175540747908265136060908057531034932281330579131136889999759405960134155051306955430068881221123625462558687613684467162758554039094182050510437777638379883955889340492858870504076459266709798464579876469666584889529707042133055346293303491092185031380275072817367100385489356723383731312130462500396254175693017544110999411676840620189411017326902672638604501597676815820345548006242057626407482837938),
   (212952510625422176353842067165656522827112322081196215167224971633243894580696193023972975294698046839939960989498478730727491212635611717507938036757662405239640320398661999461257792915829946394641215584824105770969047907482039451121844482040335928860922367476418679340959295224001323846366426873219836372391800987584345299961926094486191049123582150186038209084050862053905356243254500610248695655901965220298972734965565945193849657989972659242047949106140388615972115706932133, 163678998540347608437081362873238720098402678156852427979475065607620776276836750054778210679164195345948709795610373956448021553480953097134043787001783609950877290736082568237058231678052763506491564428457616581753070608392074593077589554112315389406647664399657250606376294646790544884499841659201188670156210586078964988585760476598384787511540077667550327782252580297880108784651279462581500402063509852232547358344160900623031397747435373460175416328662481687729854351132781, 122941392939433441807722364061204157184741434762839848487190428341921792421971536911708792334627028422412971150552811178361565491128454093811490388049232351014621907826107863516553399300931583661012802979457831494839327180347508415678881001698304452289078280522982869176672048177078126551270180784810862166607091312674270600159255589747774431701941117823869515881166657365041113319130094184129758058209357488745381943517238629440188575528319837003215579236220327991017971879350786),
   (137087880794553161062161111712839421816478122209631471920396056541165442228114655865208562307769430370643820810984221374534078180373968565924942317557431749403313525999830424425047457889913238745455276429669914921137351004743540329286495265853055436718058864095792080309091736912865365202029555836938227324423960644776827464299687189550802916892018831559958152804582903989744372876693677350594027777232247761004200220774973278171312544204065216408816081686845930460479956879464625213241027, 109117002528809946051125390801594188456897072184948402904011679289635310939413949012070805538150247102833675494092793547428594244629167422774539811619675602982583212757717523469367370584676230215841725789795153649084274179409128681787832039822268383176573302940450653909007230943685250715993205719498881092123050073834608905296775522012093371854049588216232510847308320096419237842632097637348732574857062062286688718345891514118162041021550783790512681714092611828368323861783821700193211, 17279277276837095946322480049945465279413628035447799862192954134180708688884975221648275830636553713598666484302820449219364264169984854954157615133651909114050605862208667949842045587636500190604393991159058080323414988720888533027847380355219387212641903142381227215240363617651139730107967674250249493479382201965049259487879567731658488028953981005359763617724750318961158345153734328169088761582079982948868740489293598284868920749576545288623941975699026421102448006692640633653947)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_72 : DecInterval.OnePosition.Checked (Nat.Prime 71071654683107672481972185211389657929027797988625550269023373365651472629764509831182735309274368123056740938517040186161559895904493597734960348174965752076981640110890383002673375472112922588302634841695574569570109638622155650631993155146922040217251214583259918165271909675586665219042234290811060492951581033014410247151256375274838610680740340217892348936963571780731333888060264785590737946116135915465547246057712139151610335382291061746077231851908317882153658621474467458088276585480331449017901117) := ⟨
  DecInterval.MO239499.ladder_sound p3_68.proof _
    [(27006312516526972729245739007429366097846190075297399968318023138609592118938587205446086774630577783016832699763891610783213401533671807487213636558814054632452764621966593611734349204312908032854689456644973239464058147934477444869439567373052223578306019349269985211194904106447053512920342056996853110529232816681419265808576275816386119221612399822287669733495845367860733251449287554885613339020021595458620048096770055841043262992886543483908015630815461637247509726609628167329082479, 16345752845355926951547040968582964714956494488210909333308387238697587886400834472751507298295348814303409176182409594982139682654924490553113816624018191561203894547063763786293508933611842935710248604758170680637831799142681638757455425332151673597143056779372740559378794758337590271318283597594482795862510240087100556897645396822354861727984925465555066927549150216706992602954935029850376990632697513728740188046855612364169608104627219520360777220652413255154536509806304647818458036, 11537019157422093227990663502274001962656826520263953239563544001096669477661955904979559653952164339691225077188859470331439480517548680178773925065978787402452685262082754691246790099488730912323084400504721807447974886829950965618295344100043923910101193382901039015714858189837837645893999209302349469890664065913548568204364770335128693714510277653253461626393357833574519563498441136766336829941898331957765858061951175249977428670867611361558096845463723262523720574955701597251602966),
   (533846120264743597071404933634261636564398978817728132923037086048113180177054539228985023507042992676456303782069664178734459583745628642201557696027012060472470534632829780533836511626396957503267523702685915598167596427303979495678464577628950958716547106856099244430069686655239148438321540711589229109049580679924881769132594804876466212970220768658847470045539140701360510072242906205766039763807209574955794001343776942200625370659688066643567320283056113345408712165165386847404103007223957803, 87366893301328265517970669271808325134402942737052173095983820234617047311507942115860933106919655342678263381906161343138779281116772697211745683210210868756788814000313120824387269590880951954046729877512293395643208186607711832091151187858061134012317620584294892849304653667429821247755996978500621942875404619899369219564817570107914903240791427880985053411932274906901068389328295939712032193110344228764277141771005788485390744824486575377429274746196173658035657448372161304949148811325592501, 279942700777945452553744405204462790644209306086216057451696231367629457118627047245879516884927950532660767090903125946966987531669770100534552327902496555534483185714737200437974471451034908627185199941604118910006957254840080569626459442496454425849142564834190584809833502962788776147778205186204694281377160315586765353553383690875421130444600286979393578372528410949935988632035597536497865330701746579725481767429082235399313330075779068486478841156282693876607157948873390975502145431456249767),
   (13346153006618589926785123340856540914109974470443203323075927151202829504426363480724625587676074816911407594551741604468361489593640716055038942400675301511811763365820744513345912790659923937581688092567147889954189910682599487391961614440723773967824165608371230566284488570653452463025644361540780228185789742617303420432024557330240853142568000594379892564866856562229654783356282303425712395110834225924801309173403601001217717335393550444425862077304284063572302431267167314919537081357194252201, 12193616713864350315328540774375405409710172029899061375595700524013153224609097996325751058843054819171453054672094830574763226100150165925780847156409248588094187402278499725418214437811866766323072667742519398268944414548115404215067626455236060992096507844264365427190533808432298324483625807715715222291470798280679186051852625969683950141475885655606026672976963117068779104234286015573272068591113706681792352257839068807243530483112900009173526641382650552852065383244700416780877843186320888878, 2048331844618249780318263674704974174159364855131849875790048080676051534261864792882999730667407289116586295387483382307443155893358398528280274143226825349379900018633674590515492858192997483212069567981117170853149073559401162787744599035872023859592153366952477536162645549375378694023205392602219459531727437456704482154855975275479266012608134498905957011666084348051980745310087054007207909473259605882839650726684095513297829842487693416656531748125881058390517914559508385623697324057430670519),
   (71071654683107672481972185211389657929027797988625550269023373365651472629764509831182735309274368123056740938517040186161559895904493597734960348174965752076981640110890383002673375472112922588302634841695574569570109638622155650631993155146922040217251214583259918165271909675586665219042234290811060492951581033014410247151256375274838610680740340217892348936963571780731333888060264785590737946116135915465547246057712139151610335382291061746077231851908317882153658621474467458088276585480331449017901117, 18648063675875416451039166732066697655757203535632190498619921749729101045746632747713452641101717863278393475628826407485036260428262882046332836142340008167196766502404433004060835758795686062703320045191952025690592957354152113270036614971982471620109938772237027103146495755713786800606679779439912157399841104154793131375144817765752440207519986386976190441646895974716806290087485021604529846088491432526955631698248508326126972521544539313206467995122634170591316304051138423501933260508571229362621476, 61544615978018426847543763898631654695986291055891024887539924867725179689209553489284923272675692017976821723781870342204772564394310559413478581903545245065266126216418412724504095423706919547412140224839080602121178637981871087829544303068312395072158833861196691191442892106435185402578194067081628753516885494914492270334270276348438216155013873868737193717513293987229316470363838560744820529944172723913502147009507638509539093100504093106766907098214051066634315862937799804576459478081986274573008885)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_76 : DecInterval.OnePosition.Checked (Nat.Prime 154563663474298670998608963448334294615366672917059786810326174723600601067479818285319491338933762756976697190805075646025381222308996636185830189544959784832974855056178818562078071116305881609168119581799046355938061812115606922962867620672723065792171695958937444874632980789860952886953327649387369787163730733376083481072040024664125250594568176044953502736443420557022622179947730461086384186808590183103028096187253371236477623794374250011040820257198576945849839687136535841150937470208916976079163219598649651478885299) := ⟨
  DecInterval.MO239499.ladder_sound p3_72.proof _
    [(22032212951763378469411377415530793957998617376473920583397245743351956515226998047666647945875054118147589690940282457710083567730393015297837707934239383143864308434376018730828746396355006002373816800925628116566733987972868251695917878095545832467347876403485337282435130560058888642430908084947891034519108399639048214117509219594816427090181102245698071225243859745643079792912427154686657052316645956356674183864004379876725241013962571857948213733262789422170932405052436162739096281063926398538786876443, 20422337163218680464275364271228188875020293992675269247434324623958559320745194759812438431590248332686022708220048287053516378399095424024984707059257072202022208079947398887031800816008358169167812125490331231602530673337862200710898591582870177752905718269961910502659792241764853919819655725261610968528197324447955048668199479628212994314362102777429093014270222297022405786963919019715045077431530964604837692582402332948907335183029882545690849134995418941654156714341042148641421821206244568561928959018, 8276208432294605146511716322106584721041026462489662693347663790301413822463122691705824368724888121088045830494880056007886477784157262644232641863812707794059145270257783928199965787722592970418351275321463414513094210797269865103976242098320561912348183979034093549240917121861324429453744401138296512549008265899710779324882906961780635044000293624195474179733897053251716988348917663261667230039415312952631711129683674194097705549632234703207075470580114583149260150449332908861871047643894794041759635703),
   (12290367642676421039965725465039304597277884296839995770541203460846103774449731097751231817663308107265958746088189857349346471239583065854471230084681916732901944581439155420012569268154093639405861926033639182246983286586800804942976114875375561847341896943300415855855476882656403991103521799983023929548122257972923198095986044999368524688569168444592073577463994411759441938869363363791665222637018634393770892616827713993491048976021646467173774848151242295785346854572903220954184468182638398955746238616645507378561, 7042630291101176568416932673524020323767520693201486819528505102627022343552602777366524953543744706721151128955809465338167858587035999411449901616831132763451668864348714047074441570348418327638046954851755009305882852802483564041388550532525286792973426835726695609516353331126710575236726912883606438200664093798674536927454012940783154362504105428464255638566121855922208015214348494025903246779769301556876802546471703455824680990024036521965122732831782297566432909261744042319896436000931267442851005612062614139293, 4877134572905035725609227241087927241638059009050895920827478531276475858182434058978458639906550555369375909712672800788773565945530736266111182359029932620960292798498288165002799028662882150130285776810714807376366530299475366763867761262632506287573972740175687855302721961450605595091481976181689662905706845654768746149687053909692981091422014357341440908387149892379590165958547306100867938058927511482108931593977535277081654268484428079140311843646752706998915681837935019667500103138105908304377732341735034522160),
   (147484411712117052479588705580471655167334611562079949246494441530153245293396773173014781811959697287191504953058278288192157654874996790253654761016183000794823334977269865040150831217849123672870343112403670186963799439041609659315713378504506742168102763319597234461734141643892935414276345829957132260891213552018913431275717105183606004180260416085208553747207280878275609530199531712198812892467291924077636398712946461128467296862917610029498023164347074168165359916365474108936477739558791215235371273448455140170537, 9161872017622774082642479603497760642192255551779501279023181331597952391316325005850476424772322506860898233072042127293212519812572117644523669395459007315519457598356352564076252077666998669521788351726164378104916735968542031377175243687079985945176570376364953397517397109089855228302329388447998777154103053041376527244579332567165800954246617768156942768160907602032664734246544147219924713824916246014057552353713215649553828622106530531214177671708119251485571201312290869116384242101173247972802640985300443905415, 37519428401470698568329645515612624366509271284536692585554160445910133467677063410150551119046253615327934557435454896048370299457893940111376930348952858777141320181136363538588995186989676044254485633782842384565994049076715161136920928217365599385199154979333249187383199913622850987272724325990659961193145325831175822774625085232665577453526483243368887807702780300609026092822116316355166423258879193319335882107906218504945633007113255675554691022227560262436258333063579173753083141163104808885794339667615877797442),
   (154563663474298670998608963448334294615366672917059786810326174723600601067479818285319491338933762756976697190805075646025381222308996636185830189544959784832974855056178818562078071116305881609168119581799046355938061812115606922962867620672723065792171695958937444874632980789860952886953327649387369787163730733376083481072040024664125250594568176044953502736443420557022622179947730461086384186808590183103028096187253371236477623794374250011040820257198576945849839687136535841150937470208916976079163219598649651478885299, 7251930170739969743013549110954721693924593687694584749777823152048079406461780587737824598775473448432176349823795613578364711534877116218844286941111477388842164667663899235371700615743613286322571314641053569175193179687378187815842261675646895797528858535812897909827804465885651585044473568452823084555184715593237123025492259964272507190120099690270301977937623682203535270563499290441991976461538047728500026341236567950302098497344380751992474138405375005411219774750107179901680076465635805793955669688120997041079855, 120323144662206064248118886341448704521425045483374288433982743305013594026537702166255133610791029970525382527298765449837157558922950397419797891978564297206246382758525504840658881548033269628892990125800927649576112599985882794189635280874888059249508971000644521848189302482433705217547188000945193958238698433844445443457694197681210923557005120552479609680734560331304302102131103452171721837583539941305461552322454430024245675785056302813151704700016129868746258613074076167780153905864372268601307500444573204446443576)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_80 : DecInterval.OnePosition.Checked (Nat.Prime 827318101045036209273692706392662491849598847156929902300585574516262471063185116870452393290730339132009815871066581615879273447575900366061292828953037181878199094890593632260316719398097742897274180801181761954355726471633366367442250545209248467452453752413722608340786106180156453513914843789425125690754869008541976514682677656170234988355245773637999681759881627126029244696589816560428744798190751047887113891330535791682923633723782851356342273059745332382890371780701832896959124429069191585822131133275711511110051876807332638172396131639) := ⟨
  DecInterval.MO239499.ladder_sound p3_76.proof _
    [(650403895899848807562146518190590711741462959634987582897852543236911329291955075344624419554233273681357941778907758318474804183476257845069973437605190774577158190076400468509224523257415149811379447200210387065787364105382473931827746947790818660853458496595208717219669670846072020744453381434137360298362401449843751187803978572863215932307903760675342156498468970089248033799355396208290022504576223428761277706735293991180873717720351438558943253072986280364852157804345144724966540733480325394054703418446092586344103373781, 645123531427471414958640969614032096854071023215400567523054147941363588914956215810642989618043206266467329244896226705481081983913281976854856724104744073109691329182450148567032948925605746917115979714152144827522908158316880284751906206135317458901951117659350064457138811470244848892973252859428801917205688936594929665613405250552628891255296586984725385613671169379612499096479348902729860030624879068892879306764628980319542080850288037591579461037656093893375349517338995073353379857143261750837875985107519229676234192611, 534485963545061038287281002614212671219444795817776219281710899418961432872403042905756051677506307008751780462519558896154433648910067454590631255019098588561845302500686586784286619449741933346818302691917394865133199908184831523615208663347151326030658083357151275845203331400398810816690544871589378016143738273920952796877442837725993442433410618267616644347058226428340701469714796375591031876955760764407912402552329444975601992423491428274390996217508260865783345937399751278803558133769927009667876802850495385969807771223),
   (57154892756095113813331187432516349384992799040884168834731690089486819972859844200984215492747803158023010491763298169994291892427159634393368985802993744506742353111153767570716614205768613704824780302165687973793130408124590279233295090784065980641158518846800561223626341836450513613352331444359415245062791244945712993561053487177045346018467312792146996614589510653696327802497745606944992355031877488422842938853343378441711576250432816783356855981701702427495495085572742733993282548850670326616345994397069587434911758716353857, 22316062931812394074396809503722680482250012578820538070627341046968696365390205335659382602578783970968034026536877587105364023216583386717414105630808299121708731268047373679146142119775155773324623840340780847450532334630563209248962562329069068596688960535414993345030695073142015261533184999643192600375273551620198180723581056449606786197191565972336645776481032472784740455131360348298648751913206794309987180250672772739391045181539587899799126412595615575692655641014552537749534491872883756041979324550111938831593398036712184, 31721176438181525825701904892629355091265512806482200311547707276732421613356096923533769936134335853811295554050987229833239186642871035748086739417588607951060439597849103341336191493901031065200589346569306275250262480070917408162108266638182933133299904731131321415113035790751232245522669594870020970100489991901110393699297863918959425476496841471058441896444041077874244335555847936351466402838913720577282344407316890882208202127091517446923239313466710680071695080580880240040475085148156446235649526484441779367471485953088964),
   (26844417438756488181761014516780638302657414165188030185943267935892224636204455591370660738204689935819131570494389227939883625282322605083269827994193101070060647486634661483510714799250389139727900996177090819116639945216696400514041680301413039600650694455164755778603658888231707375467603214213752801282417370203648374815208030537768437624987646710336202743785101056384615020914237629312494553787257062103382453633043841376021176474930436791684390117453840280559086748671334991931348558894193873492619098778973971497186934993926537379729299, 10543976397073585657571232271353020486165566931135549721338910641020130734185198720923462066291573729977137751810027762724346080285652041132579471319797399019300605052450024905766389899595662627080903586452693182952491779652427966253219504377588631385426865844451687701033640050899985791081119370855512135686148105051895814831173082912010424185932267113577167449306418888020718515420212182959100688326793338620935767436461806492062751982530163014596067406732820901900210639268191111400093714252679102260169471559528169141468353658239853656959484, 11251655248593584801180027186523743785298197295497325566328863077448266718767221978272464792589401388976354577049607421992573030706441412455061660821405057902544160511487765974578586124116062163077217266877063021236718652159372190479637634954509546293815738828479754876949915964358936682823697924196261734738372631345249043509589396952529016480221360308155761574818588695934533675186233344193353256100888566297946715873774519523356514629520934231064646443684090248057455146013563529320247897543005122739081483769136195414980757087767760476222395),
   (827318101045036209273692706392662491849598847156929902300585574516262471063185116870452393290730339132009815871066581615879273447575900366061292828953037181878199094890593632260316719398097742897274180801181761954355726471633366367442250545209248467452453752413722608340786106180156453513914843789425125690754869008541976514682677656170234988355245773637999681759881627126029244696589816560428744798190751047887113891330535791682923633723782851356342273059745332382890371780701832896959124429069191585822131133275711511110051876807332638172396131639, 781494068847834068373627850851033249403755145304015247448162293143111749455593873177665228121626315918058756928097889210262402477730274767048614269470269390338167512562768430395525479253537531216888793476193147087614919871747949971809217701769707813410337518182466693173838074053796285633770019224082460918617595569627370011877310947207784923282863314842633229148632857477225106435248212163888364299276190717539035981022859173267133113803571448803275714759179343921929053298076847718213955714834179715815847543561622278483543538877675921990408702420, 721893210905747090525444077224603375847617669445556119597068922432627407619185303339731477256251559885177655647958410185786719527576624065100806565125598446947279587424231132158722576685041008770853723291366594977540730463515429341986618678277421539001980986053105882742466503966489753583949022441821074041312685759853881170916735036209944943951702653365673675394430719771716472850460103270260417812698599609908327033853465986646338214494468817029955880668621914803389604748349826380901023681696550384161153057074758442523973099829294290342239199057)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_84 : DecInterval.OnePosition.Checked (Nat.Prime 387082402764395264562108265407426135079784548711867814436310079261342966212113789081753019919882220901692934113628083606498215525682456041218922609735885830688434937262793312146050139878185436249803542905070396923680602265749462505912333712018094143329575393380118930256365880742433099987772446442136144385509141275670623255736939557782776142729187736376567538209210891092606571465861365129325383426799288638291645919453211192466920120467929610108878844766304856421046701951590967501276412684107592942077307962886921384595425435179021598316379100623801669251104356400103408318409150357) := ⟨
  DecInterval.MO239499.ladder_sound p3_80.proof _
    [(17751516153085042647596469461085524963760689018262700735073311691820027847999249190033655297921592448485255328966986728449718442187849694611108877416209095004671410508775959688575458475293421225958740165276460890718034412217287793128825656603555185634759334157783661465570566176494709830096097397549636893712686783099683778629753396357184145109802224361987271992594420824724806142377177914550782734189317276236598362368132847446661557986877542466096456580240819721508101871406372486554465480104608182762593426417899712282166329335895856115915762860284059110089, 16441646034219302512535895433788259212972086384665957950804913624283126031872144288981392734077778955292793765447422059315855967356820294870241103897189826217271729810840551185246287594108311535110773753082324005473431135254288489318096926197857696687602824812468258655725345538228066857066452816056503578462321799588482852977227018754855582694561537063490227058875815992894604920177816025993132009792291880750629570650235028814013819409750554239996927480344579928707571660535580259839511741039486063340486030650872254554788021018864750598973527065077905715499, 14014990437848307365982584321123360398779114789685536274186326151241518489107760796445299848827388684122776838482863296093912142027685002051126809265362055111982168708531389383827545612051592904656613649132825209902993363911295401987520339253082254558139903254976808977249499753486413453330558235681704948822102791969905714939992021444437589332024374878166567519408267021123655456098517582525302566392096035329896826713773943473981183912714996009809152568572721123857898667987804572892307735440465193420123786436033216844466346983302179681844065981603084114371),
   (209510494245170907343992571167515799832289156069143699155629253911536696673226338640453213288189802714002377494599964163854956942077877235678151414817066222883133855388777386628442991108803074677255434926658902016610529346753317449623651929497799722935683565463825886081250050241461137980042816424156938416846295562937158299933304889915660753566893097004089025921233279089976651051251466194665879706628002655295439994985697780485656836386901450539193884773976286887968855076783385178263768182474047368363794646175724928250751788601211585946738022837010656514629926297, 33358784557978600839604594446809492943150135487846714602071856015465629557289816743394726132029213113331531322126727190795939408288783227320146528441014576036906022404690944690560675969924420851906274452658648174381327098207835460746649206498009813435890601873753147266306339917946795553936608385387969701327043447683296357659726243983149522157625839695326403188682748059033779046217098334231951959086599990680935060621559348141991108808688013179023254955277914007189705174120009661094059450393647588087771860295321132513083629804997081120346839123190239516816911026, 45800197273392084382080722852821818589441090868008503705173933268320019606058436436181586080438667695100608622371381253067587954623402630281691936047900130881441353546479808238282811463789336008342767667431952878580902301806173643509705600473992997966458729163071198425488934069405138369338537474588518787450624774959355685521250349463107536730493093183810024076813857045134144628664088755454445497482665279804326272288431421441941540210872046319443638439619558351418018457760360335945352257679766955388307514909530928419912496338893627848018017087383047359711011159),
   (10752288965677646237836340705761837085549570797551883734341946646148415728114271918937583886663395025047025947600780100180505986824512667811636739159330161963567637146188703115168059441060706562494542858474177692324461174048596180719787047556058170648043760927225525840454607798400919444104789374901883268321753639236040184690105567243418263850499923575802976360330863866886584902601537356974642742153802809280413225389491727166447243615881893052816462595932471205927182086743986237560589960869188068584909216047462600477817013724737022812151594866093427405865052834462983850401868367, 1198010233468978126248075912430705248229615090822243229786628082296962945170528409376124571649752466264867285711282547046171895073850017920774296087475179887259495963497018683868965949507794963656938241002769642367368690516025086594085009651800546099429129917413046484913902098057440927420614177754042522511892384335060138006287337070336169254098160480151864944189629293279263639215068045180346511573694850100111935749163548551432584942833930798280430761787766922083269918243767636133917507978593887318746351182572119961399593795627005951583354023469716493606651882693936862436097293, 4157961423922557801894444169322001765218468083791226275515214252563029634292114536821391375509195966437490798042384263168582385424919834855860100719207665068553203902008282600095434442355314328015600748757874632757816294434283848291960883202151277390663801188324423085695771136019600434841920046317005583516799954648661543985630312179450281947481372617843037148252033663286561374420732153016968362699775288217130927056839268769936116867501220743323130105119905582027818722901705159743435367013326539987085532673499519095164179923103880316158774226613180575046388069768216945301506663),
   (387082402764395264562108265407426135079784548711867814436310079261342966212113789081753019919882220901692934113628083606498215525682456041218922609735885830688434937262793312146050139878185436249803542905070396923680602265749462505912333712018094143329575393380118930256365880742433099987772446442136144385509141275670623255736939557782776142729187736376567538209210891092606571465861365129325383426799288638291645919453211192466920120467929610108878844766304856421046701951590967501276412684107592942077307962886921384595425435179021598316379100623801669251104356400103408318409150357, 304421764554927445333887222752087397412926676838119356497474196841054677951159133835994665427044075121241062728681310575232079860323909483143967372459177839212773811609084472073160250402658039782049409224156419836663324225335373498610251557422277279606553986568094691946042544141790075352514379680211517904808612919293842044148145338954564715665091939011694569543616632357007893553548066695644570500470583643935248507259038865112522539472191228513502124349250940356260968261943637253041331323442962549302738779766752498094103869039030281181117491095490798888565893839745363476610097001, 28771694653814775472798994762024205579201436996180656919342704703190020938904038267554421550579503278541498736574767915645500026859211894854040424987873640864640770454063981429042206240917863051945411288002521970208057156922748391310183032783630514783121751999150710281876597761210899950720878310189840665819936777781206357593329035269348359668513677618486803669677260585018062034712206823249741511554646837579361931878769868918454413693357723600898148158465626803886469685022159485345390054026447367366762716591834479271255347875985537721536296054521161181419295025630092077400708388)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_88 : DecInterval.OnePosition.Checked (Nat.Prime 498542690310690238888543105956530418779681429935030115836038262673839048398158694832070067690251843239309530395790775011825940577618078206739422787929535882744260593590310452859689525251421887185405647033971844406010766186525817070775110934642402206209112792759835047568360540807521173897884703334728332035075343717135027448746109845831399934115975132014945018043748583106821183009885463997960656146181294623684452254212544146783966997681197010206558846180771096826394034295983000373193524454763925081154336307998250164667525205716160467164374493306389514033006184194783291821536629430924611498484473422983451) := ⟨
  DecInterval.MO239499.ladder_sound p3_84.proof _
    [(26321603387978877990223362047704977185425349312407011381669085389771321702423737657559205354551991021315119519726709685241878655746407010802886737462040236486813575733869945225931409511716609664986640917544786990810280954070963450402038692417230401746411126749848087257432879890485450799168526035078555614286302221172807827499615108318569025560398215172309923920983685511699827925073536877290379597430607345159230521703476879576632536740450946283481201567875480562689212451024308919664832235673653214971242045759066859743199248786971750716765868504484111890011641608964550914581764796369, 7283180634836039327639538142771245427865459012215008372335221200075471730275796845704507039855096097177114739725035164518127786638069673533148164945335286642927979458815947512909967074970147925474129586209347491350385281009110038819142617118139995657117918502220442052674352602236008132223579718064419441729579875596815147262883894359028242865734764033657801615190653955624146419441080235168036508685501308854566036481600644203535204846656999159065186114470139197676422594458769483688750409847668159180360186574637486198823859190761860148181928516660370986334249281130474424428304837707, 25300062424919651017420069308830282473984645792470402293053981532983698672499641715899513379825257678995467392750590238598304707975745708226899207313157808048125619361823991949879982724988405126514353901089910261685699942449564987642598565045530138811621626453745904886494251097526961240091252117000412238177737162714550242601629756676984646082158035776559592873555317510966211970049822952364037994653723353416159678901608840564668871900889324834684124570629669165633554293952282203234000093094176009252906898312554095454023665343065490209676203722243178750480730301989325996044124135439),
   (20489183544460354268515698815088365225747244135715928578684704441849622925635578596184263954474297194839051391187106173056927457570150906128150685514988974765355963182031841152933849997881908145589906063112460455025566469425057156171603752835343237636236110051236498538669130065712013154736366530723102725748596239432641902575592414494923723257671949998287472384748530904148926829395835495796902550522213680971212953430953451192986994291244362627575572238316855400833661897844065582960233784322786663760702992556658627609603970775444594493276785786703032153466044885445731729587343800240948857, 0, 7473110162029784774832543156371633506776198866454251122225541041911545315965207155153176646026254937399242798702143388301322448893154141774577603972020064347086590167388763112238891626290211435578721519635705790013398183825860625480980774455908678057740226201498421742475968675106675542240136257412191588746924604978864195357347652904981286671596572714449154759198034363531596778133542611387548762159267512592684407033370367909966553293589923596726001760835660538677918769559259060201880496169361402796326945477989904624697131322815288486251821770148592369127510502291127460723537326044585432),
   (1733075336297989175163430847547379712899655813022676890075902069896361751706363595644600386320173436052769729627908345066341172736550881678249951637709935781740409956596213260418382879347341433484826189458700525217687487004006822798487924557164695867704891382711733592878489113003943404371928542000893863637183456088226520491788358789372281472255197159675597589574657943600625961656397526574004345567479449321553912762124562253965575435395195652758202935127510833342404098007448368977937391667911618274074546857020532323345505730959108953120889867157869400406821481811537256262207880435651045177481751, 1274959553481379256722908753808295887757046024727324089226813182964697192316686932232329672827798634695523683114906493196781236811692184357571650284131588483290134784794228629880431013085523103879003999784028809540861010428337780645706701288166279370974846306252288431752275504619868468886379627286931573982203402727848086763388201482633527126280667698901819096774993233436328187145430805176048863835340792924413281333754623917284648562401015674024578939064337433452136314777691857276621681454740550637660447425143616635587195759943567751565674738142663883733219574085045049458485205014214001474509720, 1280461435801944400499211187504780760486623082979132125734614441637694752537814741047073942228202851195635360513003996865371497975951118865478978752003609176917301677569884398497042274462520019850394081167497549308338005509299187943647383080452883586995093873600480062007132967098476929917392131438847712754785940081904594582004904198020868614089659956405568132449495695610201236854513499378800416559260114552259342240994344045226680216458748491738499837274124211808955510734806234647478019007422044382199384742452451861692832139750862449052249317037216220265367377242428488621264010030885038318923995),
   (498542690310690238888543105956530418779681429935030115836038262673839048398158694832070067690251843239309530395790775011825940577618078206739422787929535882744260593590310452859689525251421887185405647033971844406010766186525817070775110934642402206209112792759835047568360540807521173897884703334728332035075343717135027448746109845831399934115975132014945018043748583106821183009885463997960656146181294623684452254212544146783966997681197010206558846180771096826394034295983000373193524454763925081154336307998250164667525205716160467164374493306389514033006184194783291821536629430924611498484473422983451, 114769805554603936954812802095246922411077089912437866923928897978059539164084618181432448300401726720339441466021946986244744308883082262369672731433705323421338512026317339259461623311291709711321869926053188294765418637124357414855788360786318194527968960338980095214732163450428852894388652669573215228709380717905931566974189921427655506779568611874085365331371840557003168917161088578951284989779286464095467383528825191320109136904795390329566654674287533601349788416331184621671095236263011277392942030693756501337480504419311794660913806309785366356744657304421076520582374945638717393988264580104063, 57435099715278419370144244325899590945848573894175154990520740254594110320318273969311419929718320692382735541071510652505028819310077959947272174198633888177039195184004227384857717479155795932519580702300446277400997085202540582276793141839429238162397950059131373927849110767837006645180949982282863169207333908895334484622178954945110293226540900031780460825319542726905720249814960010859928283646074632376017058294186191665348606213494471156227934523884187922474528901653376690468871119109469554830907155376072940442823201810618603563895587457879723913794309174282717158463921982268033463188665989976742)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_92 : DecInterval.OnePosition.Checked (Nat.Prime 62495474259610903653285132456416118594528647020398616205090241429170742325989783114635405279031507963717776132924398017837584333588215812909945867880219900215857512827922851139616924078233547930360379516392763636154563363818245953684721196052698324797402980102934220708814330086030954073292212327713297882939381539846928792562062921663833017154760450867110760811537805952872067453144890947289419405214049928568430120000755054430560714665788433042371682882875789324451846948003438413686067287523229338021302836361818083546392194531497861783911154589829033509372183597493917543936445911706058955784861482867471017043701133757396721219029277) := ⟨
  DecInterval.MO239499.ladder_sound p3_88.proof _
    [(13605212612459247111829340806959713762194464949129527109524019888929164636369215008654520780372629464547902227248186011433611155472308027304336337782389816468275061465965207646441776000911218673145950916304331089747058217770398911499075568364167984102616060529451852031259708356897331081879008083258203952532214897857003297608904120816331967830473575339439393636844963742405819392431977358047296948200569223289570494449270425471678113819068913393092486244953540677519008550474873995454179662951589825687039474277248836540745800780165782613160669042537208396166786201975321633059267292869707094279082787797936867398812629, 933088913246583164639076686335227718169094994634840614104448838666219723553922039593657720230185297504915232761517162606654318190091074328041315424282992612499033314013291658914262838032875439738093839330758526362536347858338451176883574453079386887468673903656637704809365085074124803432014671647329466783468426217352261179423055516526601297820561135748332193361705650648440486982199819444734266249126639559371028523186695749171929851053491181686933077547350708567070745143476733321899996489966494617705750703881958500695792225687310448432251931670806894322794302221320045855585960630638732230065506592885847204493259, 5661521148986581384936050093946189086752443328285366810839102667926088878124392042759941178048114530269915024115388637351529107686986789947940590232640884763316473134104488647218327166958536112807258927588319887055670708499757716661229641777962286452249831012733488425616746192327979907327636847343231410636733547787925853840771364864593092407209482785480066762571918243111504828071756590805048546018222065921356951001792239199484150148750867058494022934500196068871331197501044200735935636446748098531087639864532157939708848296380186344144416095926899581761221146597218560591947937899766338294174964804144894236386767),
   (658247396616003293764527166922324871242492603168784780612991130266170843436815360548723024395988558753756605558721735605180974924061206977038400694587584100368084023846328676350146006476086581844147397232636146784142170692167440136148274148595175406852770240535939504976407209723406672403470169084198423631413621063835890111769557957859709763730651197339289880574629434821952658757905882545338360244116388897342984617197524502233485839996689844859041268532083115127013258641019023229831879972420520961432582609645259828565119072202914786119151006711999982211749273001026340550351812421978004392220142860219867366020760566711, 192876687766028510221964919512864643388737796192241698803235842338263377946562951985891231232283259319265490266161820109913487206426096343915512687251138342012955721908407913155672142473203180582667378934941482150514177749124734309696157053758598724142343352112142504450254032089978064254869968108436038621673779099831404362213799673368213409224985950816206810798982247891989286227838370061389462742660379753545420813706534280642290540397526548391007602985499571440355890345660411877413355905788444866078653926469384541148133540585652719364071554261069173199025169815478199509373076588913048157852008938135922829923971836897, 122015718164649187110167116324984584621322205706976224112654828149175139630189311038520767556289716248835263048687193987017618632482879861062588654525569989208101276029316580795008348034224144696084056263931026796507703407095414625253950773847655540489332635091959212609827721107791747741049102546721160430592982070681936285248078702533715683945249856860181006667703341361304225881932624542671989025681182375583384111917544822445613391891892179079861381769200898838093545960542728612761473162094439501503436818604410005824732994696118568488306196764794162639102144639275631919229480940620332290396185184029478913899752665264),
   (60243459985693237448623290843898094540984165534610351906481561233090221762180778612779679915745268885702558297339771964321768006025005723745531469969350284449787417946439846788241712658697920056958213942128092789831475603917856288700426198353579048410572385184089719434945764241095902065037993344754923929170606012977685166980732264157148650736638650685840905888090201290001123385901028108539567656663996738086874041518897350615261591382465315274585888015499590720668660662050253401621897054793247353097088737635732680545579114550292573443256094458098360567957508037084958959939748206856195686281018015442340240488634880033605273, 6371223699254339238713928480816430731855408960989889583155152328029843637784201546176850606394687387257855618690789945043969304716016048561977864959908353442124840426426182134881374892761709158600191214972421475522141312694752372223182610242293939459820071337002278766602772871388782527430961263425565197868833783369498133160637019911753846687482775096605812127414129987967134196247379226235023795995005738336479702413565206708504826239296929201443046771056485523152287693296810078686049767657729297721281696299282172268155828199400033065976554739173469922751716270839791978398551310887236037948615252104764623723172597161415023, 23379042482373308127622742694860219656083536033193214396578939872070961851095541912367143226664120743498134709062915028912006543351475069597714903233318055052883980844686132735884284670457791678642749025842618574104238323193377379026627116299424283016542967236377597572143392027317429745437106837328373743476667652217850507032303419313235508192680656979437898677200745875912491746580745673257221438919079803930052557643181794354308817182049182430286763740238855692582587751598230549832155087041784644085650845701027970677575275660974811590771749549787796836268028449811628752553587283171746897889745984842558798973630801904686836),
   (62495474259610903653285132456416118594528647020398616205090241429170742325989783114635405279031507963717776132924398017837584333588215812909945867880219900215857512827922851139616924078233547930360379516392763636154563363818245953684721196052698324797402980102934220708814330086030954073292212327713297882939381539846928792562062921663833017154760450867110760811537805952872067453144890947289419405214049928568430120000755054430560714665788433042371682882875789324451846948003438413686067287523229338021302836361818083546392194531497861783911154589829033509372183597493917543936445911706058955784861482867471017043701133757396721219029277, 39803002619644902914378113699452631044865388379211894809256057139008712440283871230612529006295744728762703247556651363237364575774849876979543578353296926270183088780555325835982468729441510259384713539202315643653197681785347738498907158226961288216760667197223987214621324014600533918622255681825056451783970660549331796140486805910005923049965268848450355487441251073795570692054374213432723761064617419079408101188421077666997576460854978026738935893583460413115396872199660114471989406197808227387973299316311935914574494839567145546015596875893900289837288397440393575995710366498746390851218595384359080343967242582528175289983529, 14175415318760473356266429770506773247404064457383136288360596176922157105100646231383956500973098946946084512135447663790902693471451797914280432673630774260784325842280849466948567418888713997467289434417097479529194651525602532968032632263102939110801253063830294083880483392788227237382763292104335949734995771352201530920554618997204104859074859544329754517522691884375672313335658528422256166639129811325692180122929671590591395104629998474784540454870963011957323420537281491748423879621202242956967321970481146446947412767591983707770243371503118240171493281585067585949715117568747351239229033413834774613389096566824825805313018)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_96 : DecInterval.OnePosition.Checked (Nat.Prime 27405670935821167222033806444115480916683114770299502616155295351197251188329451886639900083136893988388168192377279471193053843917166121466064844133402091640106918888563431100568224877813197625496661939605682406526142218796438489361755992896573896434114168479899091672708594194484795984270704543037018932479257930501018836516023869003219959440022989231086960206747911288813675954090630110456766063417697205788704881918166517897262951089622693501596236138203958706012675041224007084994674479492715952079245190344894663811041455521112983666863107172956867523039440786972216798596731229843124170128653163978966292780877199896920057648399956710371688472605781099638624580316264141) := ⟨
  DecInterval.MO239499.ladder_sound p3_92.proof _
    [(664434303618744612553698596161131954391443235428106739582485290245464493105118898262212273335078655571095215046986225844326495122000920027252977801156475419715806151945923476281484906521606711729213330219168758667146106710292048488587030431039669542351997700212223518647437498199091331674655763929359355559070428047518984991099638991910112373276664587167457619340639019687748579010786211394710137343263791768005255248633887117125818376219370116028765570140665060443350506619581917825210602758572762171671774865640351399238702721647141378485498720858192798845579416021156394247896819153091473897967698541115134948742646685079043686334024325125335132399, 225967154489406720065799558639171547480550643080449254867912677132512311322446000669368492286913441037849636451880374885077039061394474173595206670022267842245629636895989255597760670994600815875984363964760609174790408213030922831435212684782158231119915061758539572454081925538625477150973783959279704743207416440042152955735459938354591116473098709501441477934572178932960906053463178553025375993654805662366174170287390062913401841375241071494094964027280892981423035822487459545318888607554356035790188938723066858762902567867657069776580535285027188354338108728246104902553988981892102168250365169577215353545640521077284335428265861046559259952, 655637040855703909742903794813923378976936627245701659228034061909463446945691573118621561071451612486166787660651568596127995386658059841955422363256136727359316676647453493288571924140003450450151596754364095907334984011839707593162578030295302770911234250702306190411265670590960433034078715126081496940698814963451988699362434811535415982342508064145643381522882076429146255429660643820069206998239479835448668379898558194530661536065308439966781159962817790521569765041305130757144785742889243780115923516967742472893657048813905456658017652185031130143950228113740843966403503277237941450325314138222246832438333217120323548648392042888623240297),
   (55812481503974547454510682077535084168881231775960966124928764380619017420829987454025830960146607067971998063946842970923425590248077282289250135297143935256127716763457572007644732147814963785253919738410175728040272963664532073041310556207332241557567806817826775566384749848723671860671084170066185866961915955991594739252212384333408891759034242181004297406071062119627430185677229863914975261109134551121114888149125758498367970145361005123524304045550162643538227331452098386275012431610158224873541550805104523732409502897622858859262391733617535970977885879632180794935481803195060967872943504330618726195146062477252502471290996231001500496667, 50204609015455387155837245168495923374669449916485478169810586459334403044107977527887933878136969732005278149724104436854126739141858548365075700759262618013111635013580483843097124990280180260610864064241175300675226556001909053482676434926882464033028452585221210488438299517517655992508258388135981168024368761112310457472268876848559710394954630424346056381058727768562097501406455301778552407252080535938954505749373811483002934181932464321789166134969458194056489282346947540460293077340075439287990963171317981135723350869546351009485674172557109290992429352018257493553231844689396912286226407069045437843740122773406126060464156045021906039413, 37839624605087648532095197576200344880843389400931976710742109763690559785495650662734597507646597320315191073218005944478162481265378250206071879344241759585357039329743998596544934860973725473843165560174629951527228533303420174765706674512530658460138210484224563028684939243716110540031501921000374496591695878868444854857786593434506074809149407318918038594117586154051199385318900837217228285027162946102972861014860553211134625620954849004710825372889822128376271604608702196109033746482434159384221878557104111144928886652092860738119263749366462265777033781210543001242535635957922389127325677070751086416796311124357243438993631423667910675092),
   (54878058694365650489507028057666317822316193163755497615981796708933849297311042245567993286678611499450576760235944284589091971963223733575074499904715317971894598137673608837982317183020949394420225758363252420290488183370838542376919992288839114425992733187626913891383334707968274912847206196434780535868956049930633569782420644071546434119280529986611868892124382097176178625029498084053904275163726321697167552254971803383482698870169051288519813701988825827831336327930756809466678830180637174073716227351012636414617453604114425252994244497095836441515127347474471928162765216190541613629348174727856418553237996475759428776136292791564160960588753667771779, 2760763304497346495885777655817746462976552366456330363491164846667817824804288346997296367388091839192237222652139696523066716108293311874010962764193313880709296584665571552969049581762864680588875865580484092591401188464694627919890293531960339053693122791266206222606752857623650240611561591937613230242409748529506439825765576362135152016353799155306326660237714595115343080326760495544437748857520329502084653336121472895365287242534283185413881108770531828753044392508777634419442947762801963023016249715949739826143425765177780031710924247754924908481849557728259734637463891146524891730389486251982923841231697148378176360893413568989811868719168812752347, 52758625052526532078495189768120561032393140882897709142957950790787626080280321084078794307007127126346849919157100006196408522800176082957211284518478077530169441016353239601585414118526573762479364378494170272310806534791101567129375133582024160634680830833732304419241507554149067837650082360879504180546012719082917025729176942974552633318922792068023376455190372706704859390795368127401819030124852435355927264199002624937222192674380258033114084869995719503329057281441246326762108113890988797873681877874633534493199099080625048889520369990303135315905073555697822478018620047270353342252221768827250921862888451109802860089721148724499027972569398747580334),
   (27405670935821167222033806444115480916683114770299502616155295351197251188329451886639900083136893988388168192377279471193053843917166121466064844133402091640106918888563431100568224877813197625496661939605682406526142218796438489361755992896573896434114168479899091672708594194484795984270704543037018932479257930501018836516023869003219959440022989231086960206747911288813675954090630110456766063417697205788704881918166517897262951089622693501596236138203958706012675041224007084994674479492715952079245190344894663811041455521112983666863107172956867523039440786972216798596731229843124170128653163978966292780877199896920057648399956710371688472605781099638624580316264141, 4808807117083985353023233976775270697110461196626719027950047502385040869741885492252064668803617145179424884449563534718909927516825767502790015369000581256317471462797005162069866853729638230042662393053419829230078279660146399440436110178342424061734233978790471030606802194035590793959660536831859986069531531448160748940655299923196011200147215295176700405787656027259455541185802213473028531070316393707972556939966228321530120208639802906200812321328744989411925123120939853952084292025958931767804892245969403276563491783306857835694576276311036507187262732584133665183815254734232485712438818450517457551048219714449319124493763901068178630314433286549378344971346330, 23241667870936100832942258251452407190126268809004382249038459915819398356371206698916433652977300889404627599666297946539889061882756353471650385231583339071515257028637232890004993584559397388675643219785485538246813374483566535029887918125412038162231721917999158753430942930958284945980331416326765707864210313717045390761050889207956525539064093537449984970768987570858183840050250177578145005909693890112433114850889188532319158952647918177523261165036887742507759915140877079523190068784869777301547044459074511713937109029458490039357178251824822880524050599819463313523203370379226213158054758997624501915801887420966573772112556767114661208960415413892600078400897311)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p3_100 : DecInterval.OnePosition.Checked (Nat.Prime 523935101905377320595888855900382472624390925444034998864807279205015805375574145549171309313819661537924169126250895055799088352922684643462163153390733334497633559789727379101975235334183272498646500986744441921793953788924011945720323442602909586265914528720375836113100123997974117605965874360362563090518521105852355088283064671056078520407272219214446637209870937319897308720026546045163205784243525035365619378612969140222497773275816902146387467472362423374491346338566862851254824569063378682827153809881416021935416266438463822281213433696012853874500078590265285806598089365863881660524982972109188075237080633612183237569639707294923068862536893763425836986325293840269651932447300861) := ⟨
  DecInterval.MO239499.ladder_sound p3_96.proof _
    [(6467738340853795464399978320811253496337215085790682617412649702882551280445750645247016419620306981259607693401037955201560707164451204665991303215482893627065232857700969739734101071163914639617212217746941047940169563635959483489374414323591439558450943761256185634759228229898411852287886272156736468065104871598240445417781633084759911566829740435863698360544500064700518150291786155361127083088271084523703493472887875154264674027441161207076920769654164192610205959429956631734465337005921755790609572109458974850487779766459442262032203261208086575453536710268960502301541113086262381196177452541925153696192690198450796367653680318564958468826022590472913434433741280233, 1194712477426069222624414052235585164158980732754389657960869618710186568535182781178416551813661470132637514077772689598829941556950372403060486314354447518463362604578192112113878849807138508662065860834972883427957218559659611820692359052009691960205354046828403652910415177883655426967887847488600517252705892295544863647983032922528722157695238528751188591860816801725342712343446722832080387144272231054827129510664171423466188799393919984194355297518386028432102538836995568404486438356576348841334705436148076325873680519993885774787923355942789917359653141085858284279213015475691991587599595206070459992722156005123919394599395013850664646643641356126178145846038177154, 2457879597625400437324947080219191738180774261016349034118703481010731890702912453796959212157417739279693010999156478315852753296168200447766109151655207095110823733749827219334341311756597786147696401816482938945225428931644892291562860855357525079357218317977236843603547232097843133839640944446374124096929275126473659752343654044073172207270740939660328611456862809142370678665771217655567783279048003717094253191760983097988808210070933210293708707664165227507676027860001877859435754441709899045164437490610188123111452299768461559027900096066613464820663422983737531187049431062777874387602782039828822793442838639613180827687979694912275588470043876365112387534575960946),
   (2125997605543605881286018032236317156265534792949395796434078928125140217071660453774808309110539849286745640460030737681884939876006056773854144802390555727098601536222427098879148989758982935127317993632353421583147165616753686245527643188267055072860610320969541864264614489405109995885303131610531334312002504061208540298662828053075687262752579785882814615435802233806775850721477692117949928746985760188534689949557381814460625171323387019013280940082430207543690576724009157069867688654594204209803639047951900805598990641050214478032848526761118017421821749750228968357819756145729963890215436109008370059964877343101673319751119577042579073058801021241043438757290086125929881295593, 1437501782228638171684311438927953449149193053482379470374749432808219609550510890298935330807154501716651369077127955778221256959565828900111362470964203985369552106676635875069222416767574037886868186123389553388756563646779331565197642099711577486896739146620840728219632549332704585084359338178506647080273262786600045673217064623640357464180382582835027230798569150663982148382505171513627576240777858904524190160457704993097392509609292293584457162605982681805710109349588398058719564035113042023886735996013438316215606471822540668274516916901369656276626514189121506024133718506839022091272687531903178930046024666768252794568685559788832086621282519409218078139023984983164806673544, 1131793614837489346459005391083716034429926763465407274559487262648052162296463194267658549537249114238198693754815724346546964628936011668147985545144149290397927792668950819527897169440023702646809358931874709992698771057244982089257805511995662588187661904942660969504396582995666825536236396198907478832395899188722204289375161894814294804516711818408844925857295059290622101678289073035512435079341482035796549894460116248559485370294496059997886805641254398402004772706569867544097032792715585188667192904231259549592492409269406930426144867249832387334534119171693515927479477326361403486078535962003485516958414011012625164023636775615083489442076925806966439456389401531013005014805),
   (261967550952688660297944427950191236312195462722017499432403639602507902687787072774585654656909830768962084563125447527899544176461342321731081576695366667248816779894863689550987617667091636249323250493372220960896976894462005972860161721301454793132957264360187918056550061998987058802982937180181281545259260552926177544141532335528039260203635721378030251790802221319233247186628703995725320553739593947196140642455889998250940693001510870446463492860270540120080166244191195558914520871564957369293544745047363795190651324525791898043532007088398327077728256223912726577944292821461997030178892501922805845543400614404287916956049927469919691674195252971373130656896339060020963901789921587, 137787928300548994752822598238418183574868694749191817727691387328904882646974343992411237810795037528397850732759290389592021071457594468276674605117777859868322005959576649478182810454641136580077371412633215023630766523843895385999423307199687804765867019618104093364574412962410310293589240660077366824281688822224960488380573952692082690849264916399986716426820454868410732157436686814534096894224288275060076280597687335191082033523075866267927430836692218291456575264191486658941453194163690468826573056922420052330584549979721006268039938851680699695736980272902712098931140444973521476008132906129913482457219453361732640500756899936526915152470300909905524584961320812020196831094550931, 128618904749683116092858649494045192365054976972540154981793685481827095580498899487009629966014911010656545880649524287387735659679872281517995141963311972822906210699559053690734106973288072046344814380664022455385211001512895944620074948638043501892251947995211430175935529052369216348546104345212229949261617576426952916790708494527453763789316372660650222930323824755544645788248012375944087801433191567012202924005601272322153279828916776460874360352256263885133807628551505463208543639471192432778059704898856539593229896035203437185413063392118434551009090555082655545326187129282269591858396719731268374014294937873498156556939944583208191290824053360887735790558413487875166182300947435),
   (523935101905377320595888855900382472624390925444034998864807279205015805375574145549171309313819661537924169126250895055799088352922684643462163153390733334497633559789727379101975235334183272498646500986744441921793953788924011945720323442602909586265914528720375836113100123997974117605965874360362563090518521105852355088283064671056078520407272219214446637209870937319897308720026546045163205784243525035365619378612969140222497773275816902146387467472362423374491346338566862851254824569063378682827153809881416021935416266438463822281213433696012853874500078590265285806598089365863881660524982972109188075237080633612183237569639707294923068862536893763425836986325293840269651932447300861, 103010790141242356430017693229860878923789765368049609917134708178518407054579625738791826200593603685416379880595716979843720592109617121809854204333248324816209749440205497045991977750418956559090772035865092976533172449570912749994493871071953740613087770033841832556611916363952128818784352648294988213687102595534885611025675392379093127430660408390025654891559597021156310943494108003573277222655736803422053937210988628416579904148386700197881385523854941892706322957347415635336940141893501056757763591931088153917735506065304062440241389736925896435088075587989595875180576210796620259073419907663898133519762878101732406845282875140069045262205563470024031674933909390110410060998467708, 81191656354497213856207502100080450009964048112707441999905244360283015019587947653712044927441229044438042265473931428616131945652046511055981778586687445947994309017429762614595595369028454728713300052618294383513323010721707163364236274495030613096838808868042775369572803741085805687017886903763962978704003549530694722449106058154626286993550995164037971989728534261982338397577337337801227842242068302423035161512861562215893112150667528877544632759395746214586261917524018153055186990539115572692413039798158174612370028309304477642158167187431658807104114351290995357242231063498281735350098117938102896162181922843152116341070217422979566307188122986023603844671601301558753489291384579)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
theorem p4_0 : Nat.Prime 2237636603779567 :=
  terminalPrime _ [(1120369, 7, [(2, 4), (3, 1), (17, 1), (1373, 1)]), (7923249569, 3, [(2, 5), (13, 1), (17, 1), (1120369, 1)]), (2237636603779567, 3, [(2, 1), (3, 1), (11, 2), (389, 1), (7923249569, 1)])]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_4 : DecInterval.OnePosition.Checked (Nat.Prime 3295425318693914257416544143072619889684329124817553) := ⟨
  DecInterval.MO239499.ladder_sound p4_0 _
    [(6523618536043703161868077, 0, 776418655945229127807141),
   (958971924798472273210075237, 0, 391676933961771032355721600),
   (16974288308726907059786764053787541, 8080330961927901282276841842546282, 1495576161962683892149012866856477),
   (3295425318693914257416544143072619889684329124817553, 2876030862413814808001222369944357448879342972177957, 2664175493791643539734665592825709542626544595175510)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_8 : DecInterval.OnePosition.Checked (Nat.Prime 273926500290220267805399246412769647584728206357299406358376915736031788320318464520745289) := ⟨
  DecInterval.MO239499.ladder_sound p4_4.proof _
    [(67862693587863776302978893523653124931849984428998153673, 0, 26757542160845859467142982805826796654551282465618185313),
   (6911740692960978966304467028601275009535329911169956783919122521, 4269247439938898139158491106272717952606792811798154308448878574, 4119915973484950732244977439530464948091089883230785390167135036),
   (1982532389738874341791989913966632753743419023074684714986164017936667565687634778461, 1018432234197952478790524230974428892366779037898096715432825187495032258719437260534, 1379082001223616702653055295352406364514218170852334290001609455750117805877920342553),
   (273926500290220267805399246412769647584728206357299406358376915736031788320318464520745289, 114151144819974577592082222508457587036374980662281397048044936194088830359449709617763563, 233435262029420757684107734326562929516695128964375391224838184724958610449532952860124947)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_12 : DecInterval.OnePosition.Checked (Nat.Prime 13199839518678671020090907847661437913136178682945143577359933161647807915535678462935457305231436108576966453704285957) := ⟨
  DecInterval.MO239499.ladder_sound p4_8.proof _
    [(42732534045274361777642282440392065023217600202528458794525616838012657298652157509583966037, 0, 21662440423216626491335041616962794893812725717222425346482987807272793264947680667998419652),
   (78580208074110949631845451435289442206547162893486170872955683685767197360197166579113737095127002200693767, 0, 12382161823072958764474593469772601455269014575906298355054710207270603412063096693386574850070145507696129),
   (60828753542298023134059483168946718493715109137996053351889973092591088644719775398655219137883032077463716617452109, 0, 33916645814853520956326539727642359730551289979582246750226417196155461316026897455970413788572816343963588221138704),
   (13199839518678671020090907847661437913136178682945143577359933161647807915535678462935457305231436108576966453704285957, 0, 6581129241770056982073475564343196943425241095231760932302262730563782625322157357559797397947062980471087540518284606)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_16 : DecInterval.OnePosition.Checked (Nat.Prime 13817637873116479851923291128715526225991985402617691839045641767419915965137601068686826657467171915012798049009208775671629946668006144071) := ⟨
  DecInterval.MO239499.ladder_sound p4_12.proof _
    [(199053579941674358982970890342734483730093574538812765146587810421795890013003661002144680458558498759903548699379051096573, 124287646522658082876562796669110837722436237862657430710150324359466451636210635108530364159705157900358726284993243648748, 55077405467787161308463843761913087341945163186298905852133509313499754254569663983436831372456088708431065551628389059329),
   (9942925371666575905558378943509930196801904141788236431837207722192773864074773273794418445324058897193858308821803522237383639, 274923276055103919556358412616118999286644276985615247830774561859365514089358811198491665367333555372559288028939042249352014, 7148581155063425664303682520187031643926410656218335175181187246055308589734467548393925733993865356628062999679538010350071122),
   (488356722554775542177405340189433731546122323828071020586116294482648100609647722644393962224211297000436816092181037449633033173639, 0, 100341076091280190594921288239756198473824851917367777278663774520690933165982195281947087650226506925424207852479784842444139336242),
   (13817637873116479851923291128715526225991985402617691839045641767419915965137601068686826657467171915012798049009208775671629946668006144071, 0, 1344756006871827716735421874168317079357065858826106231622987509371592264750669821830855704708094414654027804708523426376921456882817675665)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_20 : DecInterval.OnePosition.Checked (Nat.Prime 20632346978401880147318424649535859454622733042131089857341882319989525660849744221280023417300697164948557319940526386108101544318736091431713247649) := ⟨
  DecInterval.MO239499.ladder_sound p4_16.proof _
    [(53778246602169339583685449072960828071560807186988056637565637758798313278731282886811824584681361171795525877784074896306466496966156763881373, 0, 2579009732725202587907218569515490446438845115972351882470883762227451869814044216230959607750700862132237242276435002937163063998384263171332),
   (4893820440797409902115375865639435354512033454015913154018473036050646504099406595080231621738045145874689292599003790446176509309705517228756157, 0, 4760925039151871344485016373449381747161385316299919617444129061861376214084691939135722784838856437540043740050547163725899310834786760537930904),
   (10316173489200940073659212324767929727311366521065544928670941159994762830512800301016221255399922798064328895304416015548834427411886918199504408887, 4180921669116962579424918513573609836222956428131263470214887012584954298627062113149296894862772987964229324897009812156384881041470626942378856389, 8502916083243031686167679125168808200930691543688650161097294383473499602250296386186175226648887493842599458703814736564621544610062830090925233040),
   (20632346978401880147318424649535859454622733042131089857341882319989525660849744221280023417300697164948557319940526386108101544318736091431713247649, 10981698782246504310165269202933579069293031665845387972840710519955553385640486403987527766094039940212461708764660424451818469155697655728431635658, 2483244501194879335765110892933336999975526217398592110780823517985868787880261096965717145829488745997151666726501505199571125515485256239467183825)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_24 : DecInterval.OnePosition.Checked (Nat.Prime 200824819117742954656544578760916395071778131777338417149284115947441881052668345529519143551861668457305049047376232921637220823486455845471253334437252417995648662137063606971813) := ⟨
  DecInterval.MO239499.ladder_sound p4_20.proof _
    [(357594401463492216101893495913377412672729112178465014352543247836068308716852490972394776401576425719331146178620308703249996905937160114132840897998299446237700393, 0, 91019999960323896202948369265895164377339745122003696544236124071515512512585914826605813290998589206715777376079641927431372415475522739182261683429635989288059381),
   (5749679887704505114994977632870945804849351001412574929835207167528684180390183964999975491619280552235663184914131165006670267047090781191906051293521453704568648649673551259, 0, 3018825556644435446174104720065830054533656869161645018705441184379689679850846767896236069685692822907273991536877592346048558137582696339502332325911493113004178551209027709),
   (678462226749131603569407360678771604972223418166683841720554445768384733286041707869997104989458475038109632746328093971465354500237249467867247951106692309810507831180099851147, 423445150474428123829710323083505555254404475080688683073221092663585509749144221537169723468449948714246622130765662550412748972182739733973922761158672575343736410165732348388, 507988270943842082154397163571102579364340934094952797684823999391425880177691340555894184024675939750352572404869677485478039353763279505229723159971126113167070902284516526515),
   (200824819117742954656544578760916395071778131777338417149284115947441881052668345529519143551861668457305049047376232921637220823486455845471253334437252417995648662137063606971813, 82336643872936279732169088066322469863254161852734046084468117291722909769692585966841499867669565730954654927541065205105523691335838070501859870349784761461381224891869318447804, 166828326442696975722487693002510796190422358721722914505236284759933462713479607227759428890228327825442871791574828304504867579262608695269821771054614870544177285036766350073930)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_28 : DecInterval.OnePosition.Checked (Nat.Prime 38755961063376157459234671316141340521343535367493590677397899235833052939082747967318551319390627264768012443387043924046788470633873748140705185426338767687558057456359588144305412946390369484042803) := ⟨
  DecInterval.MO239499.ladder_sound p4_24.proof _
    [(38391620423293185318805230158350758970953303918434252004903499660437680168274291814374515817059473602456652129222097703677030101040222746820530022521493807638835888604938804732736067493371, 24746480883217526874634076902237462656970819723457351590902451836202026968438233264416412441359075733064188502196472813487783203830957438513836989671540098525169438309037723649712153795838, 9427705492257807542602283052391275606140087207313345819675176681145744237499011683924068870182087540349904089770812969317341424148401917318450106073725138328931269008314394381364038653344),
   (39313019313452221766456555682151177186256183212476674053021183652288184492312874817919504196668649399331638814379640916427407398172128704001637913526253516100820993326341793257456413852316609, 7662248297691458516723145306050001526661578284777299279204482038682720898212986896400244840499164929825775439634079527693673816980171945434725802146002362746770135640566882310078140066998226, 16846792106984997904280953318998428348945966173938569429818038236316156659924285040526124112813922199923453018549429556532468671728053903587439780337632903599170473202240183991708967025099501),
   (13593813070282763051292413649996962652172408055943034260749876968022817586489915106039477839140872422375249702763849045546323665298771513221462517970399574335593448934453116017237546314373153190689, 12838253086186582762007275732240390496313897720356623188883501247923510860988744469114051219398417167167579486480882599576883022330480549137628258341178320950814103107691699487956275873494172446476, 8886306145713440473242860739964080264756286800427625902741591232509637244088326107665060383677315366878680480660954485934688465006248869005536846137510270402845860874702198895887175911348925488741),
   (38755961063376157459234671316141340521343535367493590677397899235833052939082747967318551319390627264768012443387043924046788470633873748140705185426338767687558057456359588144305412946390369484042803, 12010191680679818297971883103030736530911109395657543422228946496084145560783016648824204999449834201966107003069497536060896076689602172983365572852702219798363513992832314658441855043394738065572889, 17269809118366732213149129812041986565962895689317687557442871774445332782604592984586467480123983391345804503249839798312050347166850365956938549990325835995641452206953991276057834657426322813361266)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_32 : DecInterval.OnePosition.Checked (Nat.Prime 5565968003359508253574528880333075400283837233200847429557008898955745058562556143297325630416855612285600804706410628671708043786602307095572265832200853018366061227234650931602893448809531422969846135692365482482250073) := ⟨
  DecInterval.MO239499.ladder_sound p4_28.proof _
    [(434782121439120760657810872303936350702390555091741412283579881865425199408876366595948540597428337563483546210425474316902773065657400176465742770824460404687092266104893612420796960478397970954476905485949, 346381935565607097376760543337603410236796988239501669085717728599685595709624456546233295000697501173398294656051663647613367440701607417809319910821256245139397927689575337359559968213414550708749403213657, 128429156442416252160709469801716542625412134762217370838497369315439196804209587079427988123236844606969667275045607166555473241959546992651586646016056094191149275730163479917087553392155469952328119785431),
   (2665214404421810262832380647223129829805654102712374857298344675835056472376412127233164553862235709264152220760667170651991863653439791529746454582679882906195379747896013948678286596940592627256210864920262657, 1906735432760155249638975800626381060349493525192072239617352922868603519331914390597739351209779364359701976883509468890300196293533249265384200462571157170585624560415716481640892424946155397145914963904245029, 1590656906883236630729384898698681423808652254335596591754107990590927773456875591443323489549830411919116047765740761389325313375041397972418769019360629111303688566046730722296903243833001078965588132285966321),
   (23986929639796292365491425825008168468250886924411373715685102082515508251387709145098480984760121383377369906785434314669150564797582172754809818583972463738812570800175914151021561716789266368430109465747063727, 11083367629597618722316411412564439303976262071074771935453043992688606935323057130020720912526783071237347618188747164631561552691986272249570570862932076017852569265076111139914184754091502363482628525027479300, 17374195797768217069276696931997385231646182495964748317400134330512069064986759201559597769652546693178392583673938305188800056567939080104015242346816570849673201004396231754508338488294483628801408910626917213),
   (5565968003359508253574528880333075400283837233200847429557008898955745058562556143297325630416855612285600804706410628671708043786602307095572265832200853018366061227234650931602893448809531422969846135692365482482250073, 3625365394251258112227701886996218826504260747288288928541205369672982502028527530110779476781907027416079035869288197282300470582498623881426497357063648454793087845976077378444558463538262399017900498064428720720681146, 1955430010980895124165328332355779601746552415833201958766752667274937691625950149783101343603501459914855402359946533343065981666789295187794572068325043500119989979279245607259643895264139231265452962106826226846316271)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_36 : DecInterval.OnePosition.Checked (Nat.Prime 148990315922004547619366174276603794513021497218113857103376880676444521010903078593304432373745978382853881773571663923760542593517796162126613984287654131604505313093756990051382455927686307789081013867058462202633129574336095681124211) := ⟨
  DecInterval.MO239499.ladder_sound p4_32.proof _
    [(1482278504942674002517686360650381642924988977410950879812756596889803422290852889077654085961943234963390635902115262854302755963003129420714013282050670200268059503806462851028664156602423051748414337929403629667950306433687, 714736712054889528084861731549217643524437743470337633477562128234711919338786608807690271975138472839860542438006751821717543929588711932833205624771883796050353971195526086336639000818361535694928886057487274682970994157218, 257813801336682428791171021305805183407872106580506388121712304535307790772629635384243899966596459310435557899077306233519971399296776598016649089800227358835867024139412911105397375923682440533475755336909966833645503038778),
   (123029115910241942208967967933981676362774085125108923024458797541853684050140789793445289134841288501961422779874875563233427972814361419880539064170248122488259349204499170313398523297644710602413716240142529021722728001905647, 44343067548845659687284425858556603406480607894922182566135301925649622857800152791280030262580935045816019449867678595869445561838314656655628016605234609129994606627355022118452511365242006399004402975332998824330478793313047, 29976824999415548692789865114858576827251066130784404050499458029444115699707073765454634624894706344686720091221172525942935608221589741577091435537386113353104541500166110218594029931474736858619395303412869303068648730259119),
   (15445813386067234876567092502239663540640835291116924850028704196189562617758975595407882269722784406267248784322171253567732043161986684086236726395897986128169062529136044054915818258862326955115392641662244387148161745100108634019, 1563107755840089736047874159693103414604017437515446410672911704718971261143135110528436622524372916636944528583362783594389210054084298829206545525846366718228141060136090694244751234215801608083115470951630022627797511045554303377, 4343691554534950900926993938217866771855409675774156461993650545969156285466416689957120014150588472175233859543953894029996378383904302523266631205081524676359550268983612922916554510161317897020764013778540724477306432952914004922),
   (148990315922004547619366174276603794513021497218113857103376880676444521010903078593304432373745978382853881773571663923760542593517796162126613984287654131604505313093756990051382455927686307789081013867058462202633129574336095681124211, 120171673166023011891345792188080596351886372359626257841373397604826617177816524074281979060423574656860657402774780842671044324325812512850878632154091318227116589935485016231428276152159158718929729275925775280470554083962805874186406, 2332594764862582129509898443756181500847718998503532314933783517173672691244930095114957327857247145602435883090107158417986688011120086359235296297039716768296146740948994716165870245105061351409864306387225987014142916015778197378378)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_40 : DecInterval.OnePosition.Checked (Nat.Prime 167030972999868496040545182901183485839025904961261147435946676745878293842139244103603727396369866684171589991738815721325060703031626669831416812619126870664875206160831362348316262878509962194904465139139572640849627779928279059447879651419320042681244477545179261761322388579707) := ⟨
  DecInterval.MO239499.ladder_sound p4_36.proof _
    [(11798565168430296582650655007158047424847760291884024624867266480545981732642524407459409808732935342542999560023642554728652928183352333487016852299459080298969755940688219545901044195952056396334494358482391043847989092474379086404799447628681, 5388593534127443428045194982460401614608500388347957069991702656520065326885763235809853475270500256361702135372942701187991739985176276000965687408732511264490177815331490952559862616455448676058654044770044861050482312927710773142796856185810, 7048703133537298022182275022195528741843144080137626423414778123382635202412677722364447949628703644433990084795501762541976063394508018126174726029493460527183965479379573952121349793926793937639833143923424619911026187724691995850838061685577),
   (82190628385895376825592924256901581070031680975306089403823744290531290384312747582648137171366570131132731050750373392025180209858009316482486348592149924144403177443946580468587608225916019477413074771588188325697143772448933484687514604943164050899089901, 29914620854736345696425392517882477746265526258924834014692544029860514206215204983729725175678246515445795210773895356048148670614120773816707920074405360955097914135232810745645479625676812721401235324422679364417914764197800432518918517935773829200835290, 7332810963473641751909096323195797246400742187015922976937609653021948589827151965367875515368982299149491303150242253035265841571344063712220801728798283060859913538835958794893419170743697116682288896447847214090383697807464773886099976915305960603163139),
   (1445856591697656051586162863175040075094514884571858944745100023899162104873075103923438921345859843912535717504264746457603525190021425507076908330053934027614199549556313788918852101318431117622219755075666319436604061287813343346535349979592923636871689394742413514021, 1208784850315229283430067110552137041396323191821970383547257264591834380588474289746317841007576392101453826038209377156090503763399203028954194895904644149359763438599259558385831216925208161470966087358358267680264522131739831128669562674646460084111990358808767239047, 194521966886892426022482093023178885863379198540641305200752792916722594900229303123421029422721011126723798087300146695267033956037848385446573072668965118636566550485390844492889062659528700398533262784900263965793980915326769155894775967027311105097955905511157755966),
   (167030972999868496040545182901183485839025904961261147435946676745878293842139244103603727396369866684171589991738815721325060703031626669831416812619126870664875206160831362348316262878509962194904465139139572640849627779928279059447879651419320042681244477545179261761322388579707, 34798998479795704223521283099437357730237048587365442324583186377178780674602579584465688159579204412154475111229973016988809977423860565259573450604280394337114200443263291631870231211602024798446597651550886498467444257931574180093836742194863273032346122061983145406317017178331, 67441467935736866746161382251204440327477239715295097785768334320364855438228467573010701350690616427256353885674142285562859604632933924635569691863104515755231712511305123865039898931338869905949516299689143542122878665373802949878885515766863674530324146450185007259833394652040)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_44 : DecInterval.OnePosition.Checked (Nat.Prime 1101785527099327315548483169425678052697176372651163256519229773369264755115205258189609379468130714361260413396661839049251873529624013558999476139775289125455882390083177878370046749855129161078663380468229033046717710816442908991517134453483540791517644548614177619710118512190593876284819962398661063) := ⟨
  DecInterval.MO239499.ladder_sound p4_40.proof _
    [(1195370019658479881788356723411403007535398493849947418733704960025987442509895345149236052599130471405008664988308198598473338950919969697902112182061819570088637852547508251890387992171385903754888266209752892758550956542089714673064476863248315736503690458155031415578667467756847721923, 1129864856009977284749747328249591501246460955155851415333519744359414453411192313963555890256400587681188054334423140330655007333783251230238144770374512564806319907090889404105701409606975755039533521056467455198986266630454348724174647276717054358534613791596989239332595483425641698096, 520703936369040096802250250106765636401819630277891438565932629519555844705613036455731425169551230252148341618705406970326579995949432498194634533774825094692112568358408574765898213639353272701974812821927191018030871206697367986239314741004854656050096121438994761901621081442121508998),
   (408816546723200119571617999406699828577106284896682017206927096328887705338384208041038729988902621220512963426001403920677881921214629636682522388275878646708352676228185865343634246516033031794532241030153794119898589962997565266984104919943336232736229993187772809525957586673441629174659, 393107115032427265030986605686353677665211623232235016426691852327637272849708802367659577785505392829970950791265084156067527423673691768809622316147895818587381476025468820286258888112744347353975248370637123354496098797810453496947069530508670583452790272963020792381851677629565787685226, 453931646219456907773198987501441708468806655470994652786108285300921724985173190456869818914456000440130401550081738857675065093334700576360670401422292346006027496667425211900080684343346539528700226365554567031397924115118698526611371318368833162736858463486810911371583217479502620384),
   (30605153530536869876346754706268834797143788129198979347756382593590687642089034949711371651892519843368344816573939973590329820267333709972207670549314030658107740597582182199380630259669182092552950793008067511287439388347721804952594412036679674791659278314873811799388845697684131408011158820327823, 3210297411492763999692674163974860931601236278587579447480887666240579099893981912067469882687185585736145112582982681630037721130198837699724530737890840162317784197707024134357735085713981214814094694197873411734642836910905314603284510957591535860709186937213139389821974125636663315090658448096457, 16758543125614019743056340801226835015536347799103612637998350512272500357315200949462354228345077042669805368156904536725580823417953727553152543560996807124628917371392511206513297964127504884931942040723436788302153115506434998650726873809464687405938481548681481321500937953334735708846019540113225),
   (1101785527099327315548483169425678052697176372651163256519229773369264755115205258189609379468130714361260413396661839049251873529624013558999476139775289125455882390083177878370046749855129161078663380468229033046717710816442908991517134453483540791517644548614177619710118512190593876284819962398661063, 557748571550691681375145561385146727361225048899164970958103003398666999407115591372583135419682572907482128068011982882162866980853354525866174198803937670920455359191424626164800717804208448823815652936310524108822218105652758892036997945482718412191809575178120418288452287572927259946127646755968126, 350746392345641759468648128873324877951992604538715328804951991152546225059363512477302567951497479980784902563048312435979277536256131746000296646052883128213224670767562696453277533364308910340332821302344589173885693866386701120736823207269311355153990594353029615640381109391342728392582841680768449)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_48 : DecInterval.OnePosition.Checked (Nat.Prime 535681203682337611187933173084010369837847629221441564078439419027110115001141034154540202036706313185041881311283882370427043735467909000782953110415223106544930526745394823415567532010093366727733644522333154454505221362281301030478205420429015641070214321124452842366732354826334678139609341525126713740251795884498964392719232857133) := ⟨
  DecInterval.MO239499.ladder_sound p4_44.proof _
    [(1002124619031084762547860672818447770118505981039374935314039363448921280956014481765326452657720418724426963963280189059890844561375403036533737525028055133100742191898722395905222808321127482549741942033647125724906965667571100119799196245241809064499203902492507660047620582528269433892749396854708559328703, 705538778580353565471841896636328924360063379990783493220636421790013109439111609820932724049451603258290554130048188642749858615173273863902962696557919977255783661482172916135401377709707618109453266516851911187617432227059652272232547668940775456948582187829635600136395836287761063051423579143454266624117, 448436380773936822362484599954919596111361071038450460650334466919354632268298473348791876585396075341844199634339195380771312630244828773383728032510945086502352195857944322103106937155319977539523559816202322798367355128165503357677000428686179365131115506527244528648681968761633376483962512820266175476282),
   (166352686759160070582944871687862329839671992852536239262130534332520932638698403973044191141181589508254876017904511383941880197188316904064600429154657151370226290274053468676684328488557659237566459046694705130990321714195538747068068514371295399816395573330570323051290004987211500919336149436425442574455343, 153842018109060048193284453491602155330804428432433879584025598691158292066127679053408749729492883749140115037714319662882834333177856017042103272046206756693253036722045510289342328758268168529999362866545817210453079642361865437204058205432179494842235777972907972856776493081085668207795027183989992131718077, 96905967323974327966405375731183768091721460393119289483207317362869300270866460402471984111080586360702865752750827450355656567012479622387002522314438673198227159442432166240246115706669167931360651234214128510799826355359102756617725188201795682402221394672981428746845377874582313116132311891781438806469023),
   (23720673377396994405376000552688696454661649560231595353211222905615377277743168372700713945888022532461130362595562201385111183713208938736043672165143401926577028026863253414557685804079753937313122364072373318007694049024762962332199856299191634965254626942904216958896227751959539628880117101096562732205271031329679427, 9755121845371264831027070304736878211684786998873515876882981029003831956110154028898810872584217354136504084838956225463327790814224767877147922837480962985524767046158548470674256319396342087272352897430004595847731614345201442121804594730057736038725010137402248960880831600105620658953258592678421818252919242366121758, 10572302526487503976971901311152994328914102883147157041257136768938490601944593205828635014274455625025340959951652886939557880596797988799085305488852193831204573569963309282446679747772708143247878353456802383401654218603596368660956769341966723918357422606316303678632888774784505585084031821953245529433640746313608740),
   (535681203682337611187933173084010369837847629221441564078439419027110115001141034154540202036706313185041881311283882370427043735467909000782953110415223106544930526745394823415567532010093366727733644522333154454505221362281301030478205420429015641070214321124452842366732354826334678139609341525126713740251795884498964392719232857133, 278697082882255987561939732489467740749992879445262659701088373161489090345543099761018499556376462305304836031478775936928096232066995989801795169622223857732092602955771513770083696534170038605156266155117690460203054310490559557272149014532689354573187092910450600619945154606845965514916249366822478582005203519073689419166549763923, 39973107593984838982591145105188102087904956990832486736794351543290569891826977299667084468771617201268307067698523789012854047954704159596600017328467016715608436705357951129609828226252618887996488598597584795189791932202044149230375377279257547439508516139378216731774049827645851115609810715522327741322053258789646594675369710710)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_52 : DecInterval.OnePosition.Checked (Nat.Prime 6327620958515039850612333515191831991452427823533031582813962306739108315745874897648402577560270820250925430933373390363228665106843337873052262681038468677191532534359791816018848621557168758003014660027888558123218460032028693200801333443569382668218792689899744234060791216453279695162780014936267085009088562225007733753401114026788957495631439022860314794773516017) := ⟨
  DecInterval.MO239499.ladder_sound p4_48.proof _
    [(5890408622526234035260602999168583935419261784468745821530018845288809113691385316299483430896659245200959028491195296247729808832500992642389601350234902149987310691073498654251123094116608171647648416210584057739177561510557880961551074851605891233362291909948750211828966283107117611828704939876620856843236605561039161520548843949087057139303847, 3588535301747071059419372253816962204026018446234920360412297272603050815264539378301612014092152384697025386122826716873737249402444111951986973688689861710518281343336309029791909275828866751022253203487052002220805735893070341927253138723463706911529096091907218052595874361696398718624574389863917523112330313097198951962396474269982449254872883, 3223450469878916348489170067764022835838047158737765385481310237711964050232390216315753937076150494638402238251291331472414827672556157890488722803309159247157983456771131288047401203136474020551869756969295304526206650155838444197757578950594425022728711829128348435410466301273351869145000405037469475016241390620679409967676074875915344826382162),
   (12778605342439431906222070061572332640827063161132221435260650642818780180769181774097568959119765393264998908736571146117455065442756993430458862052388794844965271914729319392548305717410406501663585434922411288609992676869857093610327844317273847244938509005184646934171596400783669387037273936718470628649287318482716513905293011206582789034609586533353, 11182569256677099065696271264083068843129806630076603027546790474577833288026441410192302948534665548702214550092757399576211896671608505440475902339855761952588571729764192404288517169413728205426708949072423662658718856555271978945607967754248233762445007049122851635189835700784436773497661338757876454018430894147072450758042516248900748476365193103338, 9267000251280857609552120222268563313677478081078484184342803447541987124308211363633999828309112815077546396608815811231039362077661757854560500928307519412668926524731214276939604325647067471531615940416103618659868755125524367355093394019540326923860066991321082601005981520169025070708510876402479615986884530036850343493167042207002311892349363884839),
   (11743538309701837921818082386584973696920071045080511499004537940750458986126878050395665873431064396410533997128908883281941205141893676962591694226145302462523084889636244521751834592237795974719314447812435013843188976698400643277361899860826261200457008083606303870041661334192093404586244616564880495830229343804791591470332513578471951387681686517611803, 7642180776673391321042972127747922705018636862100575630884475914535424846145061082266731078102325939217790428666756828691545039851548643157718147266940792892801104187200254669874960758216454929607098538797517523061539677104422258201780206965496623037734346526383920164623540444390309566456839028934925387420408580757655172534186014671309850904551685288627363, 3960839276303003779222380592292354106846938270530770817587586569228389524652454147099068455495839396694298145261947185860737234014039219027050139489832865247550078340520060669331043773014482702484061456943595831602488032625301546886026296941690376249417616785205407388862057939334305917450337365560480031373842701091488986255692571561178666605530904718899273),
   (6327620958515039850612333515191831991452427823533031582813962306739108315745874897648402577560270820250925430933373390363228665106843337873052262681038468677191532534359791816018848621557168758003014660027888558123218460032028693200801333443569382668218792689899744234060791216453279695162780014936267085009088562225007733753401114026788957495631439022860314794773516017, 1142592845080117621372415879606076555919794484838973252625499819974657820141552048168375872073887924724571351422451908206388457357029798427334982504922816685989192111673351395973922431525222702316492735263921615124354353406702920397015804039670764336146837382485794137277684429766564789372762301548604427473174691948536066712263536920520727077282515460956978189968600063, 857697034501665811984832698002613207491124802137522448037646969429013082074203330117680791550149763890702595544117222875142361745380453595553900697429740907289779518537389769270830161015044331166563609519662256892445805971304926052897571371019165730374100357699206198923340006391360455171863043760219679259902480480513235989920120881868510053818017691857836074966228390)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_56 : DecInterval.OnePosition.Checked (Nat.Prime 142830860765719480408528230091234977416432296480096394907827323707454127425212400251016930067273113559341448459665120403093858228008952133191680989774195070254650704756038940812822982671043882724373885104444783455208510138473245185254936280056110557795028911071855849806658473829532490571446007854403642499950629721637734330316891434166584928974268498777596301780760231775480315432432483660837808205824670652731757) := ⟨
  DecInterval.MO239499.ladder_sound p4_52.proof _
    [(14364389088591380497713598952869178173915368964869043277780761240445664562524763311845447982907800954944161547546569694519446514193688189981514204064303511881941675437050724876437643111333883049581820117396271249676435397427847090499043524085526750577130334861846105427920905547629350422345523758878764035128545170564130657799584549765934026697666789746870048918325948122949742864445101, 589996608134866962336627052188716367529217762446436283288419756107792108045889525470271035536610960494535602616256031069335431204954805335893840754855829697387092827107904453124488131801879948529322531480002755262545494521361404408071299412159722166417725907852528786767582488701173903909853503501391791304628138494276366401541145639812096861437531197645846680941017149274295639485787, 3061074278236699017120190660882868689460954195356974822226308373008486173891320030754886405464598695271173422285564543063897306249430571607228178032587854089258785483334842229009081312886135103920360427788961379718350104673669451294945861254261166730143405455052017792018364091481162944762805377380572771262310769346246867439324240145266685743688186292084036142459066649684907442661085),
   (233261431870259033470408625042218217143196915967913333910545968948152018983824725175677632577408931742576288208572970006063407003408938349110382942474696878089797667674050643148671480073195327868782460051403683537897535163164192950470599513655305420007868971455697965442735729797254251632599016142263353910744121601632565457355058537889437208642028910211732080184632126301286193187566784307766917, 186434797834674023244657434466625016885095925380346933005981568612751877912981724788647523025035060360092431529000774432191469457944122022681433719846538226863401524962936411487489892995343911319305780465371696947270856577844475427519851782183103572564565582919571030351666239019949305741658472797278199421825676889934466922757255402020516801208013147197653154596484808758937679180035126473692368, 194937442497747653115974580547102253176556854724415641098835354726151375695194330253088534687848892468076771593227310422462835803813283186556204948680582000146903472424235134703938736770907311545628124129608511729279910411224507646546193258047280796792364846191248282839908636014821797091072396191583647250200086417277214613998349923429794013590014070050570088781601077548545053361541298605860679),
   (2975949347800764749015473238288620014312906253918638314030745471840523458195635843791295236422583151171788284964973951337356946549491235457950265580092182770669638644185538105290750742773825992949926719162076791681748797925239391679967095424276990357268356449970804324043507703923230617750560761214334136809147946274209504412246965316482272646633223828876147392443585748623604655662462378838931230123, 1970215304408021124822065053111555009086769243734063131169352226966436121922522593655681119734455777367277196617099390530633297773912657594984085666958015930428359050656337368331765360245382427764289243496092699626847309512003056243269458894780488268961397784206477390729342046415458009970859203670698473237406108503511250911741686066964354971757960665441873508743503115604015278746199819154969583844, 2305000078862941082183714457748192133914581897946540818272038595121391077495270655029361724045038138286387088710115326997856478189365812565732952869111199423428155721681987498685628487186585934056902115575081634546349367181706584292191047902254082320923603767018513520621682443379508005132429134531921523692123438325960149510959506927083601883471732645263849586259482880758669119153209406124837972556),
   (142830860765719480408528230091234977416432296480096394907827323707454127425212400251016930067273113559341448459665120403093858228008952133191680989774195070254650704756038940812822982671043882724373885104444783455208510138473245185254936280056110557795028911071855849806658473829532490571446007854403642499950629721637734330316891434166584928974268498777596301780760231775480315432432483660837808205824670652731757, 114049854720457743913770892279650816349876164697627590093869174181819327653215420754116984371604300522990048142215171352602265079291955472002056151091618523110640470401119125116548045121357759826284369111479333354423063667603949787064552324709058476849452876812851947108594786434804631174873592760825110258278521532717231165498250441054756444708038783455227017548342296717436773750902378450321884459805278099986635, 12704379014235480771047025809829992142910940560281730042365742907015628448016989965119805133981082654194915308243579582413506020924364490544416945045021588449985157425437200668428553085162609550947395478647973251939170464762520405942793408469559914510421110708380758311123165985146797681749517530497662422725118937653594138657018314409180395950474346743871338354689776803734635394564432885856325348240949453895607)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_60 : DecInterval.OnePosition.Checked (Nat.Prime 155088613982668235672205156203531111113708293545251970702535143647529612373560592013780411456949673629443794118386103205359846226910791075300668237279066458691391027695567535739975008412373579451582917141726358380959665340617129028046850795397544323988521326095148140134309343022588568887497733302739525949589264692128076363630135538778970653968180838332345491425393715570565368117692211097433439025677839687094367801613245841074380061098485791) := ⟨
  DecInterval.MO239499.ladder_sound p4_56.proof _
    [(2428124633017231166944979911550994616079349040161638713433064503026720166228610804267287811143642930508804623814307046852595589876152186264258576826161316194329061980852661993817990705407746006314356046775558717937953940803859353533365794803946478336315531054145826265316871528911091707475746524129132426963665455553415921250768147053996611841399097468316169056199279849711031772633374504180338035752106631503200937, 1385187184203136342061779742745813305236999657604858566567315853215381247807159472103497661759096157590889549920401239274309693834850864333732539162093394070606433372768726468704421403655315647411887696501428618206124766143869360894457929455683124216696256444494401864683734755762677512922390454992897216134270266580265870625712556024226909595434071619508591386529283741280134849149122316290650305308105946520028212, 2187485889633816987896366680619446448576901278897014250195498476755680220933637961836900200487750243450196272315315796393243202051424791683226647479356022573850627844904623963317287969311084866346947406957254466094815596153976049889725876446497421546821018783837215444419840045909623447022666692276231346868106400159781710659122274199523537257816507789511808117928192754364518776767798202797764161120426536097746891),
   (852210137669607806283742847428984923487561541684849938854866670854006320150059554515126799898749506691891460726994964117726381496074248330840553631489905610837356907084845542027164197641570867358024317924262183247158397203524629347553026905708091307104285004037790688783854740069131035278510397988796857849821935791765420703070434061090439710266140279681302951404796181163550098995077546955289497182919630108641887637981291743103, 406445907736089953349477449669745178445118940727313149411096810180307318112756591670219626995119755626995893713628587141076647667437975242753563081015128943819488380058681508088237002607322843539982395889220949035134516517836348965729318247588548903007005289315811241161215251095201095560671995271107652547616532224936013906470936490240492948817930314279522895029160728681804404801180681829510968909028917623473251407195931465853, 388791299632960461251408817152380664862110428964934673300449711007794823120620865595885546193328543935356206037648081201901715475724315890251957922805700438586812288931928679088718482870805243597303744696300640878221499184114297226580846165638916511366490916995539631765448167679838147909732620862101681297732141067932302495812584409746156414615637942377097090836526406339261204742959955358542383910927727233248207275223458063354),
   (51696204660889411890735052067843703704569431181750656900845047882509870791186864004593470485649891209814598039462034401786615408970263691766889412426355486230463675898522511913325002804124526483860972380575452793653221780445335559578642799183939454013177114462907095366732898529885019360954664692994205403755830014791551310806573996532099961422603658173402368498670768815998591812495365940780155737992119102243089712297427118740639661339317863, 7616899650230552347197211982560363347762387711522382533877492570409874527357619037662180056580832594584586186589365639944021924352627281429731521702214217584027475651105017406667670211367467191990428803713369578843973482894423960115807543137955753907234530425230338878079297206503617565739400876883109970823235397283355966857147777850651348103363641485250903999277281534240314366855558334233008655500441206407643436976086258266974122499322206, 16177001925958366212979576981644347151065725820202230795526306083957037192658689728794111669576296786688359923057412001605880071252896456209055986650502744806443152015162475535016688824399417013425936055679441621075737398416573298191835627995252181620639517830965153670348617944454188934647660718577530103718352677361145159601229833528084715609854179123936010854377882917849450372940124337353334273750468710877998164047019177197832790638724089),
   (155088613982668235672205156203531111113708293545251970702535143647529612373560592013780411456949673629443794118386103205359846226910791075300668237279066458691391027695567535739975008412373579451582917141726358380959665340617129028046850795397544323988521326095148140134309343022588568887497733302739525949589264692128076363630135538778970653968180838332345491425393715570565368117692211097433439025677839687094367801613245841074380061098485791, 38311802050916437563624897641936759184779008013127969214253328803470452064247793678402871410040032271458131249135135350944794434533310207585556334513280528275349729341107071787363040698598487319165547723687664731008607773011643044227294935262855318255806159424993733301626291741637128690902057291446689928048780009982974071076848537911153335628591544020977387555533715577345793533005365049374641973713577868623694933931804646596222344594837575, 28364501733702625799857397277921252272004000357177915450116874557402071920374270870979106457199604925412380122413562977264347003893642311592446579603876470906466834574931006301346653218622498738340152590566031597753320175337866014395576857014932193888157030632821530398183264795102333126581799200435343029021359233981432970942237145050289410671506604383367666185051908133830304913003393203932401895357993343860155573457377890331854234102727178)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_64 : DecInterval.OnePosition.Checked (Nat.Prime 18530673770622689610278837944566282543981685350750137804553216998203973540061229953225255511427248487364547124185360592235944005051120884463311443506235187582564836565767853293266388170762398323563352303354419193312646255559618757004598575790015910586978209655949057558272995375328209130392604275894340387739738972270668191634836319431284672937274512654844618597577025302912137539638451265962217929450333106342490639760865339948721297452922776938126665594073715257887667) := ⟨
  DecInterval.MO239499.ladder_sound p4_60.proof _
    [(28381216358828287128013543585246193333808617718781110638563931287497919064361588338521815296621790274188214323664656886580851859524674766780022287422069161940524558068288859040415426539464365039639673836935923583715618757322373805381540619110396540817962847396772183018227927019627209941033588983868068420503674617604770104966067914244531535777151757637746267360411220546743791904539888297675653783498655960520543083742349114911445942906919808673, 5658368618923521204288683569231699937805564361199149149882799765173093450858696132684603680017993729415169010811892520170938574136739379214029970527973790083536294766411588163086991301377883397681151185179934716808782018472575776323311420874276700251371029887383469449156101270421950724699033773954994180784020784137511440457641557657879778332702728658242630447602349171497705767680937633898218650625548527445016218064460602437701009370856586521, 19666948404226140293791412647915318061648484000177223467830990710828193865610160775162732285594473025259695494548367596266780166319601957164517092025983073237570676055621666470320978296051357684681953002514488812314755964500732618202960927226989241191336979226362716109307927263974008912678451880447741948330436998875497919128495824369438717911721407767207666114485582355555262891360701964842719700847047873757868627354096579305195321670003967095),
   (32411349081781903900191466774351152787209441434848028349240009530322623571500933882591913068742084493122940757625038164475332823577178583662785452236002982936079045313985877024154417108068304875268507521780824732603236620862505724012322537046180185840399638296023115325360416633666384693512973483466347010071411311666872071492614308178331131519126883650614828549069803370166759593283187949241915985768909752526892509321897882209554751126991533879949, 17337843590068096479865118639816874261876188479414351280225671324295677480605363398039094671383951881450865329166973234616132817724130975919614910409235250449338257624825393712796347690476597124095474145397876551602249307255433047780146789000921361794441777768134543972842460379726939925589552835505066573270740516846052530844796433078692374522508591058064147362991634421695736898497957769147431584959642706581049448872882071982212140317543995651641, 1192217400168353399084488217616646244943980900419754806896233185864067470785429990330700785529658830057599773125523448194656494356962603563230090168596093378597798959464367070417578339678206149255388918044223092009519156386454008369550074447149804621459068398584272280561780238695951379738397322451153167834219140473391506914275734077230532257537374582821075438865061609157391372425611180306776986566546753793908061408139650563201781214673579182308),
   (28788538126816649809843665384181278333266318909026455132475358225061281999172845496931319393570369256819630931500741898602938021889015870295293945526871513515415873944969791633902532981396862029530494825026251267291777244328978105402060677316870061429501762885372155713074871573008773031250517618450449855317660131647975557059493488512244714261676261539461516489692321666643316743470818013197417312645055858910831539647041905979472214378307594649253739817, 5447489453734399466016711374508239761877507924629308925559177603339883678986423215092515826660384193065728294738863741645085222814844704405995956396671414778212381276722491389364026156799466851005580850939905528810528438688203363463032676084313506268206976895559426212703446621024124537556955291263634396280450555369572170415939488457858516430963212007693252228926642735953860851597126361973023310300129735263118812453926747982623375692585563904900207381, 3166044734464579513003018566094407348579134093280967086482751779247376855901766197714402251087516391656151900682539725274206703008992023387250378996546691029444260083773770187886905480560381560308297063942277258987721609884969762420625793401945146295017877639413530914435819619518630285015903743034416151530734275702555628469935783400175786570925717543488156236954476887004331557633275388180362780247444059706835566673767820004518309578171323035344912145),
   (18530673770622689610278837944566282543981685350750137804553216998203973540061229953225255511427248487364547124185360592235944005051120884463311443506235187582564836565767853293266388170762398323563352303354419193312646255559618757004598575790015910586978209655949057558272995375328209130392604275894340387739738972270668191634836319431284672937274512654844618597577025302912137539638451265962217929450333106342490639760865339948721297452922776938126665594073715257887667, 252977419621685468913676578683662388310603550339220222210206047142708574120511488263447624150197151212242129236571915396699814431262554992038390443461057500393751623376663944567019882937213077578612474695526177025919333411030572560760192305571576956287893206580577957432848717709354636701552601891867202930130186121433383691953883374389348504809235821720460215579417750406290419217028364580446891030602136064470449299453189769818798962692704816149111702864744065222270, 17484436212034396789235316749316259404068774046577592171271391849323970831987543047793808780866756815348800341830086276295094958140563827238744082404834450674857851307840329164568043689328397379123392367785824821428300432816178236826566690932462483851756263506488937940122384738414736371831959814138353017227599523313471886634102929243257728433058785825059221485936631070852073459633335065790647740553057669001266145903283528766400282771575689538752570583746292429422931)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_68 : DecInterval.OnePosition.Checked (Nat.Prime 195249933251399540998541234766618931643997301559791486194398508845224488472191944008733019110600337222673155327480090785577744127702827283545370626374883427277713430943129254620062451935373532884868607998873268173463845573952696540048936950775330835327328347284040158965470645245453564666876866640965533198168127254470179903722928266744197449220750849604797812293172219061628430630627698833048065761889329444355620730409447811985215478763020884104820348480075860648090219334569988278829369) := ⟨
  DecInterval.MO239499.ladder_sound p4_64.proof _
    [(55592021311868068830836513833698847631945056052250413413659650994611920620183689859675766534281745462093641372556081776707832015153362653389934330518705562747694509697303559879799164512287194970690056910063257579937938766678856271013806658614766215609159189303754635103821568694942068098826100798077628979209374828314554951058415928705570552029590676554339102623325632695039003334706377613369978851268142087543127922202149911065899588406254871063413342480246327512834611, 47279613079213069458069326895330872028470151023966716572436992822514424975303393966875398747742401132583690143263673989096973231693477629565744880788517156345366230823105794032302863419037942264087012539102207373616281366181943775054896991826906182705518398832629744421625868716291875024694430959905450529048846528956621842165762256964194166229857542507294253548070764431788767262490440937722615684996166161274233713172597557274374647163556114409171908373707782325634451, 111038737423996619815253500257297552909926133503229067861881657650423294584706295595168616128858836533094903130716944782941518271311895808232172406160767871548318422442750430211038432414249171320603189471353288269037191511847642941015213315386233352755331015600158623002951581038537286344229125317535715204755702317876020914173425618049973703251380798443137596158876366468823105434722080475338070382091434865766502116891685036208578988558267969397573246130160091780276),
   (196351019273518019110514566860624329836029937976548460177045887312969303630488792584374807399083124972114741327868080835332062677521676891773248055392068047624857008250876173495450649057398372636477281006343425772340799723909720349220766004165386489416198785299493047629532341670363186349786941887929110458496913566948750998570297359424985838388930024998843222703983608138276840556235731175728383350661121166832148932506302140694087616775465753755209340911160745355736493639, 0, 38104003420685300083140722966925941596447601128109177953266811811279592552943612598406733606132124217641708784529059592198254298902217949859951458074304438970429846653646577458394206644652905977120367922674213907162605413154880629257959128203331377195979456469853318731468161681107307001328755872742709611742532078555912996744201515302281563779988619822550485276254754971719605758577505113510178478595753733903155475529511499782025011575200744932216090003618367055898148730),
   (244870141540081415704799158390152044235832279770305490880634634251553270434797095187144159806626161485224182368949595082065956693387993338437984742871669630465149674417700679470870486242077740108441363052134911654389300698886707886394614166840657994666974851976472269501046817064935807171592878991239133707578367387282717033492939323385400752884472273288659085901365979359168145174733774508534397181020107171209723394146513154218925851279214578144625298167732882131583422590995117, 158237761300122661149220846252494459831910542410843291375228634187310408807592099106480217053765153141611427671861022985154115714121103683253398030532912553733952941586468694368771947342942908836117833026099589173608177164134556070564649187321188678331520567055648279767588807352361338926040130064946766991727324900550971556742299117406215882315464107161187995341151766697828177161711263126754846343723973170100831248734612083674984969594982009788665738811630398427889199199054099, 56031201089684183818122870215287968197866168061991327157026408967110000691557993320175191423922583067156868290727516937057228825415607073496116663664880033421698555769798348401366742294812884125760575025787322006699181843266165233382504202838562236824149007888625354065876180556864093713544588071549966429206153633950510206205314897424758405666505359054455446834462716539026288401110993129674400492134135932179883073955985227368955970581423603291943144382601043721455686486224739),
   (195249933251399540998541234766618931643997301559791486194398508845224488472191944008733019110600337222673155327480090785577744127702827283545370626374883427277713430943129254620062451935373532884868607998873268173463845573952696540048936950775330835327328347284040158965470645245453564666876866640965533198168127254470179903722928266744197449220750849604797812293172219061628430630627698833048065761889329444355620730409447811985215478763020884104820348480075860648090219334569988278829369, 92009781819732143849149337179794136723926884678557530175417734546143145485653035751520275248938015821185385031621773870344299581544062241657589561547685433540265035274606870794535537361406861489220860653930103997973430514991162776222460817875018842629466445058470226671068927105669520528942121952065680318227523368715188246371984367217572176501495408875422001198507996702767524028219478161282292187078271085662007102820470291369995323038280185966137051008839056475620978967846966682231072, 182694260734762326862405574822336937328244319992475280162244127581468511052144192599435077586845410428169361322001605960191740711371841182991572489667420857852479120620232047185052819468594056846079450341154083607374301845927767073557322798461791425860286631738870058871846700169772153256827987213103761531374985174841589622344787272725563589332036724692313435498412888165326813093856299842922147571349286236640762547438086557569537219508675204212846287433715160026333303964613126577577073)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_72 : DecInterval.OnePosition.Checked (Nat.Prime 23440269396162168408300070880573139828464817037508361408539957784261375348968739695588605701776325222424745001944743714658360796573150551756840364653455973912366178902153939800294249479956732036258797337159315786174096030128839174696294644029552446936312801609417454264737981825766766728287572557429912255954356649848078185842594180312337346013320394153619763228184428908515877836329348380038215648749321282538615876910091986422880181302458394379664042810082629504527376827122076495933246786788984416273269869278492953) := ⟨
  DecInterval.MO239499.ladder_sound p4_68.proof _
    [(18032389004655170442528872128565989112075866332429293140533417348578896091460979892967189621628463264540601114975195343699890144833295865850809942618403557252622398721253405595335044314533879680345253281945476212313081792406005627230676772495564152876706034340288536328221801975606476201072504792835713155946619226924984092394491905316049483228419450613894928749627507656896532655401259244132311585574654192173244260897015672697243865642173985370159072529655200052565979401137939515230251576354577, 7261695623455529430265463026005442243610603905737711288184634113484207947488104312437091949638662440227817614691149290037329383967441420981302828868827238471917899730050472070420678503296513350818979928932656447745918848875586112601910767038248903460030812372055413751086518082369094200371430810233413929957696738771803895878427037987754335141287347563995353583755730985107595396190964051554802402272054107376534780178180772303353932391024024959228216275053226160877809776493080006298499249274535, 11508048265937500509078666638415346956217669478649148121416881453705132172657785825849626935161000071882946734434262419950950565779859324313046495221613931277871844374918991247345236462235354239156053441902982325368476682594199558785529834466552516438820558631565447920712273927146047793909737182125337241429296227396873615637496044190085286086854316657156875796706634575154312762836692857481913648600948554738271318861260158934819646239269239588589141120581028175912162789761929288056475368146492),
   (22414259532786376860063388055807524466310301851209611373683037764283567841685998006958216699684179837823967185914167812218963450027786761252556758674675621665009641610517983155001460082965612442669149829458226931905160667960664994647731228211986242033323843337220507095706590954154785736014732611929462811102311996074749206453807588405993824602176985612437533402584769416927615857391476758118576929108617304158647292227637200556620818387439959691388997119488606589175995064876518317906744498597958701, 3041144457414291414090866416997959081751900722246072978106159265062932723727190008111454978619028979389095201831623244481974378649878804298626302109734016392460023972086437035694107283355438581738646685243799257764709510959151635760590522669934783870733673030920346301125685011624415578623593956663711520649641625603839050191895267801923647191927645806950074958983385754699751661162860056901093406840999350612759591491376526836416255056462354216095839578248899869208859658488830754359330658504613337, 985595469430302063509256494098442156363829994128930755350077754035238903943282024553061500939278023663047739217190293725144581087354958416586610748650599464123964413923731629271052615625717519943850683668319691666812773277329554558223671943000102061691326704613822437096652348917620422708061911453762673480434559160369495624912724560061302463399182731868711827447727580503594953154740728625289481843869997420795663287708312146762811657259063721307564232336813825376373924246808114813266926050839289),
   (88679393613046648488230710866782457376364099776444093311062694491882657585590292652212062762559586353308963181619453684686185984629399119862746625959822241899647325280728871924420032384089087097972947561569107035153923678067383362576116780148575800096520212161281603321547701793398140098414148984196636868629771688516335176020326692506434737337295583091077362316832234538978997065218414617930614963120525098000393545277365560732584775594214734326265412165373063769280647205899115436514252683341371786570888048129, 37917952147078458219343261558511733491706620623876814424446850400284385541527484462349775435074735869915148193295670629920424976860202520286832187726159626869940536656236580592990962061204515553250998989740711258017550590573586448180329665819323940798755640993401570425673616208208849277973740139276855591166092446564651080616421395146081784321612957708648299231164331823578618567049989490648925267575124623319094618245378203770025179919591484628387678521127750801134985213160374390078837206341893635550727305997, 35353035185943706059700830623240445508839832840880056172053266607019123531655639233488420760316038323198891162786183472789860091183197267722728333587859825893127996549336365274615871883898011693861903971841136222631911115916026783279820142270646960788026276617933647317029433494726104564431997611558466178584192615187905074528555871171523689087413309170408154632971798097484515370918990791678684261287095238661279576005101013813768760689640746016289657419662683747233484831819117088520730086131233761764163423217),
   (23440269396162168408300070880573139828464817037508361408539957784261375348968739695588605701776325222424745001944743714658360796573150551756840364653455973912366178902153939800294249479956732036258797337159315786174096030128839174696294644029552446936312801609417454264737981825766766728287572557429912255954356649848078185842594180312337346013320394153619763228184428908515877836329348380038215648749321282538615876910091986422880181302458394379664042810082629504527376827122076495933246786788984416273269869278492953, 17166555856999768218927197509245457372412905513318240660962358620295377816883040244343858097545280305972830520504307742209757299634560965856872588855068701662977079610239969248698723146117723806498079400115898656695308880045474831213417252258737283119568360572090755123419194373378540709847401703243215437112480016036541665836667550330600875972266777379891251303657959224353661390509443929326916111644848523546031718613421012682228297991620458399933058760250997937271423093806491683684683847687487052298240605414007139, 5457710812594477267542331036024690555414899841390153209626833004453871492961925754341490473175229164046913230284730446847872624203883732565632852227718053167514436531751969960058631612301435848145225469590924476771647333569296618821935278776834462925669944796080970010784338412386606568370177762313688613497234913232882249258375586405544107488366295204746495097682834803176063096402292845201381969923435545706576649891837634759723644769287611622943093758184588089128053112847722004416449970782116266832816629064382694)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_76 : DecInterval.OnePosition.Checked (Nat.Prime 297620353150683347424285346192676449823335187120767606733964354793104535396775867942546804996714999242939583884613029114705216528730025999936585722621530249943597397338290023307694405466483541887464624391067995381128586710850989308208430789852756026799826536312880860250248332444359469753934534786325164539096586643469961872554307628016770496775654145891499850502473914848889105153223998033019834605455639148559368658511893141683502184353976311181142917159140822072540693140030466243290497239047151553282735794567248135323444379239137436503) := ⟨
  DecInterval.MO239499.ladder_sound p4_72.proof _
    [(2610073997262657452264212892551819119899557377126556042840924299277504145107669165103791244892793813516995355966547212627208474698420313938124174604162322695141974020754841196762764679593182112237417083492689812790485592954846242102432408612690664966358430459209973455320351700794614711828391437116249512048826193873069397597422698448602486311155116202994180636944974307859747499473485865837656837952681777692516745992536555758490324335650286429115256822078102242443532359630643972771208273904985652236948271791266258682101, 2145190716993756911614811345679139589424291491316176844940834214511623156063535784478270287317459698969463483059399574915196110314467817728354304108963421687482515188950198262207700804457839460643630047750014481664028045258952738578302481585054335603477083471587766582452203239784448560092170281595691893081065313455944947160982936885310177351369649309800927155103075606578334138320958076718061090855915732578111091127346135034006575975380600406511149102957424529520463251190988394278984539311052931069430767170938402336221, 2405918812917444272711789798063414646378106233151666564610372743909742260143971869672921739371485934895027250631922950141018359399390370420909723802311208970789214134847157592865794717232455465767410373470053255468739269325116396732340866900553365833016339352819498464739981388621057292485717321872619360558851028342374807844026783486399935071563550158465375609166338575945092750636002419835239509371445110458722100343143572346795629343065819803387860242653694801859374682322547075949075525330918114752109108531183287388798),
   (6150461889517638425553863714821668232343153789297084709143724928395087647664355066063857010785215911573480400650962781345558120450547977213841825010835430393158792125675371950970075099463121311103841212888846040933509546777774239969919005492019889028005929003857078099355195804596902523850099319586564516166898473598679077168561344563371211948492589100357256160770441390990310061270613080349976589747170038296977603243753741776947611279020318401731601067893307797120848581445363003674895459050360472576902513391817827265762054069, 5759789684778840447163929784227750462026963713406091609141867057370744046907015434513200530216059995059417226834222146471063505638289211361752820905143578242867218362081960580492085508362994948464153872448825544827412864313731133668388464199524146282592414626933606275570620798505065435749429655297836944772399702746245054493574015406960099280474589307089566698663597002963641975114648214990238771668685102226278268420167052627480716608311183723245761987091544205403078667621229686093576030010171710307946918777553403864125893122, 2163603127720716148230283706272525248601920724802688848931721283311136317351964317045456402907824136167807187122074647169847918141890927680023804602926775872370798281997710241890795757064738512446047709119958752913577697919721299497369206229825966804053354337291717427974205069721580498819221699820313120877748693282979127181698250800453071121887702809670670427612680768852983860792298927219128104841351288857849414345005871779638772157672585047042224793429047942813487355373848171474648579335560863192187327093378004554045887175),
   (750356350521151887917571373208243524345864762294244334515534441264200693015051318059790555315796341211964608879417459324158090694966853220088702651321922507965372639332395378018349162134500799954668627972439216993888164706888457276330118670026426461416723338470563490629122310202155020124430435213069379796660544656841733256475626081960186699199353260057566088872098850726385800679371925022796848181026597494507515908873379160130955129582064613900526840598014964596694657997923046752556155197925527686346312571842579005004882413233, 469719747687190478016396922076044023540251963022290490348865190111903630837006210448409333866012981573347222119192781477882435900615222366666844819128985872546017298357350727203427452868991046017101112319727673034385680281456109154225182617969022186612214666455475123602494666710729944628486435561222522845922755992522933256071194567884515053010115581070197433963993581011860573990930544543832577746485905431528425613616075645548918048182173007864707475293371971549004268593958634551671503099515088326492134086763306549771507386481, 113912476933128441178288777178081007410666630845878645228511872568186554610745557617728932452664996566271877732084338243700843601617454518264845347030920035638617725202150154387179593381913348240662795082536026963643993290054020245716180037522321233740654880294646361823783287123766778329042055844493043465233466628945850428535248168679251014896108935670012842221161253929040601659086422050779555383707144444310905014487725320439665112152435248194320324902833950938383113004666444557109000627295038582697111079082693050225812412835),
   (297620353150683347424285346192676449823335187120767606733964354793104535396775867942546804996714999242939583884613029114705216528730025999936585722621530249943597397338290023307694405466483541887464624391067995381128586710850989308208430789852756026799826536312880860250248332444359469753934534786325164539096586643469961872554307628016770496775654145891499850502473914848889105153223998033019834605455639148559368658511893141683502184353976311181142917159140822072540693140030466243290497239047151553282735794567248135323444379239137436503, 119455595631114754809277739927053814918492439260008269968658649728793073998344330908232929792214234556104812004338265247876789741946739590952884097246823831913888205700659788808044248923011600800754803028020316232471706089014063046804127889400175576549365489723370129446869749485467850452687813921713168753323619903864083012690346897742368424763454342451663987411966808944482059177032769379668674304696700634942356323995185796238975140956264133339331754563131605465572268661066333330442058913923544187943240559964663910628643507698807988139, 279824130458710378145227322690465943469260225439828589135148223737718921837602991747697989348713026245847167160090039296925845780673590887180720183014578838328209009867520915763637696387384891780401251424776712260629273165122530672537601205673171815299322141835015946197410154952983929158574950291650922285833471501011661823725647459928449757974091486390114997181027195452892176773346957266841352163245665969356989121907434871849507028399674761944072552284644604673191502590742665958289108560918219205433398182731768261387697209241935006430)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_80 : DecInterval.OnePosition.Checked (Nat.Prime 1745823117449026243094606505621405295956393192169827263874168319206737727382592695766491990168375580458592752110581259346392379938479501693380599058317931174402027463187536326471989394788012958101141278787463546467345077668964324408437963007528884578811424651331565087408058706492826344921840645445660400579124999547396129629246597141455792829787428841827259353809723461218289226941665072793553582146211322440957965694530288373146203226502760059725590012901411286968873414528399011600611897716872489380753282150683115179219118240696608665791132806360720601) := ⟨
  DecInterval.MO239499.ladder_sound p4_76.proof _
    [(3190891675631725756224014272117505462636964885102054659689582001296696517471687554989956245204725360418291064741712015085915658525083135524394113400642620723702538012355478403099926106353677855331626963250552461211467592003795543368571151240357055975174293435271568898163136791849726223879447581671555250820066987999219944429842634300735556642013830634850666076433505560641528604807361325803581444242821956157464102400412607377880543716868956830627607945820160662924217861953430118264992354710765410926257304809489747879061864149886780548468769983, 2215949823956399261050941363584117374966937611912036118964448270816376405328764314114421250034156273691196214708544037206155409304150249884303275744967066850880903375643749938302666302557139772978417885184422186132161657912776149012736772599924712241579099185450051952186262994477813201904726457838969079229498167537830530206265658588612303417967539403631407936398098130270250993680487172322083199505007626259348912887548595045679613299368909010317790162966621496958573102799299850850334927633656135129153873070610156883211540932289728715688534370, 2299646027854499375106163919995782629401597191846620469410599222076083006930434722828554746814589735045417093757241107762917460603666003892410033564457441233315989972406973725048840246191682756550330551974495386252734181291723885851861558626725154292443735617719121163970137421036318115824072498251570758321835300477389503160420267165305558112228730922100314764162278059674402959379049619084175037261449322775498949210736639603153685014264714964438649356760006380764825192961219272689038181270296016768219970731172806727975934976762795761459524973),
   (121253883674005578736512542340465207580204665633878077068204116049274467663924127089618337317779563695895060460185056573264795023953159149926976309224419587500696444469508179317797192041439758502601824603520993526035768496144230648005703747133568127056623150540319618130199218127213054536769213385051560321413554390217452751985711975929315880957602032450343891178876447285889137762403427364314474021600251532094085376288486520979855376001578964239348233285953395649843462286509919432349204218157610805127977896339260627451259890610151260000999524659, 69229927588549902224484526854739307946449136612870357446725247886784356184252252728101180969611637662232272660980771700388581460723749978510584666506752524493815462025476775359295823507189667454613286505216112513761892565349167774861120236661289901222787670876539733583068904809490714978859034224271609335176118897289223660188800324161253997702306272306644586336719260022827083188046823877847488333894583778754347018291091042475726498491962807719522374894263198174098444189706846451667531703431110502426803889589250735023617636766235656559639821836, 27098686186021220719061991143582532894321941071227161355015154167310835279872846317884983094849766745527256668694948814768985249603693068220999952617618389335968127650338610488241729778267148412883015406536593555754893260135829114561150037191139551220055565746924144927839771927264006686898993104294252737160085078452476997067580095005939375405431257266110765811971947133378068585939251566035725940658385225572193839090309462302266764788486220321808673193188381456260437464045216774824369738951662102568510609374254217745316478408070668946360406714),
   (3880124277568178519568401354894886642566549300284098466182531713576782965245572066867786794168946038268641934725921810344473440766501092797663241895181426800022286223024261738169510145326072272083258387312671792833144591876615380736182519908274180065811940817290227780166374864530826590546368065450386429215438711474080207346240923031186662377514694705301525261384577748189195186253722983690818649365257846504500702557842247087066109004023111197928591533043971307533279370879979985524315637889374974612325640257983488342598990215682854569399282611129, 622777269981173002223793067621475351089673541155662261743704956350199158937735799892301638476199467431330985462349812604034449996323075550350242170743401435229768558097557145037833761271165237919323748760536522970632821272913222171382640354440532451875363823716454241525932075182732541336155685811709999586852050593517016391846731198169032082280437407904478157377086498476949435981184817031211442183737310895155257895780015253218689004782990462906000155000442245841359980202853055400383194643114568828854374834955256844476376119726948273439966345375, 1538166024173896813594525085973709343210987146848517312788596751227042415934029545671277274806787428409969134254977549046492443052055227650712304442855478969413719526567323316628600429807774258020729198477088078313263598918589789043684307529923145469301626272460808828684660098863446687646368723471597107798847343899312564981313896785402728516638544509053537783433827002390892399494008947018797108429886014168052227620693358810239368737814262746533757568622557591038002784244527776318706059772605178979733073991830160710987632598068415442056035920762),
   (1745823117449026243094606505621405295956393192169827263874168319206737727382592695766491990168375580458592752110581259346392379938479501693380599058317931174402027463187536326471989394788012958101141278787463546467345077668964324408437963007528884578811424651331565087408058706492826344921840645445660400579124999547396129629246597141455792829787428841827259353809723461218289226941665072793553582146211322440957965694530288373146203226502760059725590012901411286968873414528399011600611897716872489380753282150683115179219118240696608665791132806360720601, 1682510365365971239718088994809673109281427562196532628391520028848629503996762106851211942816166106871837431327440445646626690620526019877178439917364248554818086078050081131283191695794249725312725126051960820310144125406697757405543453199218003745859137253403456952803336065469574802166518884459870656701333140700743649437299929901180055291823578095133418998747334777553814599856434004719250973666728368916864924756652682316195360802889524452416016498171984791990481579574182698365650349065579482535878695834222802841587975567614040907517978840934065176, 1072093513205713255770948713788880466898928546070906139002935737074624163907324119878741054073854165816926428272338979711759631559851205711991142570665054399886405630506183517788251337640119187580136651912263458119168811557324876323894329342513491381564473772993782364678341807473084422865680468780388032457440198858086618146724364709735803063339827560608099979912222105404592341607276814833987263656551602374490319946730839040239254760511850751430875282455375775205167055506080920264294951695829799240473964662829259699195318172417818742501616789018862389)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_84 : DecInterval.OnePosition.Checked (Nat.Prime 159080576938324328960947660017286193280479863151910236591894541784269708944072983021074118924618191665518935496580870440906224547216279677206620745536047747045608134798988310760928922510925848279675550442099832190837106868078514333882224076342422554778359789375904795415175888119927635633674489862393819405779585702676693851839340227043821990901183141269895819034353737333573729943873156406363320336046149046451475272252726628320692769914498376163558712233982159995858502086128425593562623966590974141612716686892347263512049369075080772060543117317206409140149345819718158660221051) := ⟨
  DecInterval.MO239499.ladder_sound p4_80.proof _
    [(53041873878188381901400003470158536153611353280534927987884382658693619619822268646787940147821649016916705314290965394608970465913748737256572996006735353973068650278200230534613308037429277148900876301297547269809470220693309528650706296897919985198598615744798904136830574289527498746490613901580364693916013713441991267653263083234725135244524051621607064898361888927696140985255544483976477237453319083861254024425843144867981677339455043483588056263462433895125434764775774576814973582847995709501322360980420561283298453057175240574963878196924746937279897849, 29088537481316247160349564181340564153163692480922546334676767142142512320904889615555438630810992350619943145178833938853329764188374219080087547065581153085547249347594173891382021072895998637230620317831584422122896362218675322393242768319046822394764179152233092398038369554202099732598836531597215884827842934203239382434855611316904123031007256689509501439050874468919121769953147853454932834761123393134540815483873244821032943778176767637830366793577643308753031773270364586666410949134713066148959632204873921252605647137055704307032415212545591542671564768, 27723359349116436016811450905869667014802483199433415087402927435792739325970322618385545571579200930247264029647557982945507700299388577150030185219432682415377155986586045993405531332612807194218728846691934134490799713674582378833225068107786241305524846174465117432720490852026158702247073179745721758872379765017324496408500147262793579627012852022628411953908000790738876217450656569056122252054000711257850299423334440216657886419155248773603897282066771855669519167541960855764316551046798882292318786077877234438241825068850288144998251520048925849026586906),
   (328221206050770092424114771073216096011245524091232035131620996054220405237153884784652489268875042537315963483441179387086103320137504291189132462661822127912605777450093011339887904056523019543421262120882375793879288584722254404147539139777640543289461084678648806038158667802921739217115848337694712376380647978972505679274917325964075572415659578977942865424698145874599600104876339646400809538880878536252338333091958190163381735255556562938070192283581726508704573736222330646461980909808670710916886970749721867146414321314620461532491262468678546061253752110044693, 273972483782807313717416693432307448748040254652856141910314225356945192452694978164085296792132075602689031114026905296234690231448378011688744075272082528516533883202864945197376675465268264474483700915878061166871023071691226465476469020118100611655546158838598273720474608639886734440032577977618010090008704506325217830449622406146732142691160835382017610128223795232469456190023444207193393017113400609671216961897668186474812083020794704142215279420383679356765990314931941801128803724302667395749846403423000258231776855633694097070282265979148603966251221054798535, 256796975916474324533446801761994041053128395620887108539008359903695066330255036763937926655815508101791503305305892332476518694300023967444755217560444585155693942576422919602435444060647901618816214230536254719850160277850422673313857102778874710004688048138624793419570089227938414349412028875654740002740121015444810942298516992815333197407141013145663799454981267317255987348496431564450631081836650725988667286857828472634840201836115050780451157724771598860012927878532936622983295356533902694695756653542497502739743898282297309185628644789763234471169183054485192),
   (101909402266703605996763395270522865650531622775086634588017003064874893622083909686786751393093011957411233501973651787896364219869493707371313738331869152495584967840479379090921795330509832338036867675912768860241580312670412769943769427509559612285944772181873667786787884766129170809529329137511681415195764511545828614626314623456329123478113542752595641550490983126553623951686974830273319629864111342567414589217717828687065503417750599696480512368748147006766573198152112941976830503105042166314129065728834414744094144229788731018526633300611361224950208724730976796757, 2336762797680721121821999117036784948150654491089534084901890932048616257692982130821461326615195896850302037831480213418769699315385438351138645925001400949462412861580054217666739956737783370077041151524447944413118113659030075060473551259590728422709111143982442217805585898173205543743915485731561235756904741031383403203491222874954796449457321069404354272420504526291747623703694352057771836615682547560391204977012821714571590938900428441979935416463743917315037264031854925839894574394920808878859027776687315692410358561366138033391915080273804456812704637773006884842, 23669338728128525273191564407714776782388329046833567807425693270640843759932393495476694488207464280008638706888346983106151408353042162373634140799608215316723742183109935759988654522448797169865478061557967171150117424331141123319857097947259132816605238973796028447642593916975129020728397759846155628607641361704992694604067545261646439142520371168299149992467260831470661666884106655439970224049824239526341399451340587609202520869040904461321934461161151927696893773829445387060056492362874070109709348890327436951357731811434428106525738988955196170286049019230251710476),
   (159080576938324328960947660017286193280479863151910236591894541784269708944072983021074118924618191665518935496580870440906224547216279677206620745536047747045608134798988310760928922510925848279675550442099832190837106868078514333882224076342422554778359789375904795415175888119927635633674489862393819405779585702676693851839340227043821990901183141269895819034353737333573729943873156406363320336046149046451475272252726628320692769914498376163558712233982159995858502086128425593562623966590974141612716686892347263512049369075080772060543117317206409140149345819718158660221051, 129674070048589055288910264747246990516495074286470770148389891846640132359386351960706122444193564926991181828869688597399641683116849982781345380266488729445680483222955479527022399924598791046370981676258010147980253204037185575931656588008138353424466545419268628100663395570027179887818714873949536337703308925620524338325268116002162324358342782955900781460950580137260735992917552516862052417586329944188931997824467037335500959679652822720053773517849035565202219301531985607705542448662830782057909197911721643667405650379409668632136691049688420824514726684008387392049485, 46049731116552005202645264570209060393131641706449561866088705342539537220859125043868012676533165643316170178926383410275423695035664194177888911407192691213157281087496653582173706379914121364952287958202274116885717875878221541983226842038359783849048069760441648858179705547117951194583307433003150283089596030680765189011791737954256518111379124702172832727691407769404402568766726796584871307294905799020970414465610085681004685663881737273080972336878152854689897649562530802367708113834888511336518070689300761236353653462879565436335286849957487233330849774160798722603327)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_88 : DecInterval.OnePosition.Checked (Nat.Prime 3156692322223219248599271863983435428011483662175965138968185779637454246408764145267898219479945208210484215318868037818002559292754365462016105025151563652311363407476397788179625780818652514375990243793433572802401149171987356799101637127296871922545179812224227731326984459613348978336670149692164282902471937456883147216019430010383353374966565878464723238622130391418142186037241991802572353025415155041368702071589125594371604397852040526512811852350489858962557752392256522502059836913293237957813076808912361876093976193745073124428336148558974235039768861914282775717246234722014104602367442968320306109) := ⟨
  DecInterval.MO239499.ladder_sound p4_84.proof _
    [(376543725613013686650563111260916419494895836080571530013014380403366401070620750810882439494571259672283320320406920333625033503260933995948071304683825017256954455069205331571118759583361482877992027896450302795711431956741843428299224388702514187160377621452766650747721327179868713544907534658737885998150697235557801500002948102169706451711193209352475256758372659238015512656457179247392852873265580422041137719096952315708652776434386642308528490821666465395348218507207593161013231497871658614141437302807971607575885204179650037992839032827471813229007750937581211040461211323, 102095417691616140236352975490211305712708590135174461422538294436573779142084745956758449619486666963945990383947588776750355597339062429875743427858754071336838614719446027552180119749832036011123150333787397700269010408457221110050016493489794277252626687141405594265274417556244207107955290987228230365687322117988518781174510378747227407322685122337481536452250225992739160710894866514292220474171533737093723133935244657496451609166156608006193006693545337734700286715379035159841279996138305053185460015241000709825831170378097572725128349009817603778258571819723363053008856857, 113181423240441008416086818237797359584886868655269959958074000511798880367880728300010166567453323255116868646949479399497628244192100035569051229446639453530527266432725442063456881339337896022298441747802284941516855399398552648358899557987809628167564831470490941161915058267297397310059707095045224678022287780335997468913890546302021780231157803667546156334795039462774794982438978695755139636975107086027317674667345404560679779787163141864556720781251643199498208281801567559405926017371954666969463979441191299096853821520214626491897634491775241772715226230657614305494771747),
   (1490296953105914448925895606837065634898809760220920815116793906283210426791667083894808532702946921199492450748568366956163843380416261687554471371759130057708058277770746097783658083644532222429585783292362546533723955695962514832089469469185536335675350487656541083988382536658550423235798046681422022551930676339542222858067642777289121034895262959798720386537251016704813397682576861791314685215874417162466158034440694342305526451575053130277111537746637645324510001441118914787745203022460284351260777859448523893664464288855836180697560270211154981541370882383844309493161690709534219299, 894425244424689991437895803828673030113428067154897417415569663226399293137655062630111935966913489173877675443276709602292342241250303147294680838185296604893393136424295941266416128838803276014377561608865228593492279832516680999507364533707477085287439436653793044305181731008523650737001983186680298842340827928037255522681137901762675716067361596536597770296314906898073083284311244841914643568689471061600227680308457593155069627018822989375676382269804861344563919345404242533610116316134763941951215616700514381935040578527448614914706750935808636342551434688412171157603446428499224955, 1158398555298786453329439180530508453117508465092479288237709745205459302254674288804542535583729223463920270513017011861104101472023616420981294364182211687464890734821915286270700266078571604390055435309994480274060326578282012622935172540254891660877868025432378113434428334227318833468508206484535234751028702612775635829307172455808278938925542882286693082982542395924856879752969161911865830234441827089878684355717172294117124124587947372790191347838851555969818980048915084468490775268185188633162888745179324020287664326759319215549098038660171975933439185077780357948066030025087112304),
   (543122933372935410641541835121918525091403829324295290192358561596685063146540784221042020352376485005577993853307609506757645207908247681320385764258959789789610364748037156511602072943195471001033674829941764210672624314358984111747846328026173227593868669212659189350240074583850267748001991596941664536194060652143143737922427568259850596025320195224709637429796544481173830095177532036869604097476578848384508657267025171838024403746762551329991936486631491074976882837561031835885841253994143377412129321515783231740366578040941158752226538638449494081797049763073942018717750736124035208969014867, 247831082464763599313059854034333415990689488054494102303971062789273520769859158087034015914130507858766367384082968178170005736152252611492192000325931079986445479629910613912773297697674476050920391192952728903639508762532165168370657117301044331386154888266556956205394478137079077756347234814195360278369400781208629128035601400898423344949452346887164904309700279180922775403190085299128838744792650968667780212356794525913430328291491157917854793238060648841965576232401772238559416056004468346531427062857617776860645608057495259555657518607109139296520354413113578631198089441891202045544233883, 85191085335177856915119029718879890051085205479567227118214264634894024095629301180525868318830784946820994868187632484025562928966505695190410988466204887699363045315863672028781125541856215962674334478139434131969513720774407834873406797635554967489368610802276933475796585272527378150657402000124718769670880280219851636420003228949047280457294844564315514016806582697304528181648195944244838567346201999147883392516564308652548971040678584092623401756109243849572174739653483050839462756288394609257652952581527579240895330547077926972179896279449962915896522451506936592973187493234993889040438227),
   (3156692322223219248599271863983435428011483662175965138968185779637454246408764145267898219479945208210484215318868037818002559292754365462016105025151563652311363407476397788179625780818652514375990243793433572802401149171987356799101637127296871922545179812224227731326984459613348978336670149692164282902471937456883147216019430010383353374966565878464723238622130391418142186037241991802572353025415155041368702071589125594371604397852040526512811852350489858962557752392256522502059836913293237957813076808912361876093976193745073124428336148558974235039768861914282775717246234722014104602367442968320306109, 2017403459083908926848106831088732741167253810115910521849600121420746651577372235406260311536179551723550511320989982088611281502114126760301352879211661689932291161650090425741004741735653283623487119500121251991487264812342801537074363633935226374251676203403860569386723316096873170709913810711929681280190129353846953941398335578621215240964338892806454987916912872930337032653699866104484936756803377873452908488014132542194080829103626601714282536257221757200569937675323529456595693501150394170287606547831850573724712470544603724354736535210771719468827773479755700320984866696137523779070146875973310778, 244853735987480706726127239672291884280107247465382899714411866888765966981477831991104446342887679629788358203868207318297612516491362828861055877845424495542847512281438683135371096720266030185246915230025640843386333504035289794396050293012631674277850215565375154025313835775748483838612759505068492648406916255209059442726777722226424749852415495957115508902465745171495354471595526025032519552596729238939582220362137593424472868889979459689142935536456040668197855760908736923114471098327292756090477991909793270776783293773031606435272451579625981189243704745069278587606803720986671206746029790646523840)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_92 : DecInterval.OnePosition.Checked (Nat.Prime 29988345444845511912254628865646403678628637825455277667511606167025578162589515571002722109109780037332992137413208627348458099655266436672588246712940510514924169738336889229934575057913325414975465143292943201371681779239381643259196656798345975037823629515714836781317168871681981683580368633707474940806963450111662006599531805655403379250579013707887188086299103645106669151187254567633800141148373864504377085683694825289524999599612957751767949125251897016377660792556381992282851303334858224444166447075546952416609410124654935815786023198585243318775886883146658459762029681403372619353868763070693041897024651287859415142422568086056170741) := ⟨
  DecInterval.MO239499.ladder_sound p4_88.proof _
    [(230438539522295005147746846070790786244838307338845455144677561913534159987839782604556570022036000199365347718277366760714186828371068678727175666836064146618729528745777038537112681999761633549447287796920650814575283889555077046334419510292671650345798126292368624386869865551774475418576920927527992651903044610835598870046099130000300471875639482192378306314630901389696174306036180990592860669285259420877686258854519546470847540225740463185894844859050606010846598257926911985660426329813134157856610140709814990472039696805305025423389884624078427037398069381533387241645247451623361186245656761616034244223, 78203086818123192733268115320722503871323136188384705556805001599872583197123707544723563081099287593355676476968485675496990651047028651537884615714040187641310179989569401019901065122193249478217251991375571579572049474352456840274001793002287947412256065459426977402717708677307928718147060844268086255017989200385351084256405151042295627889167844797326031179099515628806334819807668565213190090194277055493803335580310331520365546895645143900576268159194900438302344994918105856919728485375018614480770590973954181739541193009703321789693281000502067336283300210424222692661124124988981218954638421767454960130, 91855999024158476045190544167356273465624815414822975762602665142568480128328084291199482529153095099316027715474216200071675299520450125475903141749894517090261403892618035506767884390731592264036070542149777608988044005800141575938606415916898351403920198480026642918542380720825784029578357242775668396024029268932658679392079388006549800928760674864995930081992567405343442665159112695376583631422369387225436565027146170218506897816944789967501374122051475132308711333728766606606000776937838016900860283038788545512823727446101411734486085044419416197869793200680555889202809581781897082128601036326514098520),
   (48260310385542222939448777160230098799437576084006847021320842365679389534361694105179278017285864691911757802162111321998784159221978490798825980512044962862342620277529041953594638130988588289004271470945672506185965117748187536028311869944834155683705279699015936002426375105278143515194332156648641656912572603111315889199883595085411795057359955348447207265406636343684821554116224202927182169263495860025892207552495810110938999373145444843680064841990067322372300457175528151207889082258933421925723029295656156746212552075470106362550014205926422761780796688035744638969231488304981096783966631311409235935021853087307507, 0, 26125124622586596487736891593054952467009329139711578404173038422701318743521382082838528120765714553387387577371988293514904663473452312114342000527526689526084802043920550647539168334963879561285024972512719433963035828138144543243045018043711473224378246514885541342704087195652490090389313613721750260337566609876266287310324203537979313392651696666368048890621840989971481394450214249158322526774310913509859066757493041585000700119109694228245259876465325169864450546102543757533092255384337987749107510328143547707226839331957226548473569854640352993978604314853609906391780307573765321528179586012757045150525126179631940),
   (554993569433735563803660937342646136193532124966078740745189687205312979645159482209561697198787443956985214724864280202986017831052752644186498775888517072916940133191583982466338338506368765323549121915875233821138598854104156664325586504365592790362610716538683264027903313710698650424734819801459379054494584935759988160496287022154783627823401868331961052122896557530886396875140714901329935092570531726867729431824257913181972475855579926879551329164540953356352733454405345523470951947741331589052960964633748736993326106353896536299006515046372192943505289975862227733824833549429138920843922391083630644196713129692338880083, 209367453748638506463530340797147323183664259198117784561634261726368407240839255556714430667675620847915697947090156659212196675833902837012792139471397420416852569799195346333861522104954491338297026836476971293697553190589527166421942961293088291424694864504722751045779661986428175343747858108241359208333001381800991401740890798993856663254672198151589122841323252999608819158636144167031058026161570216469405941329487300792701787048054581710281219036894910725854428852179865487496238999958671536324416947906027948296224148226669094315487528490388743811022786988942882565752958417234151366550327882009377389759395145732339685891, 111564761019053311753651104329459238872967200744679701896584367482697622411249670362930844204435843766677896165287347088143777143508515041608903787407395457751589794260347266643150103179866065276006005846842056010275181086969734417824733390093074093387641753341699233577784720945161124232044871562421750565012355763246101739208950942431529995278987029653240071810709859507379976751878959454435154032540492405713857140273366319294764657780805581680769942473632411729689646567451839582408768273031730107495440856986177694273167624019182553974348270747869685417885781582919851781404864054817855492781538821369622330914619749742880183274),
   (29988345444845511912254628865646403678628637825455277667511606167025578162589515571002722109109780037332992137413208627348458099655266436672588246712940510514924169738336889229934575057913325414975465143292943201371681779239381643259196656798345975037823629515714836781317168871681981683580368633707474940806963450111662006599531805655403379250579013707887188086299103645106669151187254567633800141148373864504377085683694825289524999599612957751767949125251897016377660792556381992282851303334858224444166447075546952416609410124654935815786023198585243318775886883146658459762029681403372619353868763070693041897024651287859415142422568086056170741, 20326327364308838214941946509694278075172190679388162097938657789126253017828388816196725388881197657566815251656237839331396097347898188172770059356568741014634290582757705214506863287138069216843968486504433468348711760995257412775532987821023852657795104407973257438808495712097574079083721032309013050189977315458501275541164583292538928117743125868508972996104571862394756283686396254218731023729246032045439318679892152349737946842975878816215916711534688382980832524509743479744793907393206950400284142918427763332502069878267226880054671454286672867704929727295510710820999404677865320276447657371960796205122296399757575793690348772630316390, 1706697324752688089471181187008601248784061935066602845558442614055180423747583187909615150810003350256129071025181692105194154658559888617410378937374780226494059830919076618140654820110731411531332149415067885867321928747266278413950404930444697954626795190273189681029900130554978091830327661943574590947370504577272922164234627404569900477533888255363872727626948014676865626048967476888919835733375970842770561454940602685127472692892652014062898983146609006928001022130249207980646324995731929785807216225857189607526116409094947021035820629296241907209572585183073820821287706367925626190153628014881029737744880326102018522023643497526810284)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_96 : DecInterval.OnePosition.Checked (Nat.Prime 2497339551883507008344929144313407764929430914424223448321496672813794712895317666835407974863309611356244266526947214834519490407954905070574215402386955126263741341809646684039737045336393815397583548625035502629586675771346354716093360569065664417155119070012949422409452122331877563485554814173902100184335289117386081951200944671784646234385004806384313357940562362922388954582134318945565541033469535614323510676083624451890143063364206482730661582863233522366103725999642888450868389728099440121628535809848879464143913717969815290501537304304965380005953878789336026094058140969373368109224188451549330535077374602095422669835108101639288085401980244985631648751614523689136029718008473) := ⟨
  DecInterval.MO239499.ladder_sound p4_92.proof _
    [(845017048778625777880012539996482460353288943644894419917120053813602526513687934470718912021391740222993442442033225047184753345741670475239232592320327836684758716835643893746927591064472374562942469253008557660389338409644660478067265881458777995261427892708554896056394208829709677314089446027531721262868170070696022936614276392388009784087211419747594748082656303983198451077295051878364356856440069278382612778359892812795168379463200713341612711815452167810276805148026853161145739555093140754765669063834190916758724966620488315145550766738838521481722512814373461352236850350943244899937293282682066388330583542269884845465175428219081785058698120522953, 285410873297574597240707317427344474853292338228227446479404899814611100824687750688304350317325992503036919035932420512146853248663179254690994081408609728536680953777381833355263514030092366406179284012616282829181871202386565507523702811348531908435957464461585203024730300113660317511602217407461966951033422872435094899602122234604228150319013251086539749795877464838211040995306950971732837753106704398866631698393025026061868723090133163584159205475941986129252018084094602268240697199617304452493794311299514200322244783997747159094545138127119878820571515982876954041450232549729322915107253238371323741280584835963895732814158010322957419974808276217072, 295388382656648389411480134069514004040248781577625910538251407113759549931170443084920972116449250976173738707146190471775366824398158242850787576061051119419062072904167773470001471074984670351870460512235883350559924754535601372570627178519992160197817360735984958131929359457858488326707425237847615760127477826651242719727102578403938276277978755394296146026412523162433074537773667448597867647369602976571498228024661492828767857062237171085816640574054406396769465950827410098897369562283032350026287291966470344242682506064855093915214295690135139075616675396786933946752476985223196537073026935975738450207590200332238727827833452914608981943196262718890),
   (502785144023282337838607461297907063910206921468712179850686432019093503275644321010077752652728085432681098253009768903074928240716293932767343392430595062827431436517208116779421916683361062864950769205540091807931656353738572984450023199467972907180549596161590163153554554253677258001883220386381374151406561192064133647285494454662674756366503292379286273763911291293131995715664938200651224522216164119094159904080733787707623326647291126004514551591232332434420625800942632006000513976947291777340540626461712166186571067304362498538383447324889658115967561665560445674784407435607095555645123758908452222999802019103140285130284658369384453919759819619789173, 298052535114100838677287136806571134808564035328033060835074201132826389075396253773525814913350893847288153542193727826512777247368185578457332498017309878863283342744519771792591627590624960334851676880313638546258239891834834890176957217080967309507003308038008908042370897675370456475635571983447025001841346605853685369715384915184550175961972571525726477267485511699561226852491360659264972407682383283558354620931565332721072457922462170960652284571731177748095597291051239355034828309161983864600316430096139407767635360538001486213143051593204813333814663711145016126941304009675751551215311303694923057211577637206078964849603140980856270688938629014840069, 157207444863304163054513060801551594345166982453856579208660360426657973168381458292855206443385585136704309892595589336389983374203578516725384920605418686855386919823344972697312209403359929411989159388025010188265249836172206973918830398819135924341905563649991709997092902424732915981387946646123022162143508401068147835609565021537114993431802875764579040017916573543914249757702202687066704826071664436131876894351103742342012405056391106798609894425983367174209138852355622957296794026760077053484911389774978491588703720017448791362105634246777083355721668033246972248413181477234142572512032330660142574925163700679222017947037556032991842499837076052468179),
   (187006342409183067756928416438811314180349855986060945199819418669743595134029703678195926062161514037239257055029506609903728320154070461935430854820997061056482357386177394182474250552079730204379904238964327882577869065777456601897569436343230674035983419500516856355408959390546878456540703202070411705791132929836195655419501507874847128387562351614089143961824975371217045331784341490415709479152396095803042291746010681104452095601062107833591850399322997753758751034823371286073074989965698246358959765690938402532194641995642417223588815579699684881718849283534121948996125698409492524523373117372796569448380321077973590703132551155667637401756684357398842425445910728005757, 396466626947439671106981897308397941029637337884769523184131314058229071598224326130153354722162621187528052392737119959591696267688550370673512497775116639222739415460630885449823597737610626916213267969434962002470049677724702646409863942812496564990172830674893858778400318562678444365726437272602833330749900955810134312259493591104023743034483070679980568316947596437839248630014467270702699903708541140653791142187607475514612895543617371427007933341799147474004080995540086959271371829580596291304118339343710551994476424482802298966774882564967498611401176933497835394393247013562473479367110868490768651412760297682368097105161666275301406340576134598919630508063990579236, 95686731058200751012604364330261556287961317865289465491716631642561482321429913238680599944716233510464537493176692992066401116905278995918244899010236465546148744555342641715373856573232675794774653482680626566229014321306772799097618150508322219687002511638546863896212666341490978183513453623259449914088175954611292196433326675377217576285979025757394492821729673113654632661592922910495268575077225479093749602649764411488513173604508926776614208921472706231864773530283971519021620411361929128404831566570894790441679188481525462075261695126645745184356007099804717708941207158580232305691343395718279426204520697575911990507026991894132797693681853550011447657774161692672938),
   (2497339551883507008344929144313407764929430914424223448321496672813794712895317666835407974863309611356244266526947214834519490407954905070574215402386955126263741341809646684039737045336393815397583548625035502629586675771346354716093360569065664417155119070012949422409452122331877563485554814173902100184335289117386081951200944671784646234385004806384313357940562362922388954582134318945565541033469535614323510676083624451890143063364206482730661582863233522366103725999642888450868389728099440121628535809848879464143913717969815290501537304304965380005953878789336026094058140969373368109224188451549330535077374602095422669835108101639288085401980244985631648751614523689136029718008473, 29580691983977562816470225369124557244240416231067092478537444907640605279093111482980820439703726865357439668681729802621871682752554588846632822067291027196014218380297555809808373282962302199772317129316601285375940846919793324051264923320075859754541865919768496727620525014918417389802141270801454134082505166054274750380140075092822334488391056229669290596714951841859514732961241213399949899098715314583738210569741829287197900886222801851360471479000091783853043652431121463589559100329861792073406895826032560752547290172083866883233759682837697547529990734801116950515646385083498052535822146986672594752578872334536338300743407028139115827723813449997360080637371033936336465168498, 2019564818391885257641846455525211876186768684552722626860200004615063485214758262143718692702914879878631471909344187564998668811674782949695509811299302011060631559384683238358217959466297818335616025088344211927049452217992035693303150592685010636422360056697551942734838061560936069795875818963430200824019109978974827960834700950990544207397906620610366592797686459409336539755682235555352224804330788233480314577511358723293096690695224200049682764123765171080966658460473726568837316943614848994307950469978566203721569337832938855194696371026616131184328167787691428092011484693549081795230355429722959995823076648187638115933279650665772744254730468740793678619211894479795853755147413)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_100 : DecInterval.OnePosition.Checked (Nat.Prime 238599412106639887432988046916078653661676937013662671786192030606488533939616532189711654055167108829513816682896277289097249747200348495214123661766000456243303325861559631079955664381414987020319088944665754705901787094044965642519028497342894488902697121649802259995272180324584937066430925695083533552366498427246049593919184701123964805871238235249688493515734386297194092258984551020972344803148813750185182472058911715883380076092175702567508075777148484572711318884917414003051718715981790050868408595329354247759112277993732542274692600933072372196937875654747189465113555248102317158796720100419891370385952944833232664613802653826384392916939623049205994407513085713206993867495890438241609551977284173807297867313730099) := ⟨
  DecInterval.MO239499.ladder_sound p4_96.proof _
    [(126654690453846425642400680550644216770586070023905774357245334016316010482015469549521392728970217511386252103594500740587774998358999276925685167158753328640455297077990712552001605991558762776452243550882456462313162156897708784703070665741697084830572551280787011411447219678150524258022302758971883404510298207563183899096813230297540272942612707718523363923395074884989843875859197048470222327127502665845110060685983567775567251717152855919733576186356630212037633544662072187168807016136211975360484573342996518974309963515442972197593933126470632707429854436334075924974455551262655860056372079310623025685667266899993311200307641214277920362964347622919691720056371173991625883785954438664207138212891, 84154341192737584894482198379207910799671953473808197418607041423992080830949506519419214423684510819488070110972019017114076604442943605615802400644610501136635211572767370924708222883786346518233349749234916780860791781969108933037936940606948913526254377235334982600832994466177364203032559974275982907293368827138486122590783299481217624895428019563605385047361084540400068543636596579313109227741130522676117916508355321904387402834533840450659768528931280319990920199798551528131130656972885910514168309151761584695637447387977132904222031819779997978650944128036926335145712982759280345422986197894832065856832757508932335895238309666811987402022575179346608523045822067616080271627479333776382954957807, 76921694825082698464401776964851694701148615352107839722123836255820558098183732301256183738824730765901436429627274162000400549426854819364410067961973600737550734465131402528514839198786956923072794302355117214556763042017042801222347766454458192472739368766271622478928042300980870735369067903146143124764656103645451785545824315180370491789418461195236222244211980465626588640634459717509969073498192286724516340210886141255874245421825263427270424609810198313874958590968406059338684591613306736379713614433124807702435871556335858718539508115116140967732704018306785935022149801464395005626858565147313729806051777186060060530261914173533084925401010368182149005499966337960494318823465846979862062753027),
   (7251703086872985246500026287804200632795861620053811868771906028083318617671143601902001555193492811736895345954027759647372209561318353258873229150976600117392644993363609918654350904172497045458479497528504213351720180819850301762032387819577551521630897654939908170057409987173502649910571818099169223615503685593073595934701308366760106903060623351932165973711924946597023617655940512094425849211729911557664764633556667080917608413116251903322778188554503589272721723140008222192547492906888027831725071118853081360444618636109264493327542865434833296920830727213323832565921920778031174005616848981486221798973229459331723248741756606636784387570458490269260360251759008493049578884601113861292327681540364103079, 6700979449698711853884663998067342757313418390081355598241006468661723525228335026010597545414927102025765841321950655961485697660754099886286426088114899467488562046147928180846564065333222247502212263046357568675290889133854793450366741105313712551194595853268147111498638270063195636129321172687451097377447740490626444606281055018454460644712711699300060974400101956676414255109600937348803338950140888033392275155593105012009338768466472895495713852539465380226756132079233391938859245356194445852391620838558019380077452706034772115468471446822696692140570754101842695009062535089495944287028770781329261165885352289775422998223253204214473159151844332459621747019369429712612442047388157001574341380510457672161, 6908015215162866973692727237088541993645191652031712617904961330938245396589144259257850854074588281521568552800644399878070754451977102850926806617690585407514617108981417183136079529541751466983142029324376274310358220680707400325609959914669432059216535492642806660068350832028620828477521156691433219427565855105676334763136873323401764945370349054787756650886388559185882200479604686022242653484127814174870374334284798465509300606804891697781366831034941095361497067359092021622950034854565139155127931920401105728450442254550591552242713870492365752011496375707445399655818368462663071350980132245786340022427849598679406413469815761856440752807595086219953316576381931039158430728049228810177081531439047326697),
   (1255786379508630986489410773242519229798299668492961430453642266349939652313771222051113968711405835944809561488927775205774998669475518395863808746136844506543701715060840163578714023060078879054310994445609235294219932073920871802731728933383655204751037482367380315764590422760973352981215398395176492380876307511821313652206235269073498978269674922366781544819656792449550526098550219896536447736639502660618063107921914704024384621054760001357133234872804796106708788902666161905819985960628780825216817612482671099767195949288934408546948616009129994349902158764307037465330568058092008680769750649772121150087344041652888618759825157756695895956618589199937350076441751651655343659376929178049383340002328109425179645242159, 680841698865774988508714213301291422951017024981311155124131330581893037424829708919339046289711871043884583769158784391801284329473336994747115767098059621066731741415946021160464561808398830722508700173538577524464467003110436711254942118346842477196225367837755158944611509560499748266664933292793156298930138274963164651078291923247495789386343089080523235349167353078797792391998123714113323074567702337191713063775435458155012798494964906751320210309959198266256233616658423687174230389865026567045359342098780986242478038823772240707812904012939323709924968835852775449299076393973751513012233952620342015239885900878143622284151446296732328521248210037051708168409161457631833922699168570041082226981475372943309327616599, 739305451576966551866359256892037746865442089938903746961086774367573650678253632919496634252936788849245845296225728084157543735136112938933508994719642222247944195623480991524987826259427581655760882379892255054184458796599415246191210673149461512719851502995421217220731412823995477299234203397185644851226961423322545713534018139243693946485204209570296318286493263709902668779091955426076010479512359590030658943596672583950389294120996831063567831728107466598597819679054943801937353637407658160657834453229593443562847671649919737871684726069066567098934139256669978829599200938457879570111520295154964976701061791788365440564587228931435984700208349744838948685143952469638685001699173961105322407549290517652825590492148),
   (238599412106639887432988046916078653661676937013662671786192030606488533939616532189711654055167108829513816682896277289097249747200348495214123661766000456243303325861559631079955664381414987020319088944665754705901787094044965642519028497342894488902697121649802259995272180324584937066430925695083533552366498427246049593919184701123964805871238235249688493515734386297194092258984551020972344803148813750185182472058911715883380076092175702567508075777148484572711318884917414003051718715981790050868408595329354247759112277993732542274692600933072372196937875654747189465113555248102317158796720100419891370385952944833232664613802653826384392916939623049205994407513085713206993867495890438241609551977284173807297867313730099, 151618919442452988333570917694783620317036795915595742861416213627477903156129761611105527019298843402663510841702479623307813554153261345126501798267208917126656395755616410493666445700838228059655620232337930320388589498899448767197735383919295024083603445001339420168365801378932954525221792178966289631019197558253954737591073971760413744924593327394099599244293709755931309902396033368109399289385702008309114845895173478943715816490340462454994597472136755452726378225657102308772884838641154423424233330553766334416125535067776076423393546873078047094199294290080835235270188161052406824258350230969846395868120086243405692112265367209879566072883188364966732175334657301696978565829183670365171384188731420692286715819773255, 175402366228391944545619035386005545025799823075268324093334885035002975993542054284643573002349339223942502709958100707999761910381463377995715677094469844940828838910977330671668321255947784318022974179072501011953338462736009368872414557145464717390326971705994196935955372143323224706167234464475549773790988982429859268942554705634954936600386383284812001946855208688120628644126416450980958351621058334537310217390942341051090984320480727338345875014965436065856303120694597752891883211897666802411473705259374975364750200121246953074262336833385166720926348036236487039633979231338062151366179817310319525748089548397402553115370080673277714899755805639149498215633577726447213801045237724601206644496221345786000256084553353)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_104 : DecInterval.OnePosition.Checked (Nat.Prime 562920049139553555881320530783375858300956827265121271524124979626280469317024891130767584879063041857958511328859478543032993116196773880420869857346420615369103959456098407996604550603673732419310690650946548109573383248049396311380832557910216421300090881157462310106190151146656608486474244792432547692476515802755689253929038605486590693945976012442899623086740597598143145860073644962786535032922412889062540301785731850687597434223364975815266745164208214384483293957173401981199557426508778593073943400718330342822372884023215441943008591927681801950171719282811086241459984197073588754906265800916950934920425377873610879567193577230563382890076173197866224762570838382093163916320837738591501719997853950059640820365262692667510316900834261679488187326559) := ⟨
  DecInterval.MO239499.ladder_sound p4_100.proof _
    [(15986160611144872458010199143377269795332354779915399009674866050634731773954307656710680821696196291577425717754050578369515733062423349179346285338322030568301322832724495282357029513554804130361378959292605565295419735301012698048774909321973930756480707150536751419683236081747190783450872021570596748008555394625485322792585374975305641993372961761729129065554211410278283092877730679834744612047103320668424887156042374753116107715592785527345270970882698191301163293675664897114792153560779405972615666181831901824764934645223985299702527618416517854391798986794545456373855048434643954988148946766583521062233196303205459197214030398259728281417060282935304463535329591652532460891769483087377062103751981692409565106513350017, 8303356737833285913911273134320464258513112604162130553171751686669263672928247959518486632328918152550054625972761571671603553046721650538203733603519085715413042456936690394455942089685484271473031347886394646631766757484841247520615372782777773046742108362335478931476584330205741954330741233020326722065216544657066071561318358514450328345760713514871810489366066875455376714332822979585143830128685816896818294210036690800661643287587004572195549162740976902243746769040686369420094277930957479183011228552700090819344125953821957102034806384775125642598234807549218899912129315886985545922649504910084275300886659322797643664834077825493174254485276114694830412307767891317863454495665454881417272746880596253245583778258508995, 7539671066145194644357765482884842459214980523439531167311273856377301969253940137078379560598918014658711451958154952382429221164500260553847846154817169862389491954420378850421079287454747721239109816346189926831643413035784117607778483650350901483802339822950452336942034846294029719121668113650762848585030665656852761253294591823999295246304686631959996896279471272056739878234765591031232223374747976631951226511086626673095335862097288285641221393463328988983202710672303341038865065569127707277576149895868849182527965860637855122893926132993243249484098963545619241712584664379273768771081412261439906161709416150784707450160085075557692721358818557999604094568918303212173585349351460196056576202647970426110647412971549484),
   (9934145360959178974348778645904340109451676281111482097991979653897321578828938225336633102911637618160343789211039057104854652739182419962577912974880049506104442202116282723034299510347182448382539517837535184921334116923554174732672299751741771311216074598291624571191065281947945356432577361981786549966902574939801938436916966720486017758798237354355878294961041351378095534812738579889615382822469527567327797006463919553869811059910178474888653385377520050964099390233050322105826766399991672564359688351520929177474936297010321953767254462897734359956496524376269405814837551534387246709831499406656135358974344154166440178692873013625201310261776852844622606561135240617689078683393921700297227766713651921624855142761856285452952757, 7455396279795926329339835845573399428050119115297055120757091054369210468661695334489307257079590900694598047418678477173860200447757672404587302188008448188898430484588088735961682494945740024623831189476203269451905639354408842474862844358342352630717530461100629478148615789400852923608534604179047434815604151859902889208752995539100399322112521786180006854089832746760808224966531712658507569603058981360734045680333383592626333368573397927114974227564573238768726749542724717237235826336573723078886461112717654341156356404518218823146850378793050461237651942374673280768597405785216239366176271946361701462593419563157752679573439692174040355028700707401475141925740296857320570989596925437283067292524620497690578435475081368773045453, 4232050004471560131683887350749675788718132385092503011486917987509887367582226295927515547861069526855304795087633872464973057158807064211804129669618791767569665182184084198264975317830847230874024736317092910647142063420353470454592403163351763220621308988379027921451897247057353681553643059032356709323919662677743767326621280697525504777975462178881763837379224167990283245908887624673421690563445695630796231873053015729763666768605045690973522325077503342524678566621907683932836204265230738895194175454874319974622775424895577183266800069334637173080437267565378860564102916642778588893535223010752495854852795573015436549255202685771809757457191877885654677482530608212530844094024114073216800821044130961078720043440609114107781711),
   (366053388260623826846803795544283124353075367606395892346808466286808505536688715727204256576088022953972347944848367176199684244133393810781070937298380064200936486263580785778367868357272978857999816153277496493981319540399124230549508901252180789275689916797849782199248373509217890493827610634304870793180426081381821827523516389716468782376197450033305403412724451715615859936913619706144917537942912243903347731409488858963640621020858745271521616941785830014003191571412373770719360842136484040365755846354017669726934221322467113815551566784633079864574262241114845333090421893720206255723003686392313129806585008966292352464418348696442066559688492448501733172828825952232591478923610637715408799325683840526000976882725425299623037450991, 54833638749426209511499755060104793857353496294418939145514038869158563231207165117142898106733522494621243101539142452025418267890553153996716609099194588173816226739376899142933370865527340097928960140461937026382169855298152947073233210492255345713186987954256761286931747336986348948541633721855459621486572539097943829117436943003707098245896917605900603934802314801379539007801813476243290330278579661360165413075275574640175253803724948645815525329533872743796936006817111612385071558722377250062064937242680914139989268289903600277977962274208150900443746872959917972864285081179621800196848408978289785401236704218305487545541819985772902655369939593774993284318700708418957854759919245363749487672943572960819184077546996523078694449267, 2840254494372269195874164476736106054434720722545770472480416778742154422861636432608395257471762808303101196638892444833555786648203803720268952994791019851320813992947408137795406248801002489869008285211167543743141080436211260445422652407898697971275546133557107330237618660069583153970054302687594152728096901769567561419443594176861641034859178660136880326193422332566988409105148493496289589745085418553111133640514636622733460625098000717793285254768156414115696376477121405043016828066595429111166085842236621118582365785762251289726624995837667295520614833547584475927594709313653701500333035873248912480881906718164793335398519229552941997344573688505606940168206689834107431923234403446272120999688524802197285417155874131413065278643),
   (562920049139553555881320530783375858300956827265121271524124979626280469317024891130767584879063041857958511328859478543032993116196773880420869857346420615369103959456098407996604550603673732419310690650946548109573383248049396311380832557910216421300090881157462310106190151146656608486474244792432547692476515802755689253929038605486590693945976012442899623086740597598143145860073644962786535032922412889062540301785731850687597434223364975815266745164208214384483293957173401981199557426508778593073943400718330342822372884023215441943008591927681801950171719282811086241459984197073588754906265800916950934920425377873610879567193577230563382890076173197866224762570838382093163916320837738591501719997853950059640820365262692667510316900834261679488187326559, 167793526648948606360566897513887930250661993269115861493919240399027449140914207292084665547492012191310132134255324151431139356226465353082505064923562723864054323392853410986951450004635245661704055617396476264558843587219781354923108498871479772578301171306106654540607851473583558613445079569434322505490373150812320672223808291900586179261137430595836516100300127704812451504953975056282054770337617366454549975653458100559005468196194362653637724919129779732689046889102779349237397093457137827935613604044027343821793667737498186042550859997064650899909766750148220491237464402655067594649725254503846349489918166753614356730980723758718218611214046553102187778996965562940202328234763451747164868752255156702205792352096446647371877433349743272567705647462, 464508018490820765275917424328516199374108395899507481797715893305274722364530292211684515621180103069223991911550514252694489191143800156679764748403517992899190396037302386379205857473579848157293459143492529847639348114564272978535449242483352826711915410187590453998575765907727767526439989810741375077005335589912189251811449301492198370112605996753805079959868209985748811496371054023548571340318440701617985612782169025969291884893950210123592129348885514974506094840967156827099100087704003416177235436000629713393336935261744787964266127865913077698649017434604420152151375958851670175988007007693848298540525564807279432958521592452741683604032078866673580737783834376121269288877397284844816553643348811868460719650514614100995925179967698678465098439261)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p4_106 : DecInterval.OnePosition.Checked (Nat.Prime 6779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796608474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661) := ⟨
  DecInterval.MO239499.ladder_sound p4_104.proof _
    [(166833740803587766463658728349330669876371176810218521484147968461799995252425301034207850665777671841526879919556741374755774235833470268488094041361473370618172078671922797374769683871511991424575948009602330356330482739990895683596560106852966661213550534630399419770791787475636912370353344877622819024714649941494309135565457029585271857146156802759727047093463484391356880424841771986864014243534262559468681382650392464055116860099368807052676710117265056768625190015180658306761662556092953807381492800118536584218042689863157217724097398688572720825864927844271107593637100063342886819640097572797534025332456296276945965953342538965186070176020610746612124654227004973274706937504308628383916870432820700016508010535457962181315313400062240268944165104408853601, 75775575027573547380191492891596924269348458096285809935528492263501233071599947376052266037598105361031180228358222953404443898563197022591990569564766398316719771282767710275498464859474015532897499394858644247311072142431978218345146861832508965564323758538176859843885536962460448709220422275802773555317736036512695694721234685939915364752714489968084991592866122897316916696104487928163016820441305908836298140600420311529519637878375903369655450166966886806992480209787851369489122155322590564991619398631095906279116881203654096874585055360396512200701272453029064406066729085424885811256792742005254006760807641038769516548885774899069159003396096494177792168101189350472763785841677474358959234518686321731940478010598006116118534612986553224659284731783702843, 134515096621322994316711989101640018524402032221450723161778175580392559040744564553499925907542732637966553240284817519456360538988990589015253922031184202021343956366498045553764101520855819339838216964896662501636344040395202217204638843691783613817218637825456417450908229464947317918318470575237595276811910424646113658610926458519278849169665262764076941576147489676034969529738590319406882364339551916772619038936742950543785033906222133023498891744452099600766531990398918584575256284469081434136479302137768550112103974414245378957993370698395531732490341982670081364870680483322025888323535301511123672115721496133284283243986220903110700982821718088638650413811622529875295820210347360127079484686757266686191809818205813957563877418459520803809826333029463657),
   (6779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661016949152542372881355932203389830508474576271186440677966101694915254237288135593220338983050847457627118644067796608474576271186440677966101694915254237288135593220338983050847457627118644067796610169491525423728813559322033898305084745762711864406779661, 1574547647177663739568789525473125292143326521076091319252888974129423540678105997692561598020955251916745896952349513553867347239003638407069472271534047017391699304927374218938492838039750814874457353299787955680135732352730620573453485298044536018363054447817078187217800574220402489574467012659488612421012517543270653828298908719145352311365593781563269358681255000168426842751981561666330541620752887411986961725548761589493726492715948949198842711764698446141736069792121022196069604534450089470619527468423557615632393014946145032716057493284138671378803735846403773148971457773025658996491430140444072140269612085597689391874340696908814666988765970740895310832532856477457419517805864426727323542779388043455586725741259475644242886895915070688006910363049488583458040582857, 4075299542536017782581820513389028731515728675327917970588763184792663279344829633997445099004638647371957303430781821362613414360451383564162654018292553999688451986186374892545922050121264232529637776338076411036403000505460026141892280734959530801277407263491150669160452806268243449016990998115524106040957107427821208264433258981526931217145400848895638463092571671199379254970007647457413061820207341293127172814393732372152855235877816806651641362943818355569116647305503734668775287175972817249774130220128831083096102325586492972203874448717076240964785741652610756555567745094091061965513954458464774484813974253855083826161985947637334438742022475455460407687309258902344787917973808883185345669502470127130384816819145783088377552725152113315030013590311523946558969751787)]
    (by decide +kernel)⟩

end DecInterval.DigitCertificates

open DecInterval.OnePosition

theorem OMA.solution : OMA.R_oeis_a213653_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k c lo hi _ cl cu ex hp
  rcases classify k c lo hi cl cu ex hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨117, by decide, by decide, twoFactors
      (DecInterval.SemiprimeCert.small_sound 57259 (by decide +kernel))
      DecInterval.DigitCertificates.p3_100.proof (by decide +kernel)⟩
  · exact ⟨140, by decide, by decide, twoFactors
      (DecInterval.SemiprimeCert.small_sound 59 (by decide +kernel))
      DecInterval.DigitCertificates.p4_106.proof (by decide +kernel)⟩
