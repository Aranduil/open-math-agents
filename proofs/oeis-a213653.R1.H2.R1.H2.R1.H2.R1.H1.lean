import OMAReductions.R_oeis_a213653_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A213653
-- This proves the two-position statement for 601 through 1200.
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
The new table covers all 1200 cutoffs. The 1012 nontrivial divisors
and 187 failures of the base-two Fermat test leave one case, k = 785
and c = 5. There the two positions 1 and 757 give three times a prime.
A decimal recurrence lifts the Fermat exponent instead of iterating
through binary digits of the cutoff. The exceptional cutoff itself may
be left untested because the conclusion holds for that pair.

PARI/GP primecert gave a chain of 102 links for the cofactor. The
initial point in each link is multiplied by the recorded cofactor
and then scaled to equal coordinates for the public verifier. Lean
checks every order test and the Pocklington certificates at the base.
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

namespace DecInterval.TwoPositions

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

-- For exponents 601..1200 the pair gives one divisor per column.
-- Zero requests a Fermat test, one records the exceptional case.
def factors : List (ℕ × ℕ) :=
  [(221591, 0), (77713, 13), (0, 56729209), (7, 383), (29, 7),
   (433, 55873), (739, 19), (19929997559, 12779), (31, 0), (7, 514249),
   (251, 452143937), (3879484207, 3321337), (7776218939, 17), (152609, 1001533), (243883249428960289, 10159697),
   (7, 14456353), (0, 3830407), (5848533839, 21228793), (0, 47059), (113, 1417),
   (1831, 71), (399833, 25537), (3638729, 2423751263773), (83452307643235943, 0), (0, 1138364917),
   (0, 21981947), (56999, 103), (7, 9661), (0, 70844627), (52235794265423, 12742907),
   (234251, 1253653), (0, 13), (29, 367), (3177839, 270131), (1609, 46464551),
   (294810953663, 0), (663164659, 14767), (42007169, 7998757), (5549, 432847), (1057, 23),
   (0, 1099), (0, 235427), (0, 1697897), (0, 13), (9511, 191777),
   (119, 5437), (569, 7), (3837897552721, 205716419), (19, 0), (0, 1391),
   (37039, 46070890282687), (161, 181), (432656401, 7), (31, 352850989), (0, 467),
   (0, 32796959), (4142381, 2383), (7, 719), (1861, 7), (47, 8789437),
   (765570666579721, 37448018897), (4554511317497, 417783431), (109, 0), (42553, 59), (0, 50865941),
   (127, 79771809828913), (19, 8627), (16932944111, 218592673), (61349, 579481229), (7, 97),
   (1629521, 581), (3410666239, 47), (61, 19818803), (23, 304811), (18358065749, 706109),
   (313873, 263), (0, 119), (764201, 61), (0, 19), (267348439, 13),
   (691, 257), (679, 6317109013489), (379, 6139), (15593, 4616629), (19, 25091491),
   (4337, 414661), (1021, 22699), (1799, 1632083), (468707251, 7), (0, 0),
   (88193069, 71), (0, 13), (26431, 2631112075041659899), (119, 2112318155855389), (53531, 306180253969541),
   (23, 38787923), (131, 38057), (9601, 76239291011), (18837283622065169, 0), (292313, 531169),
   (0, 3874661), (367391, 2269), (487141, 107), (337, 13), (0, 113),
   (23359, 1298350667), (132491, 58153798213), (127, 887), (454771, 113300752567), (75533655247, 28069847),
   (24387808312669, 2915383), (623, 114623), (1341349, 7), (25351087, 0), (65081, 5111),
   (0, 794989), (15711649, 2404820741), (159551, 47), (409, 13430674358507), (291271993, 0),
   (3678684383849, 5446729), (0, 767), (6091, 15746559119), (150922180338097, 295349629), (188011, 2127839),
   (7463, 71), (365129, 563), (147023, 40088300744869), (804557348629, 43481759), (354468550751, 56801713),
   (0, 7), (113, 0), (61, 19), (78977, 11916229), (0, 0),
   (209713, 0), (1531, 18708874597), (613903, 61), (19, 3049), (23, 6383),
   (71, 522019), (119, 7307), (154351, 21149208493), (15916428390311, 0), (67831, 0),
   (4447, 13), (5651, 12853), (168866721390893407, 433151), (0, 7), (60833, 17776631),
   (1200045331349, 4237), (146593, 13), (785221, 249083), (7, 2443417), (18749, 193097059078664923609),
   (48261407, 170879), (207585065139939368591, 14073671), (17, 13), (110123265059, 0), (10801, 0),
   (251, 73793815991), (443647, 1187), (71809, 9678601), (291983, 620683739), (0, 0),
   (41167, 97), (21953671, 8267), (1913, 9203), (929, 7771), (11743, 13),
   (369336581, 0), (7, 65159), (29, 3038633120971), (527, 0), (6775229, 0),
   (77978961551591, 6879769), (343589, 757), (131047, 56773), (0, 7), (0, 10486295557),
   (0, 8702526844643), (103373711633, 21885959797), (0, 208207), (644310247, 914773), (1, 203),
   (2630705706744212297, 0), (321595489, 15713), (240768343, 13), (31, 106573), (1803519579622999, 0),
   (0, 9989), (127, 0), (1159, 654664453), (71441, 24817), (0, 9157),
   (523103, 2135756893), (355691261, 35204267), (7701937, 61), (117259, 54037), (89, 13),
   (196069, 1559), (7, 743), (6779, 41027), (31967479, 146101), (0, 323),
   (391, 2951), (0, 0), (7, 5113), (0, 749), (36008009, 47),
   (589500859, 0), (72851384591, 3330587), (0, 122641), (146447, 73609), (0, 15967),
   (6599, 23), (179, 42149), (7407167, 13), (40293720919, 1321), (291805409, 0),
   (0, 119), (17, 284173), (0, 161052367352449), (0, 10907), (0, 896209),
   (1164121, 1153), (3705859, 3985009), (23, 0), (158516143546861, 6121), (0, 13),
   (0, 2241723943004059), (7, 181), (0, 7), (89944158886913, 1861), (1975666129, 25276073),
   (1609, 1417), (543601, 17), (119, 242903), (0, 7), (0, 140797),
   (2081, 501961), (7827560327, 13), (0, 5552506523), (3308753, 0), (59, 7),
   (184442593, 1934778049), (1023285481951, 2657), (0, 5629), (31, 123517), (267743, 0),
   (3604608751, 163793), (234809, 6048239), (3825358861, 17), (17, 13), (0, 419537),
   (7, 47), (29, 7), (0, 162958633), (0, 19), (1084582841, 299),
   (251, 0), (22169, 10379), (257459, 177247), (6695631689, 167051), (2869, 111961),
   (0, 923), (0, 0), (15911, 1259), (0, 142522849), (60500569, 1439641031),
   (10670987110009, 3943), (23, 13), (34631, 11383), (49506569, 1321), (0, 1099),
   (127, 26458657), (0, 23901734405251), (719, 239161), (3379, 1232164061), (7, 1081476661),
   (2622101, 7), (457, 3936874189), (19, 0), (2649238313, 5189951), (134059748521, 4025950829),
   (119, 13381), (0, 3501504923), (2299755029147881, 2910490997123), (6971, 1597), (47, 12463070087),
   (0, 55313), (116235347711, 3077919108133), (199, 7), (713, 1117), (0, 29507),
   (383, 767), (0, 21083), (7, 0), (191, 721), (0, 2699),
   (490561, 54458633), (17, 611), (59, 0), (7, 716197), (730619, 7),
   (174943, 29160773281), (150889, 359), (4657, 5012267), (31, 10459), (1786944341716515023, 382094073563),
   (173441, 7), (14969, 757), (7061421671, 19), (599, 187828026084647), (4409, 107),
   (21387401, 229), (9542513371, 25077703), (2159, 227713), (1755896609, 2766032909), (0, 19331),
   (1789, 15273543149), (56119, 0), (47280809, 7), (31863164713, 6016379), (709, 66323),
   (255137033, 299), (33265051, 1109), (181993, 105337), (0, 768186174959), (431, 0),
   (76394913559, 11154007), (156017, 5759), (0, 11964583), (212177, 0), (41201, 888898898499941),
   (817001, 8157971), (19, 63274171), (79327, 1677777495719), (2534591, 3896279), (35970767, 7187),
   (20329, 18137), (0, 0), (2441, 0), (211511, 1417), (439, 0),
   (1334543, 0), (181, 894733), (12143, 184722361), (509, 323), (29007151, 77379670903191527),
   (6930724001, 379531), (187439, 28220522825638777), (0, 4303126807), (3749918334948287, 59), (538669, 0),
   (113, 2839657847), (131, 0), (224623, 8051), (0, 7), (680593, 0),
   (17341339, 455311271), (0, 13), (269, 1171237), (7, 5869), (66701, 119),
   (17, 757), (265631, 1957), (260081, 1391), (899, 5259577201), (131047, 23),
   (33461, 94927), (591287, 253741), (511363549, 91207), (313, 13), (0, 1667),
   (4396626430063, 0), (17939, 945203), (0, 7304869499), (0, 0), (0, 13),
   (0, 615757), (190514359, 0), (216027269, 1156081031), (31, 213192227), (8193929089781, 19),
   (623593, 407220888309833533), (109, 0), (146713, 1163), (479, 7), (7529, 0),
   (9328031, 11519), (199, 299), (499, 754729), (4589921, 5999879), (179, 7),
   (51179617, 193), (93874479561991, 469489), (17, 13), (942059, 302250544338133), (985817, 0),
   (951971, 585358991), (6519714797857, 251941), (0, 357985631), (22651481, 336011), (38921, 0),
   (38297, 11778971), (0, 7), (47721127, 22477415329379401), (19, 29), (40648208066023, 24349),
   (251, 27259), (7, 1736010277), (3989, 1243700773), (527, 23), (151, 0),
   (647396797871273, 2327), (0, 299209693), (7, 1414507201), (59, 7), (1800559, 17816403023),
   (71, 937213), (4980022412479, 20761), (56832807259, 4799), (6011403713, 126311), (29, 10031),
   (19346982887, 50341), (19, 34107823), (71056876682303, 180113089), (31, 17), (27617639, 93349),
   (0, 6405443471), (0, 227), (340100071, 389), (457, 8039996653), (0, 2235203),
   (2485049, 364058137019), (1609, 202452721541), (433, 61), (0, 33105581), (337, 50713),
   (219799, 258940888883), (2457161, 0), (631, 15967), (3937, 131), (19, 17),
   (144605927, 13), (0, 267733489), (215278073129, 0), (38261, 1638338401), (8191, 4463),
   (220559, 0), (593, 16084367), (86159, 1093), (629881, 710137), (89209, 7),
   (71, 979709053), (4441, 19), (0, 8119311043646699), (12059, 4905979807), (7, 0),
   (53923343090727044990569, 152379313035649), (66186117119, 4079), (116489, 148411), (3420359, 43271423), (0, 29),
   (679, 6227173), (14333062769009, 608465753), (113, 61022567), (3121, 69414481), (93679, 385801),
   (5569, 0), (3386033, 0), (1759, 4729781), (1457, 9752147714798081471), (0, 148674955901),
   (774713, 3432637), (9818131, 3692383), (119, 6355761767), (19979, 6629), (0, 23),
   (551, 83), (676391, 111553), (6581, 0), (7, 0), (534511, 7),
   (127, 16873), (5433749, 0), (56737, 82667), (12605809, 0), (1057, 1619),
   (14129, 7), (5129, 0), (61, 9367), (50201, 1470335087), (109, 0),
   (3834271, 0), (107272079, 7), (165799, 165371), (88051111, 277), (8233, 33527),
   (2969, 757), (7, 23), (0, 721), (1787119, 0), (5839, 0),
   (13161241, 13), (2749, 5751323), (203582095297, 40194241), (37495231, 115339224122381), (9775498689713, 0),
   (251, 1641799447693), (25121, 7383961), (229, 0), (110267129, 0), (0, 7),
   (33756143, 1019), (19, 35090527), (0, 22633), (31, 0), (329, 432227),
   (150211, 83140477), (181201, 5998991), (0, 0), (40169, 2235623), (0, 7327),
   (8449, 3217), (909150149, 749), (127, 17202088439), (4761119039, 19), (1419968569, 401063),
   (1471, 93323), (7, 47), (0, 121933), (31, 110749), (1121, 26003),
   (23, 13), (62089, 103), (79062487, 0), (86629, 20153), (551713, 0),
   (363219247155301, 2627231), (27395449, 4822259), (839, 23873), (7, 229), (4077691, 120298423),
   (0, 123017379721), (0, 27266592637), (0, 545191839776077), (31, 38309), (1949479, 97),
   (401, 7), (31951, 0), (1159, 1911102443), (263, 13), (500471, 748327051),
   (2177, 0), (0, 2953699), (391, 61), (824861, 997), (0, 1417),
   (153420989, 458209), (131047, 0), (261451, 656147092531), (13609, 0), (4379, 6061012939),
   (47, 45851), (659, 9803), (7, 123513474817), (0, 7), (19399631, 661),
   (119909, 5572403), (0, 13), (179, 17), (367591, 1837799), (0, 7),
   (0, 3371), (0, 11861), (0, 611), (31, 72875334943), (107829911, 69229),
   (11161, 51152222569), (56873, 71617764707), (0, 19), (191, 2171), (273479279, 4916631943),
   (65044528031, 80653), (0, 19031383), (413434313, 193), (19, 5551856209), (3383, 299),
   (165779, 2789), (1631, 412514910443), (1711, 1799), (31, 179), (0, 234373),
   (6319, 33709), (0, 0), (7, 2763071637553), (4861, 7), (257, 1872660337393)]

def exceptional (k c : ℕ) : Bool := k == 785 && c == 5

def row (k : ℕ) : Bool :=
  let w := factors.getD (k - 601) (0, 0)
  [5, 8].all fun c =>
    exceptional k c || compOK (((c+1) * 10^k - 3) / 3) (if c == 5 then w.1 else w.2) ((c+1)/3) k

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
    (hc : c = 5 ∨ c = 8) (hp : (((c+1) * 10^k - 3) / 3).Prime) :
    k = 785 ∧ c = 5 := by
  have hr := table k lo (Nat.lt_succ_of_le hi)
  simp only [row, List.all_eq_true, Bool.or_eq_true] at hr
  have hcm : c ∈ [5, 8] := by
    rcases hc with rfl | rfl <;> simp
  rcases hr c hcm with he | h
  · simpa only [exceptional, Bool.and_eq_true, beq_iff_eq] using he
  · refine False.elim (comp_sound _ _ _ _ h ?_ hp)
    have hpos : 0 < 10^k := by positivity
    rcases hc with rfl | rfl <;> norm_num <;> omega

open ArithmeticFunction in
theorem twoFactors {s p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s = p * q) : cardFactors s = 2 := by
  rw [hs, cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]

end DecInterval.TwoPositions

namespace DecInterval.DigitCertificates

open DecInterval.SemiprimeCert

theorem terminalPrime (p : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : seqOK rows [] = true) (hp : (rows.map Prod.fst).contains p = true) : p.Prime := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  exact seq_sound rows [] h (by simp) entry he

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
theorem p_0 : Nat.Prime 50913825807025087 :=
  terminalPrime _ [(3757087, 3, [(2, 1), (3, 2), (47, 1), (4441, 1)]), (60113393, 3, [(2, 4), (3757087, 1)]), (141160517, 2, [(2, 2), (7, 1), (29, 1), (263, 1), (661, 1)]), (50913825807025087, 3, [(2, 1), (3, 1), (60113393, 1), (141160517, 1)])]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_4 : DecInterval.TwoPositions.Checked (Nat.Prime 507552472776521996825740160813101954532036849) := ⟨
  DecInterval.MO239499.ladder_sound p_0 _
    [(1113127939915645336961400949, 0, 448950411295000461511060147),
   (97821683359786926811474499051557, 21688287954946730590282851137201, 4557730481733178588058132973037),
   (7930507387133156200401659086306267302828649, 0, 507795813866987802769354026865678512173957),
   (507552472776521996825740160813101954532036849, 169370387743768407203348399024935999353925060, 267511507922723444160115064154987508432225386)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_8 : DecInterval.TwoPositions.Checked (Nat.Prime 301124014605462272130005103653992982788542755378031059383691642497) := ⟨
  DecInterval.MO239499.ladder_sound p_4.proof _
    [(17205013722178542648398936345668521107447398653701, 1924578797959573467080180237016603780303567392558, 8903219369756540123060692630087765932172176911488),
   (3883171597095697075743639932209500148168987478278720321, 3845150057839460587901878984224213755150021891763370486, 2456262222237716009852508322304994993893377166152489578),
   (398801723021728089678871821036924225229777916305777769437067, 127355836918277816872592776620211456640580273701247898554786, 139077475708085094468187764863435742909973898848642861691783),
   (301124014605462272130005103653992982788542755378031059383691642497, 4404532152010800924312808346136725041729986510013232377737377585, 138732100790669610279581808668930072882591113873358885326987480593)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_12 : DecInterval.TwoPositions.Checked (Nat.Prime 30235446486765933216016724128380052298689847164852208230602361393013076980763997599461157557) := ⟨
  DecInterval.MO239499.ladder_sound p_8.proof _
    [(2670583065191682334773458212852722378938051577748443846778491671589442153, 2380941627928429295016368384436790051329893015818309817243625712575066016, 555550627821405155774986855331992811416670271812801556260297141275181532),
   (1057550893815906204570289452289678062063268595309340957202769937013714718681, 523853926332103491976982008094629623686084022782032628954117615562646449484, 903069434078860969303847573479233401148229836651854145354988394662174093816),
   (1161723887060348229345281244498020509888735954148260925074605039183015551117303561, 122917375310003709734235368271726016781959898693775661732360300174476990949819915, 196165027529195412774109678984788872982889817704813429159061221261518394024179316),
   (30235446486765933216016724128380052298689847164852208230602361393013076980763997599461157557, 15357843349241506365894394254285371574725886044190923585881386598660415267773551987930804076, 13788455743418708530002600453843609272761395917856338474254645357175862550389795367115851502)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_16 : DecInterval.TwoPositions.Checked (Nat.Prime 1580624679898215008813893435395271116602522959001426828251216078661235784498496266589958926179970008283948096675489220294849127087) := ⟨
  DecInterval.MO239499.ladder_sound p_12.proof _
    [(154068046487111518908960073151318974817663469787665591340027301148110277399506152984900994457110508954536343329, 77091726224805166568670659223897056743811507184951218250300250961657216001568701828880130535078133510666116351, 75781144668965042216462454071538704185167968701232254486057950259422423255592937519070010100569682358080185282),
   (22966923689833714123758678104667119576069093441247309701061371181169918642469869887393356412052254776311894702875083, 21840352011571208428270005180275942870099608310363016900177650416353545087584530043548826768262720791189473757554283, 12919636201122398667310947479973835791876389942310768633747810323304847064735158732567150562631508733788981691749252),
   (1584422540728340841811716118932351964260856231388064017701646926265669700276174701429359716737315719489852612695190536183931, 656300397345146559810524058554636234403026601769507465391778422670974921029238420351051195038900144771409721084923418908371, 363630277521714102149859331114200262863924015757126300526977331311954345039716130674272359017496530726110469104757161858112),
   (1580624679898215008813893435395271116602522959001426828251216078661235784498496266589958926179970008283948096675489220294849127087, 0, 1024863005369537831741382692669953060651862170040651936532759580250119782971553916326671436565206769814677611218921484630063056115)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_20 : DecInterval.TwoPositions.Checked (Nat.Prime 7218348497962184155895372412090290804634068644940731033686205631449487951604556376678132268592656908758358370433507657207078008595362612175856441911371165569) := ⟨
  DecInterval.MO239499.ladder_sound p_16.proof _
    [(859799762126792832624423100904482467129341593824334140349188000580728841732599423623991842411123055367909991288751761176856153133858671, 693201871274443186358942117301391053328132051136838431897927935243137038726078410313856855544915466079016720427247646314457664687856033, 797562732223981242682251007120340198547529641405571784407916673035842383019841725903708992961476714623312630561265720658648947512671360),
   (851641321657516508851587118966159242838683645447784800936935116654834440095298790531761029070918527212027466590963737082348725640073274705022967, 123971688898890137913047606531072140769371646395502930352236279623782966125004061924345539028832762263870716232281120662896639077669531269773953, 400140835589761201496423248622040677236053595387471072045305335394511236078948219197434458731015895335201615464467393118254789488216907334329969),
   (202446213495173221868637328810802612092912005410329268385121657385370659258596640771511610132706796906863723061413301112754800391198903642262634963469, 20710122800110906561709227567567748660125981253662917266637694334630586577754896126205775906584621116686161926583117762563563859587281206787054799858, 87025409136376985567588636611767130602096437320059125936981036806524976568464535519647459175349183082332388861404883568911902280420019426020600351012),
   (7218348497962184155895372412090290804634068644940731033686205631449487951604556376678132268592656908758358370433507657207078008595362612175856441911371165569, 932399701324966865379689575650094021529094503601026913797225144976570505306798436850985840698076251812950620604695724715941492858393380823427339851236911450, 2433216183018504346434618205153493255357061941656731210741474194758993450647357004777881911345013660717720899459531875421537847164868762661358435954338393001)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_24 : DecInterval.TwoPositions.Checked (Nat.Prime 179840817389946258525159750812879549659851009170147359546090192474631466590447562167691974430746560193982919148093479939743680452322243500984354984027291201194672848490244902253411573129) := ⟨
  DecInterval.MO239499.ladder_sound p_20.proof _
    [(17213284176916036492392999394001389961582061928259994813605928942172185609887297951879819667176006835904803486621523997775748564006523108543683716674046374127222912877, 14782389044947803278900057124052602274395461742745329100240103916836138833391669003439173008524254311541590973759226308041534521077676635098021026051951307988765185090, 14887887134563109594837563824182697174090417312032365871812058720937059928353130893175283958227494537773534726084078198985101546612898282607906121309859841426669949338),
   (67261751372224081479813772389030737342990024505710414473911034032055981707729501224570406506579930127761056455473733526982446128706623426705820809846693285219196481797944487, 0, 40213937331475766732368512442085407986843590339628792817021933107955573740317407585164361474849644752778704213383350100344919724251732242548296335038812789804713306474330351),
   (3746683695623880385940828141934990617913562691044736657210212343221488887300990878493582800658061380041134635780374311488894125198336477184956920770247741437925100278164540029891654687, 0, 919255183621518346398873936980493817806615589341107635168475035542194623183834062014714279321843434472843454847633828894241530372554421356839801960679405877303327906230641071752119960),
   (179840817389946258525159750812879549659851009170147359546090192474631466590447562167691974430746560193982919148093479939743680452322243500984354984027291201194672848490244902253411573129, 0, 24271355196319236242431080846976459802314474546821263323556454213865247329788756934711369090524655110075399338546611952712164844245930018673361723029972775884694735803044967244509465613)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_28 : DecInterval.TwoPositions.Checked (Nat.Prime 6253975444637768002606336371231881675125543772338998785795596731565893803297008737744457786577602603519220615188502948156326189243883747366441349249074407937985926503632543893434449349968492426183177564335869) := ⟨
  DecInterval.MO239499.ladder_sound p_24.proof _
    [(359681634779892517050319501625759099319702018340294719092180384949262933180895124335383948861070934034118198641124014955942987295799502237059511383327352419698462417609296168762762271373, 75435115107333676156400690215010339781276450518722713419844843712167682711266391112302071977213695313799290233008682341433307647550983052557058534704795504346277048089853098004523548653, 172300388637785870099963846858022224998321477704577243063580823862289018219664043028568848194397609903505095487065042268077009273575487694218054813930090009078717830407757287806925735052),
   (650358083201579456703642657829463118876222105161318397869612711201246449973516697928212976290559078587634873865054029272868592410430495201069543441364680537639376506780850212794701469505922481417, 0, 403585522651036174994017538562747006043688856769137441296077487636787081678416381261355268702513186539739973804142839040754820477221662196868805134203369348113838040985486777573843747999694957654),
   (111861590310671666553026537146667656446710202087746764433573386326614389395444872043652631921976160923826378099856021223977956639278109335622208220647783960985726553744755491510048705233314190420277, 11082761385316803941662275038881086781292551890926688484593648618267325190963967856087340192181048537572390544508709756619437705109675555490844460973431756236338349616423728877994060838423996163349, 50516834732836146548530294011035579229002539221982784206505612707286243528882220069880625793932209197010673407430818183381704357095094206872631679613311136375778979932219987747142641570604377321833),
   (6253975444637768002606336371231881675125543772338998785795596731565893803297008737744457786577602603519220615188502948156326189243883747366441349249074407937985926503632543893434449349968492426183177564335869, 5078671744021268031708293742381874757290393763206829348523317555905587034859244746472346963227338936820915663722309714356771827349425287378196308443639568674382540559482151341295958144369670492677631811871613, 3453901593100579628540400178806050483784882962752154298487088793776005242989795592016547719924151854380070288782847157956110043428967004808580649827199937449253615443686836135842609168166234506899439068122149)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_32 : DecInterval.TwoPositions.Checked (Nat.Prime 29599488505727326118004317948810833623124973381360636633120895039603789315958788287203151373496110670983709458194959453569624355740224727140664173136803670416754401115310653822160263012811395224741733643567353089427312082680520156096965617762992456907) := ⟨
  DecInterval.MO239499.ladder_sound p_28.proof _
    [(14282779101168128351483866159141074257062079213168714259687695022367529203951069785784908212812551778251573088667082940902994253214526098148720113802767355436911045360781816676472605127118593611786422708752355411976553, 13630636947200934902447451390594750200720885064136683820813009888940376418688360698770449830996409323150268107538628846861725407669356382536516479895164689425687669468840862590818489466346762680748516632411255926416685, 5511433445596772375792202890697879209340410271545820253803876660488452390051693804671762294428698323018441445754222275143495769050104458040291956720096003767383715312563538126279896220677745545689300125087651477759432),
   (244278379522663180795137445458625622344036220763009968671498489520481170373325139712970086848893092538155169708166383981180931408379057144430821746748731537790908704534768584164657880889053856999424382545913377855724867240819791, 91665261232066248172009502697380284217089606044789210350343393237481617689366948539922887378422120364235780748451192899307082737790023303564417725918101118783138588790308934819752896308739734504483470829619859200282584493984886, 98695285250856562135451680031341900766178930234339760906959700587612553887015474370106811139885532620239631699472331597236303149832016908664157465015694155381093502842338182071140381783567152478116575599617245012127499432784107),
   (2872610694352117370687997929862070597547080124493268355821538165123054348608581655814340304911845562697617575009695285581924563919112645672765601974747580688708899510933568814568759876249800049579700478816675262625790294509187388181730991, 389308628352665957467737235028845391865174304616125908321886391777269155648464288599967679425410245427849338767228848532270841264637304777748494896732532342834059237677591616330940129773999536820231744757871534952546796423944591034092516, 2472478054493176600687272716550524644801230548018049101210267862280587198753643883818229958294191640090816259225976805180544589935001491912227502229030960670569841021386276678623954648149567761905436495636086255726597227639233709908744064),
   (29599488505727326118004317948810833623124973381360636633120895039603789315958788287203151373496110670983709458194959453569624355740224727140664173136803670416754401115310653822160263012811395224741733643567353089427312082680520156096965617762992456907, 20425047696918082195037143465056101057603130667352729291472207287722921032227239566438700330823242597942293201400753812973391327501496688727576224138150798036916921695918227087037346963972304797595043214991274663083127476800663473434478218679120288852, 25102900850915784154382528573192644981899919439384750588908552797581727602274201141623755610852690967036812560743561008534802718710175077782447589285625670522714293566477321062328237058489297669512414073008704585863416897438952246864488460082742857608)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_36 : DecInterval.TwoPositions.Checked (Nat.Prime 64782510800168219241009597459122137650544852697691966846623669332355842320392206393361278092225712834086634591273692668379685139545749035706647736804343340574234030837886302669688973180818472022448499832910146844970778720758036338143146453886133495232554073579694873323743) := ⟨
  DecInterval.MO239499.ladder_sound p_32.proof _
    [(50264637801397410393224094563634656414612281672317997344263945999558531260999259959008616333264781800927025069818894150714339726586235332163787551448784370902673529691410779089674146295062498179567212733508660910546413684718923115300898288401590126530570687, 35142906315755545415619009173207675072573393583816170214049093744609185661579605306521290435475414933063959731652488166990842159404992074738505957284206246852049934919892084856505104528126288045397219370269875577602437639053783141962995385024998507217880258, 18161995239682845120057113436922439547316075631121848737578291315906097495135039161646652939674284748076673940788469616825069015230421813079377809934810964003885837782861835097301888849758274746402561004627169242596545913269822475039523484322497856075149181),
   (37317372470413516246085570556433649109639497909946363020149718392267597656430923712238378429013168774258021709409104595411768479704784271122170919927848576630451634133706929583130703274542533379604070421325374774830051163698728960023487201617421290091901953383186289, 13059895761984743996738440997307960508001100757762877877968937358740001528408600573912561073550506246656761802617076166713063034048232917140533231799457047331708588646431018742065154087149420998466510214945204233087643779351878438077441819647799535749251455298801710, 28971006204495336232738801417932319073974440347987252358654738742405269318484388895413382809143480195622266271293392743081841867797210578705186998555789726127319560817915925336311754815171497490386675216281541088419713996878470829224061417538787812617940171961234541),
   (32391255400084109620504798729561068825272426348845983423311834666177921160196103196680639046112856417043317295636846334189842569772874512354081649604022102752201122002793619629942003114797818664854841051605008953264454188825531544399645014196319001920308298425185500938457, 28212460506284045093680938444103179170333349738255518544951061127618898831963674742806621157749472181921755457757528981248442128106861005946392010510130263309055874551823122153101194249434518435191055704118259496081118376980803258397541490958017857437909748974975981960290, 5852228136779864789882424386156493429861732205694035319839077997771644763501719199813102191525315611133980067096294680249697511139135923903091080956189350130315179893414579469777866264298049535727977288797639484451625878449135806132901006841213023423023377350130088254474),
   (64782510800168219241009597459122137650544852697691966846623669332355842320392206393361278092225712834086634591273692668379685139545749035706647736804343340574234030837886302669688973180818472022448499832910146844970778720758036338143146453886133495232554073579694873323743, 47053730689954323347970318622018258089742767182639971754324331970898261788623306891395293492950467312958697496524819260767311789967862666881073990143146068145787838846036627733193491270638876457723294474427901525915618560933090282204022291332725602738094043818844939075837, 28530851342838363295864321070147524023219355917855205643135068212562020034552204562460492119786007264439579217355620889637580859535616992384751667668087945088692987197709361938337060260255495083827655930597109891014644203012268375758989995032339840436569390821643266929147)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_40 : DecInterval.TwoPositions.Checked (Nat.Prime 13272374790870184500442886158791518987327586100818898889721412206177678670161490802055157925638909712950872419483163242943190844541984542332083024606762125263275683314322816845556593333733544225645130517077162448062910493588922713334565800781699713716269618277324821937642870142939274020797029975360679469) := ⟨
  DecInterval.MO239499.ladder_sound p_36.proof _
    [(5608740220056964085448128928815876433508872256860775105646984043456704116414916445124432734668717765749552649643293763842976380011591860015421855122086759950636608669375728562492109486686446867586553236279942684518695524841011782512471731666542728217964726000630150201604676783, 207467263833753626619226408087008143266766091602050226902315394316217601709192169196344990121723344220708323456244528196776504038195958235371036742435761112161892610753124221211079187253972697277911312988491614700652309989089198317975497111958659296879487198708337542142122329, 838709682224500195772843984930914158596486215049416894216922890511903827728548459908486294085400998435890951779538129451101711996386692281243136472431601431894370847168146427030070720451722664214565212574149211111140960212346245153840741655094267582909495475435338129699357537),
   (52657663159136287153136879810868655783058604258900771683281040233330326010208855343552265408745558677788723034979160495490253822872233809335056253250712285598094639879134991391012662832000265766764327908056552138318100668936161704590430212029501298485873181638006629383273508949904436377053, 51905928798217089737968298128427341757339723825669018815200909138207834007891976770039250825169345118200102165028786272972451020996248868402366779090206473385265288233057532548960416348023864864099876450441667153572549194073372649169822626135190290002890877283003173279112263881097758007839, 14368933395194981462935344794909310904010944011887234659345638231498986833674455169531873566205315719019732052251817363524191333777745192819252117741782511293009306625903468835961514661511931341327129523500940725954619404366232395448896603267564413412401798017497886915401932726482527353700),
   (2077871388259517891062781277336877157199492524056224450622269847607214664362841431856572393029099745425543010960277673152045415850538346116361319750398687498214123833722841552559601461274731801002943900788069152526449732281039376514332284598707996873287315634711752530391388070082421568418085137, 123809844793030620440200746666742607431650191176784858350693875216666525702154869202728895104612580616535388253256218529429245216936733979497456775830590356293367987838792990711605764524702404295076023754463181647537633984202215807731578528663708993973283326623802882816743457017047897743489580, 1208573111943228452302948651007975405032868193100040147526425249869430730707937063610126842085567742400745786231682080561729220731715471804565398330057904656377818012906768371566919252929290341531049493381644104078402990479760831935833225632737024510203838593882989589968573886582819234397944568),
   (13272374790870184500442886158791518987327586100818898889721412206177678670161490802055157925638909712950872419483163242943190844541984542332083024606762125263275683314322816845556593333733544225645130517077162448062910493588922713334565800781699713716269618277324821937642870142939274020797029975360679469, 8156365188233625788803451930129584345943016752762322732153991497665521854398035376926457421219712464357873227534508623804277361185105730093586620736029295637467623349374324756870287162126705788175009682505531857769653095343466581204751273796995964016513969329027491226653900634111530166265226059350713202, 6504015436077721994803241769606498484946397894104586501938107730674561056260923477124924488362140595211396139033081507089744850901630154483404754755043356159552889514199891194843078424073495447152076325419703935213834816405250973253352440338471578622914795303358483818865335434171184513466660641211150660)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_44 : DecInterval.TwoPositions.Checked (Nat.Prime 88244421306266846444969116546586168205073364700905573778940682814421980197821414780489786058966351679647415661953424512333811879696352544765709726864259832707732032973960055986777264086502815437555727848746762103483940265935821093126518412994442310731639022831307430279737625615724467748274678300657113499895893816252405992133470451) := ⟨
  DecInterval.MO239499.ladder_sound p_40.proof _
    [(80802217726817683238696290934722767594850344181785456440623957511209707743943156002911801451289682332444911289813497823038145861571601893717721453805967836311985301798780562094237630302882299702444719241179695129724792643037808439733647912189652645374147115797651504337267153111279115929518326320763380846461, 80650126740131939900291035085626418046863033085300944044192491629842573646358451176723715729697919480932339853067699346338416863814766941427238732189612700750240635029315167031580470028333716323537292408583070242169767753775753440600681260436744800118821188615431173927442820800012261271697403831297964417778, 75188682044369582381439886236371747805563868019549911540835715428905623541960857654104953196532278765540250881421787797097313584253098694342514097422883935715640316819987077151969920648827558594241840340940844233493859015681942006347642006018243858292196241676721094738573674351609701799636111360938485384597),
   (14949783917162627299773871659869602292096426129481399794274922746851486497661130894190732769113263156101960152107423926725048632870393067569971670218818751164902230947778718384507068622446909589110282173083840809238770592334065169793244306961417921370287168048272229631350938465415139314505742497300053968677705473, 0, 14506151912102212103726124615288365282135533594001364833975023425726583256651590199588474246975691253926358656313332675917912838723287819262358991301197584059321459102525170847257206169917382187173524076594222132279685691723779979276835518684502168077399253062704987975382250309448771613265238727119720645724129920),
   (22280118895307585173497762138467679339172405925473800907657443371951781057248102543121329180586755728725222856164452698105833311374903436976910461553132248176508082696088878350359078687654512583027682479200754816561472238994536453108031051655864789001407601618324335445952481745350586565457357017024386621211549092535682391, 0, 18406738071428390312281762900760733341572573553099062216453212857705436898037095701603716181168606725151117216443576468009187678831667303415044968100041668064205211824717891012967163675807862120385268552946119408035198831959297751206108332813276308447865251349198137623184624538147473863917194732422235689670337927566105841),
   (88244421306266846444969116546586168205073364700905573778940682814421980197821414780489786058966351679647415661953424512333811879696352544765709726864259832707732032973960055986777264086502815437555727848746762103483940265935821093126518412994442310731639022831307430279737625615724467748274678300657113499895893816252405992133470451, 51364322470374970892120127605557655778752526318284406963794035035192136939591010211037628216699293538736514669423123715696748166497849097248140992320146011164689835471399464232257015109195371219420227590765988929301142664074246701876596941053058936799505576569985502101119139535687343906555128309090204389978402946000080553381034392, 39486501270350826954903934392756521073529330843727026619043615993122254840849364856509347373779532628251752249234128084697825409209080959901870422457778192441701660310310773298657992348902488712302102768077163339637505469687465106167799222856974928902418407063225994537021033366699214277654729365393028788285538547955663079181545355)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_48 : DecInterval.TwoPositions.Checked (Nat.Prime 1351058099496457336891273699974234530091833930314780741575869474695672886337360693381224008739721977547715164044055096869187646611281246519630344872041738929340861268682516240275621226536632341249806278217504318122923400690408617678889539627011170953622959294717917593290598499395159981220145230659788450260562391182470419711161622461933313650726533480474234772116533) := ⟨
  DecInterval.MO239499.ladder_sound p_44.proof _
    [(9439329258288752030525456458755229240560287675326467415985726959293090377800561096239431435155512706468524758527833913235323189147359439008498438063216145785080680103164005414824437214325061068102794732584542280737620401335465793391153328390302749802903385830783888104260209898577758678275640090134455602543567784376989426763049155553689, 378403278387647505088463558181852435254261748089928907886461290729719537708674760593567559032126502629243626548153813954162952862981163652783555166576217167509859067185149486226637987320821903384894465892417104059839852404066857138413217265432632306000980201803602297545967580465711066698769685711703373297423566900962157509436157772500, 8788860278581948532050226418715254918598191950531104067182959179000255555223089877171405093461845871985752614039282967284166678283515658130667940266388592947738953883898067069434939461952161508676789582895364228048181189560776723215680329337772004065351055085423789035262366331046046854170971916165194201655076837601544241998350594984174),
   (26631207620708102360211888852350093248624352416214858889656829804923040024189818476875961313138412801115238620440034664195100352729102567804690140413637617779131508368709795631664981263411059391013037058737925494542690403664130484259534240008032487833401382796935762377395161405806337382436935922554355914595355548703334984967506534128997233225997483, 6293059043629788874252453901049281149417594396253440819877062854848301742610922196866302216794538407369922818420602022406839522058224969997612381665410397891298152826847045039128385272662938052353364241935880009298378029347255877618796647599503644847951029113316796867801530675682662630753286572338540315757172368529567804950911823467953907232710752, 4199944350842529908343506164197966535429088094086132857609854365249467402654264202179829067538554914818286174326916989340430465002405895376565268290418887237221317053173752218156509225953093825592435144705267488086254140442466306436543140009647878295200856894762228003332139387012863931203541824537451423401216110022522487183045115288924434779934842),
   (7986115063173614907018478939461594370667221211701291340508056415248308326217676005926447477350728934246493201741304284511820804647421452678006912841200229258090789668403016797988600038002695083870595817697225566901344581906432699300855201179471007429155626974967121816795300889296399482276369505120611432502930886544341785125758596516837230262839149795040883, 6305207800407194843909327915967261761838207941288174948431669498002687528360184228147883388523757688394714026089879840215949966777637631959828197610799615066343145173131603354328103101936683512895691661725509433452266780639197244254882628729895520480372693188636353978927636203220737794112656145395952319503688786615281659419365820830539360296387480694805642, 102996295027272684217447658145578809196669372519935915712036525467552615752311884116267828927214528898920349169947552705822452507812036566139295163166282049758971948401788810629725839637853817165166153736765821632885676769671680449152315515611029472930259703935683465708093736226200209234908171678051897857912828569603104128950939650544731456102559506406334),
   (1351058099496457336891273699974234530091833930314780741575869474695672886337360693381224008739721977547715164044055096869187646611281246519630344872041738929340861268682516240275621226536632341249806278217504318122923400690408617678889539627011170953622959294717917593290598499395159981220145230659788450260562391182470419711161622461933313650726533480474234772116533, 1270316617933590713580158242875807042135473884104171804208308161584099835598127471010952058949673689791942558811456519516698683190287774148102538970335231773543258583818584153489202677609834472540507778844262022746486649869704789794526717171515301338170857200252616525597059663811268829844505678662058545466127623104754974942379411876930764795150247160029152347608307, 78472309842312470133727562314586842107437423539597165506340698155551699785068358486808140352668801529589432400061627289974004730675758004901487667073334775727552356074621278872338624872007202344315059289437710960142899350875809159278489280033583065742478774329614233339495467703160709952651210859639016467569446353420557946744811784097976369650234953285569324192758)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_52 : DecInterval.TwoPositions.Checked (Nat.Prime 378653508121458431444124856290726942995859451159017912021608371405828487713763279411106186722357719018097124695837547149968593254434820278454886984425751901411586917138262909486295411557715319884124218950058694516522776160593811302385315977924668068307441315213978778831739394856061418577711181465364342965770211531142755160062526237048909900718535398653535729632206465697464545393109694079992281) := ⟨
  DecInterval.MO239499.ladder_sound p_48.proof _
    [(34607972003211324061930272028194605687717108184953192865045538342549071601713436672157621584463981247550440780533603483538607655890117096411237274595300537791495799511763710087098083952263774767258242056689177243679092559155642934082115295868379799881975290150619781803379199438731143277562538552726260384119572005338360764976993014740269826050913506270682989943710495300969, 19022698451528575058097316767674126651597279275794632267558950684148521783680866349132669326998488239804354904001552297781261641709627490356401287228688964324482753913313126627041318189165755789278202198830171430380169036718677038495929220697566072278886414495732621923330274660196897818302456662328066591315553058223274446987525426033740996695324272687356925025245231878280, 14880007646160479293711730832027121849110805936202272358026726197398537225254264206229225504951949347208536066131926196844859644412952462611373529878916482315682301525441272920872326790763436816091919465190661961209603468781442591206295460132624030899197688908236781868213672105755151746433141061039177826459491322036102243929302600827298389026442004427015867378172864103797),
   (39671681829192642544760521703265792357193688123542948744390421827219821692687788318844234350691455241883135390168926265727985983232001521104414918512276147698150898420718443099852002535204461530834430127199544699112138013693408950479175675177150903360053643127677509239803293157887175380519439862019015774584922288640619130559132941535852523667100139718599094212041378811598927737104879433, 37969659522397350484004128130276039833139083001461044979112011610635895575559711983319861413399337003473739188501823063876988247970682788834702662649466289672489727921033747872803813087171611939009202565406898996760997315791324060576049784441268115643236661821433702326720193615077512484205180677745959495586455840632218484880061393200020803409430112664139711325005481300960448164120267522, 22586981235501915272122152053393987042029828756121188128632260771547142961455720398117477013340768033013509323067473686365453304283588744034356125069943192536263271544596618823523959806302687363896762336681959818374182575874158866419868553728453131956310056947885081425384976922122831706032285825364126339681528210193783473168571211288976525683354257992191667285521423729896982485341662472),
   (10518153003373845317892357119186859527662762532194942000600232539050791325382313316975171853398825528280475685995487420832460923734300563290413527345159775039210747698285080819063761432158758885670083975788553825780628388016735634646621989665964913201948858851046017778007919048248914514057975932281116685407433180074841545256503315507259097302928869158026841764762621159257627119503670417620317, 3033648943733216047282790590903489678335795316798576894480340819840836238809034623007587920299432288745645858961206856031430538899997623787558087862669756271710861428449523778817711021686013671729719647534279189235144210758975607381593711550582121019429623110301707148708048890535197823482107289104973931227211549259203241776842609602938094733140296452157885346212016574002754832910449789790654, 4906376905163825065985261884880823748046204585067180179585338445701235153404252307570121997083540782971968975623367164365878813091668419628138357886733790737136408413100368696375155535606058985168663314727419192915014314580858096116557447728237536383046487993450130260867344258287331485552519176691725307275636652197836622823009270026673299276706378870710306140834403242767490406090614332680953),
   (378653508121458431444124856290726942995859451159017912021608371405828487713763279411106186722357719018097124695837547149968593254434820278454886984425751901411586917138262909486295411557715319884124218950058694516522776160593811302385315977924668068307441315213978778831739394856061418577711181465364342965770211531142755160062526237048909900718535398653535729632206465697464545393109694079992281, 294826738120995209772346534517579457936349414880919929006092496267279938581201923997194543093001058189438123570656676445713934719827183014763072676961553982693210293396068468513421779712000412033017673859011805220503244281004743112295798618902599108165865373020526935638818627765042176259510689264407919974604675785901549121579894398260660341374115931926720479130678614005789006416296517603129379, 236741978806587859840278011945466930633380687924458888058091123169902782917354453424503802680515823626331422535757147647737391252802598948472813230715925185567534050090619063330937476166888250989712121136982915498297227833144711859891022199132782434856474423461797683429510433221568236777823977644695496192401313112939692597484511110637191097066259161667757446381154786880333480953137413596968366)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_56 : DecInterval.TwoPositions.Checked (Nat.Prime 6636801046436085941399608920544710455653528488464053798911234552263440593626009609762829612819359056563351516303690289706476658122305295164911580538196603491561923086523553861121316862505141211233581664262307261931743654907325888287275019482079643215785425658636450172350594721118438440159981048227622167427801224706876429347389711708185823172552599329461239874047602758309019384576114498378836887636648331112388657061) := ⟨
  DecInterval.MO239499.ladder_sound p_52.proof _
    [(667522806254503892390598833321495965199067082188071354792458750185752397697172551097243753132782392679833428020976900326549353301379669683301142717734746732250053009847003212276132112764898382707087297467714731990195547713902748681427951261839353423469675317849756390456288068697287714308787391720128556827991072369277756251149753356504021573881706164933983201512793255681837052715534348288069779451235873, 314232648056449831171906968569662819984125474437756066995729229887572026391002711056701156536858691594159427788964558241445103561390487480800142443028564859844849376300896530099848089228356874209901128921669900403044525597875986399743687855428865438170699201815345462901287981986494616486735154513792606479845798504511896244834034771242979480918779389042006387548109695449394896509220811567088905087964058, 82668501155789846771124246983491377590514963427045762031460671589672562285409054160057544747554628624040128039752552951159143473270835268524969441539415358847689973697657967971470324766631993394955555901865017032272507877827605265540204776287023215116550610392775109353229061308863063410103286196894541807642393501280344000036654749912060284976462027615963177597726613362809414874599303845245177029118461),
   (1369756798434241987185508805975709720588485652649922420034125355381163920074598074851544181428469469779018194299044599470079272974431082190133944856791700294577108776206050591590623095393571481314943134403647011183965877348835929001518561956824249113047245614944880486811043038143194971757479534203739784010795900323976283848654663552970642321223423126957578798594669686163694276649960479836495198344128446753, 1067450872325192254432487564829120055651506774153057995763221894819714441027916418931955779023012799607631750084258473490099957255169975259232514353798902361088683148678083240342143133245898144017022431511594335812282838468941809597463285700532788641522963549879910913366546609731689778413088660856894986080130377535185526130679643998300494512455538392037423161783045118780150779935456316665650270619879353746, 827814604551832506025576088768581553027123687260358889967961376926558907541699891223611265821492829388052132729795169031859501365019694623681412780584698839309247094677453425915753617532469021102906616390907843409729953032957558139549618198495913052081895145333377693840552964750119073807898733952054201981272300312849581729012665557698620190519741358270088224311183930466862345640246392889322946847720269395),
   (77836430071025800921816537899569704872440697211831841518439173319534639758239035603438998109672777620192708891043209364887254686772046245454361416487188369239344206207908824867137157395739699425721643612486891759449683356002157610801840400947006726326919877252152509536175754725380790969837431078945720925015495727604953280783111892944442410108154845075406157771790138518971793135075131774769772275398651287540797, 69285192655755737546433305365614571331275176552021849520386080531213102337473481503660337229160994691818573407586313936613071316770953983496516705411529725815497439105896712626410913161008781490126006908997804646176707911426491557402607204371045831148569222112696920233610632017767613040463557438304559866252733777428324255234533505386756119238713655346210031812438025377518493506835622127978071387548718233474284, 18349466504053841420614205072613236978997431381819165844693031829114822115903798696946720549660123757952940404409667086290009906441848918595059783930388664845283190656075304518479310004023821259859909367910160005495283567078176794874507389264508085918058529464888672507664636574880343431424950663664309486327143963210205669096428002121679935174728626102061645725787885387403861829939522529301964107823238143130103),
   (6636801046436085941399608920544710455653528488464053798911234552263440593626009609762829612819359056563351516303690289706476658122305295164911580538196603491561923086523553861121316862505141211233581664262307261931743654907325888287275019482079643215785425658636450172350594721118438440159981048227622167427801224706876429347389711708185823172552599329461239874047602758309019384576114498378836887636648331112388657061, 3993494641066981379940262095805977549704129379262972442510261276548378381436054548839901850489601371867176242795260245231497153595363007289150558147761919892474501017304784998357521778433207033588187925084925527298770882519828295156853930974104433772044364426313713725522711774903094413145301655420067209188540735307730129827805807534471720103381686502071693257644536517690971134938459400378409419759225752836782536864, 5185893102684539926272305339779521677048316552298453991125228021424400023789951806741616830300851976856808883096627325367848227839258597168580265989140342076653311814369298342015751362267650747549160044929517686555404590299888270349087599137837596860466758524136231228172843511421655228610879632933466341494469826135982827217688852009101812109964850585723964968206020284338364867448481142741095102937156814999759170903)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_60 : DecInterval.TwoPositions.Checked (Nat.Prime 8411589936562235895237030327566604041621487802012382983902404353212301880290045482124001480678700093166416672035506299223986216305233551088199440813527338732082449719273198604716409903535048737866910019595546964269478659085593674799141317686921593295595729555705362992713876636092803138794275746781073159009625590723385279955293067599306683577634985876909178423352714256445645669824199667744176206999311390139099676300255250296295254582560283) := ⟨
  DecInterval.MO239499.ladder_sound p_56.proof _
    [(3497594151471817291117593901127062410129409513420556352026220609042833192840907064345011205955802222808886249092044782675313198830454890551908402943629610040053133466597912884810933986540209418320097537066235924051513241591656668350281977581513253947754847712396437772082643063273038474350343440853965031513877812486352991639101883308519580431183265299480977630459067753209656438058738448698905354837641730347607529317211, 1480918584962381994878775273010396716498099359308464312120252437507544145534590892920250781239107446664284557501086897153315805271232930397264150356235130620520914524454741131977028840535432014449862547358770207456220545548704375971002705245190909694448869433125738718120924259362967112241516723985708016786689626264720360336249443368765570909318402064326014522743722183451183831999934344227482978418372241351255123181606, 2914585531354828608802700129192639316381172743659381675124449933150503790065542725193116705149720950943588451312773459844994321710221019137709293851975951936814402171845773674473290168867615575841865713987323100872910734483586944307406749282812121981551734682062840253554083577993070908189840849076095270246113402359573926135854763723186009991416573455534856922317830929077299956513563862322874375105234657090262066293439),
   (101430230392682701442410223132684809893752875889196134208760397662242162592386304866005324972718264461457701223669298697584082766083191826005343685365258691161540870531339473659517085609666073131282828574920841812577062440268473379009074865445314819460600831229919146589603750882436556831009779237467224822658262303262503459774090170369059181054347911622064185557359029077236387119845663683950372540769794066698541510443469, 90881506228983204801931880887228935820689731276093302293316081961802321786543878584741588024485110390494204320272327967217678893821125574079519124562620187145347334638870034733127521040760961925716414362673492565596530450688413213344961453578836194067562244283514272157007527621528710295631311693295793881874722499986791774045206258791545803148463134789636657941630498047790356951548865810135619800288470016586898591615286, 27677445681352564978856626155806567366390848338992696629067906130822468827770116912126734243010017566676411123067275276617900631352778338201701629840846955779544169462440172949552085604073054035882000323706960398223842269790500615571410206187127969413684470649419869430465176241490401709504800014287130367863190685017950782373668258272432828021705762342280541021693513162473884924083978276158708646950486784247233294831494),
   (5437051464016186981809949893732305442932104458750341533883066294789565520730862182409448735070793776761896166484592879006284720485205098661567498140828634283771709562076564633160546886560212392214753838202742015920180936238727466533607895806829652423583150831177647300715499796376210511189792434381441935480453715565821305887995423020141177689169834596657882031495185324669079545090749294757184368939425336497992566366106453733333, 3940686898273387877017729046514541399618072409723737081333865344861819216548261925028918457925581906600599231079907682881385906290008336287130086879332947355689893491052889571016391226976355342353088215980659608505610289156173864366176674462508110087571038468151108560536179553147099964482086944833672609444627649529917218462428463428825336503336963033457947856056942251550398119995117841964009188273371087335333620599611579762294, 1348799899228786489853009718044069215021255370884321652045329799265660462941481724700546261855060141103332726293455161172944414071678706767391000671378735395088132594524511555765744143713301315489313091297697088095814067768013128593572244092540629437970101435659496291800599362889510018776470054064986762068281919777404017952035052475262733709801000544858512864860051179978195937457233479493805107800772795508433680931708769681959),
   (8411589936562235895237030327566604041621487802012382983902404353212301880290045482124001480678700093166416672035506299223986216305233551088199440813527338732082449719273198604716409903535048737866910019595546964269478659085593674799141317686921593295595729555705362992713876636092803138794275746781073159009625590723385279955293067599306683577634985876909178423352714256445645669824199667744176206999311390139099676300255250296295254582560283, 2086670281418493918110502310820471873803932390534052677599763287871745064245830498161859116268369465535056182841710031502156487462592470298800573453175687417240862044172889131304848078320164842829009365095496734208642871018305911139589218911432731088499882802583706937301601872197080961137514196642989045657442859621607928521540983508000409321587655275626310432290878833093503432216097649102337543213582990377085417244948892676811678153594688, 3003601321298682615578050108536822668122217885849799096132419050045661908803813699245025430485712475694393558863171981190474945840930188244003438783176013292303562612433408463598704776424091057841373706119049640002933638335328673523218458520413300543768494092934358863066777364547493889954504828677722343700762488319856366719702053916609185528351928868932738881657191399291234999417482880844191461927208345561677357840865050898699864033999747)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_64 : DecInterval.TwoPositions.Checked (Nat.Prime 1301080587792391348852536848319572070325902905813413860918795023993749168805401367532181594871048249506139316380878086408582931493881645320007630844872730972648030745331603522883308545239474655120684603522161204626978885931290372802619993859453383590514914668677467995159535117947904312818349469313077840659347473447531894936680271754115934918233732721406707805506244809334039197058085482617059440388991224649143966138471942912057459340142292688893688582620102874702622609) := ⟨
  DecInterval.MO239499.ladder_sound p_60.proof _
    [(405447046532236332386320098819037881410197333544798872207079792229186162931860482283858995370194023190714450008783439128895359612128562396002301246652831254225106158918687445945935673760292884213922929854524959224753140846547979530019047149164338977020345300183756201884369898185819630025391073580476962066399519118975993762839750127843583460036540570324501070250162860432026917290737939097101251044048873201007355025591136095474392109322123803539, 260327034187550217023169136204015158192652196261983668847315908447033853105969894364996156687147619537839699155936934144099153324865423613939205093879647660502523947674852877881134000397817321836882187305311235172257524061352466347566502669549510392466406092161555491661652789921699020749382257524198705930755546498707300510664424550038587470027203827646544561158652809754478609771988288802000848303928591079872720276494314649599679833856810752360, 122011154846646044255164378284793614629868082199222111684207648662836794850484964834078796777392576630194038751042727382913857919036755687647129778820327775648894771483262994225536535658399735881581831193460953407033056649192687048523869710262052249360541655579723205941320448814897525133626457094922067734744961363807903074609398121894959070341973441652757428330072470800421731096402072749138193929968803671617832119511904766995156748983309065710),
   (114584935715461480750901827006702194474074715336052106220299553191035389622842096102798010295689824295622536644088712421854363258273107896310970831226786698618008661124374682812973782560068256032570376198957014936944416621014394448065355341298815845615777593836966868960002454293314219881988774243045629980406162777113940871436840281505408130107502221470620066625341485452126162211782867763005099142564366848638545377563300007334042366650756417721138239990793, 66292808362965238278184497025965251012342212406715717039925232386030253791368922357934636779919504081463912375566019108729126670795268667230976274011589516829635339500880715932694846874285873494639480902381991520690217129220351082449041352040011277827407975786025809724922599564368977697391676859564264743885868368546394271805100701940233900049366636937733690233938286261330798678764632656354141838257013680697169736930587791336453622142771467784148758957019, 43723929587774912464033434751405338140952582461326608120350236679835085163943260706751026310208199155818622972881511612395500338957461423474445286578588077625152034694415904641974464360468562705344456594216328236154891957890129918667559864275584295445742075505136666105137783292628998645253243756497761129245303211605799119642134926374207702821011997522300298971155574604440387450610932723616283672468195937330124897845923451372376190593448192779327494945689),
   (557924780356943117003660741131891968407334007638685189073239718693717482335077773384297424901821719342255281466928853519975528084854907941684232780820210537156102377929504083569171760394285872693260979211904461675376880759558478903353343786586403921098832350248327559438494545685100930898649806761482720114259214625294642216633729638674087368052791893862512289824722823149480101247386550726067700152501667776132505449648490896742074103676662816513505924477281948878063, 408315848594024605767675124743098968546713834682867057740283636382525649991013781511867316774630932040802113895467134077096277985412117220813335979441992468155951353589450753321017353074261443107790747842210777714209129725850453251615568793065785564674763375752529149096884002675698918999070776723719232939467707204255686945682259334253261703934669596215017673768962084435361978246008194262418005123961194789182922672614763702911899723663524642563238195477806994209969, 194585909076380994583220201483174098531552276166904126897692657425496387283831681939859046699378469154240932723361405871394636746533623686933025740676493569393342263137190550719339959583526580658178195440599103600215962667183344980605921511841050871910510257249296952642610672238630716361577641188595821695564964756996688914655472222147868739917781053223771902499758148570753060667098171266539039319651668206638263969817647556932485248228398740330412843970236375719605),
   (1301080587792391348852536848319572070325902905813413860918795023993749168805401367532181594871048249506139316380878086408582931493881645320007630844872730972648030745331603522883308545239474655120684603522161204626978885931290372802619993859453383590514914668677467995159535117947904312818349469313077840659347473447531894936680271754115934918233732721406707805506244809334039197058085482617059440388991224649143966138471942912057459340142292688893688582620102874702622609, 394991918187371793266093150362411955686514224209957270920217780233299362613329424076606497092854257810143820003503237076985224249661555727826237658262560193625751660437434753406266215484460457195475384171210291557832410084208983538746317686060116666573992107390732989715855395656737862012847365978046894773169571043736486906029163754645461361743267255880249235032432061176369541503299856197917112572566569695579260299874399496408591297690503316202335316170561800707363519, 980992581062974900200942018363366961547475265754190451081364174012807466977025274329859086177285487003688867317206492644400936191288025077636505602479107259177754641924858824392412497016875054123549371339991383111634271016504189548612790181943654851005409891007344687415920440001463425245255885334214502753784047339215236661524764283739023160113983407862933506845929789140126388159276008517733981071610789692557846243430310002636266251379632957286522076238314756801910212)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_68 : DecInterval.TwoPositions.Checked (Nat.Prime 146893871568226066653280972992565746184779482259479064508930072321870652656069246770419039910206607949218232632050868793030890902905073029124445759472791097564645324618726702438566445951769941855641553843201236639877515285362424855362980682864685499414569545533073903331681461917479656342396840966211698941877597278631134116332139190143731476760961137895118770590351768703719164721431635679186862239446305178675381000549346625886491198482059543131905619677287772503746368367840797749711581038458541502921) := ⟨
  DecInterval.MO239499.ladder_sound p_64.proof _
    [(100840599646446819853697360908883782955923952057047399285425934571701959653039872838148233135148020018904195361436746162424377605658937280808137190676927439926986292589165679910814961525475607324336232539458848103816838584446089929886973725611094534588297132108238070842439642518543598756200714531604975110137455579280641198014327643485647776494514131892141405457273320680005374568441633692984512719838331746720085378165315332151406526396553878773241961284234235149281546887801047, 0, 30965170579787342493312822476622156840325684032674776988168020482727535135822746622456840305038218758037668314049147200021173406420549410894838706854909824794062199186546570858347914086668676452606451723738134225799517154356184439868275984637954701407549780833938184200832159296916859845585270265291434369174688722030381493268842409394287915713319957593001210416568045699162589723357438784365859713514673346481341204470935169662238109499599315607766476628703230809561101903949090),
   (45017895789944561934052654150317624355016192998205059387615343894886990550655874183605014570061530529365329989683369273330313924297178432203237695926295212375076760751298654569569453258460431118056324248530217561248967126951505476866701098521762972907438811798899386588688024356523040163012000579274888291678740767307400406762714672291292168989418222522501241420525015808001004248465522301630333508513452542833756902210851587363666892699187085179708833067600640382222300324786647521046801, 19186539193896517955311045959984159421834161196597456911194232662180836755729828067225461231725858904275204153326698624256486440796621011557439359451041690022961677774115790445591619290227770672465293139529140814241993960779725667702545437723538847578705740841492248003608065808773776050962727199705098773968617203882189462915025721705334966327228882025608960349660583931634004721213233924967518965549115247496475239371426665128298525548849919716522597022162462988403452788056998918967533, 17421612165795590059483562949123271141266867862090527751949878781923233483909472903746955877604285337856903842853871682970167846000920298627456923842528338950887679392758525776460112546186383301708167824924709577664652393218470310848813251301356595920529381933735497126476954832188434311015968770448570804188744743359512203394673464270274725256881979190440422737508454894559518943503780159762559969268708536064995231267842759752144694104820822666933166460204760252090713934023663650984850),
   (5042004328473790936613897264835573927761813615798966651412918516227342941673457908563761631846891419288916958844537358612995159521283984406762621943745063786008597204145449311791778764947568285222308315835384366859884318218568613409070523034437317590204559856722009010362018867135366357208370648127781611965193555899579763179435629990975728828563342069775137060871512989765013467377544997189268977058118959202630918866665566280211761034223225511826492693901413922710650362355621899396417799, 2621961421188610203146266215439022126586017133983688762478663280982314030063299645975949115542734284689665345220119492191558922880928991925713614277354133937780915166443136797828184676043072793825421271143985178845627398487433394153489690754935365359954726168453022516812607085208959795646351570284384468090195810215589448203588394142490129309776546634340726703922404369133119858911185224423251874404453442338283419020315292794331407952186587334366307620416626271166530844120257091722760297, 5011952685670845185700701353677839637867755614003425781376501483463125756296388436585178150275906915685729715987804193639216826376719688980381506839732484204910891347973452864907947980947118614169285049099537330901329537580578723378150618315306573125995517418000144223598065137014035847961813031321431465677452706560089530242893907542349502248879021358410773961865462889298662940537970505326389064201479098145130681867245403193190673990725580806510528025190975172742473750902457452160189351),
   (146893871568226066653280972992565746184779482259479064508930072321870652656069246770419039910206607949218232632050868793030890902905073029124445759472791097564645324618726702438566445951769941855641553843201236639877515285362424855362980682864685499414569545533073903331681461917479656342396840966211698941877597278631134116332139190143731476760961137895118770590351768703719164721431635679186862239446305178675381000549346625886491198482059543131905619677287772503746368367840797749711581038458541502921, 23347621956340420568614341570935860513965068318776519950587937637086597591819828086250611405905470949538635743096606479524888112465012925885845518434928809073930740799128221908106687449589863487166300338647395768615612894832677229653345380681316130852355082737011348955943792271635469319188835201456541607425733669838897339090353768426739080390158533315328606388083546229273841938876724256136152249100981859289508206151483860075409406619344719610703910836552942506818841537179966901673096667179729698398, 95588148693486965707004638428085529487025632853215103768747218280709632789479589544241164946076644509234453868594618354920031454104367713058948695168173222132136460752644754408690285734940401373093202966022888313212884066601504078757277762671226842575340166273863581756495865327969816087889575708975124044365028512094500255928707682697343522285304906589001330184148818193144220276257330755614177374131535981104261839167591219908170212875134797499706399472640004690814662899554925573087341743738941017430)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_72 : DecInterval.TwoPositions.Checked (Nat.Prime 13985727405997293987049967802160338980384324485356742400498934263613181051703674382107220760658120493255150755047160196144102873932765257138372731199059444970748359302569597544712263298065395664746374595047947884484460505287100167008899770231896610106162208231203994652550019324606838422531833216936345419689737788777645517857559456365994932172551406471276692342928557238148236564625622318703947307944781229244901035118607140959760380355659933860993024597717157585720709328631017339203099781843464612818254745270506926810476041741861531293529) := ⟨
  DecInterval.MO239499.ladder_sound p_68.proof _
    [(9401207780366468265809982271524207755825886864606660128571524628599721769988431793306818554253222908749966888451255602753977017785924673863964528606258630244137300775598508956068252540913276278761059445964879144952160978263195190743230763703339871962535369019081480364862275912954106747179312715025711531829897377777849164267874827812472010367113603856091668328178246037112086330914282923146530739014716029623009687592697801590008482465220331999718512027791881247960679949946922352525507710429623549614961, 7850076459773011125321143325006585375145549954677572450010716149139012340878685610026786724546367410151861531273748501146452155836999666919695075236650486572703624577975436349311631464692672139790554664512705376298063690910396726483981012457720709531061494705012704632598849843023299845272852844618134589556772484586885413730830879574594143111802872484194201344530385676534216194064390434335139538043591120282157915262740144194656423593000788181723413736412033020689448879625094275947946644761858824478464, 4183998211991940182328413841392915873179296180750055539569584908369193185997404945911597196951743980353670311501788884695666813828050500173540660174985195931606063104012004203394161519643445678452591079250284926100483561297092722182324475160502298485440711056637162510327435813496760508878185981726202146435902621289654985009361802927494371787222875381619805979169556901115448664352906457916266970924240096443895685171457479554450136800965109005623444678546103099541163770779422104156995244087542196262774),
   (496798290673302810075952155994598989379884124035543751626264346096579517125709769018395295011007783739298585678940490773998222457888479147333702518400989049716466518589608218198438596042762691651530313962249008454067278721806831093607409609776601064015769654293975540752330676860298945504709802739266902906834106715017304458932583084921505695268353589837456563510358417354956892347280780528342989060700869210388455367597263743714123624753023238533193732233219851397295999761787994603822453325133065799202447223849279041, 267588646438595251132255260083003722218132874325970608300244732301765847047436647175779303757648291979850234736683325946680783475129446819766643476933217125515173188215325964757090224546154468806562167494693394263270521018392622190329381786677762309450287786082778732654786341117379879718191524091424218100954913137598240847410390459553025851503537607205090108452565625674165213763794252963374609918078911048487264420666191912717693334850751554208253126749483840859532692502956498526384555506389312856566040728560003042, 197337014002259032595262031319704456033653216370573357322679091180712714272889327825872012864012572978828890714242761163124431220856759176841170227089530910899369725854253524908873567605606149999687252782701055711475192096769222282385654983285192313990832787764392460745241830160795965225922146382700914733532285222336433229868692014510711076283836679882834084786093233888933651481083037243819762470149389463797518168197418785389127108017745318201141951318738434973902947801915949330810379767057662934846429025466840339),
   (102399527061043300534851133417486740228322774091058298436805786085907021904405289076784454244092257235723757175627179646684015770484443235747347570647674952194672421310364603490351905828564911881288436045159964009990192599846977353996923196894835335379720370707307033625329022726107382935382885428421446423713214045009369742240722224850914632218953059509555070641544099530326997073068554753361236644840845454901155820536454754442387800035713383950419145336786634577774740322808670319187379628282947840837327466591435092431630192993045441, 36436340494249261709582961382887627174189092623961916363313071373666335748668195218577005875476342869801496313477480614545442769725522893668052198740986840620250106596758853560385589963757024636582609542366521565583663973318974434760834213709839001626217113795653136808249294549031928759433963338309613179264282518282757605434433228409273322606314928131261111292926467202730034124747946699748242673281433400583936811119045090176663450476676468673097985195594215226141113106816048519579783493061092503278482436662262725412188577711785941, 34085624520736404367964231571235987508800618829240413536657550276595494704356215580539216177919292550340296646545941690722921940354045566726849955680260291381219319295724482616158492005213668411314756806029538713088312457605647720316951137934126260173879718123111390197338330725054612968363645337408176639887922138779404535168992168505173771124126223102556215961102814046429111489047773722475958725865674365054494262318761299818668250405741383980695408591767711432369854280672402762723322891531691796470463342074641496071023160739551098),
   (13985727405997293987049967802160338980384324485356742400498934263613181051703674382107220760658120493255150755047160196144102873932765257138372731199059444970748359302569597544712263298065395664746374595047947884484460505287100167008899770231896610106162208231203994652550019324606838422531833216936345419689737788777645517857559456365994932172551406471276692342928557238148236564625622318703947307944781229244901035118607140959760380355659933860993024597717157585720709328631017339203099781843464612818254745270506926810476041741861531293529, 4252156351061194577122214935375494776226287179161578204142370060442541431530828517055407466286710275848940739277601871684249429824037425296590710122621273970836173217739927735126162795963439951863756707207925305915493328232130947041201182872692887059344506939557451713901213252613283509428140348494144056570233520069079102915227835779511155641873470352312058516146869824427827301334098692989466123338938761292992563498926061765103287326052170742507077491397676648416156658797795095459332107488350139338098254165298249421023755177944792026483, 3576656988039629738921654602965740604842040380882606038406364662975160262787534554673115293631459475244574623160932787741476690160012756748660347227346546337836973053087012176558762156346649712153621080348439634759016576113526343198086708025268833704753110624616269865045391569673101495136366663230401077702693761897976580182206775229603121366540228449611907559797729626361111209622358778216719800482885852063961526871581705752690579289713545740639430840393617532189878879902874151789833571702980380692819927558669116511921984056368370076593)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_76 : DecInterval.TwoPositions.Checked (Nat.Prime 571780307879832295289518185673944177191507585232486535919076061425041830947552795177959748363520778782405677322790201056957283177170871557359370416428820280322782338610108460169221740847300702389474828787028719741561357237744946012755315036940021754453665411327262331012020717558151305119983007081329770670254782737118693300203712536895676505834395458535169656439010789175865081512513427691029504164466737869493587606869885847817781076543451698346688718935767826245968702146466532497845541143819095201747431257813319646138449322143186770512854097799009) := ⟨
  DecInterval.MO239499.ladder_sound p_72.proof _
    [(2402438268402656702897135233924135198283645316102884604702000258088411054401482332680503144384541087321032257658782357382173458727608704022518363094238740673625135876513060757013536726249162615081827011710204704796476290914894731146030735449327822497704476518181774500050507180980325251755630624651307524770478140025033224834184607443324425471337178413740327369313326954368744424725895999702155709399218396273330059631300555216677552839813156912361149051950292806961667293808669782058317111507597738147605676509821317744170105502438385784185603279617, 2047035544570561779578497040628012551557070734381514898899049009204339828979407206448286877091857376995899449862432671384168428745293917439419757664688090381600786847462162156945653527611158129404478388094723439622672695697620063173582976863592583398366130558337859075707597967646450343839528239506626126188642428208217301890952634025706904833429106409194788467277922696018998026055045041534173435571282117412896470125680810948477928393050005648065747080423674088947492012965929314248973112140826961019949655350970590395130016848720964236657090196981, 2023622214812565163019680562636905617409307170137836945496807378253406238259913034381431266208389457748817997854549432159046626882589766301833789305360488952683373166444829197235473563179337478947161086067009837459435590732254313990738975177495600884586405070106127125983015616400007788051248007158043189896400760028875497646960867614113479451718984469705140651694630060376351953160388991242644246898860523019826965898375978163310580455937193414635721147389766706890666978908150162895481130479594776546421485457880202410764751180203631864268329050805),
   (4804876536805313405794270467848270396567290632205769209404000516176822108802964665361006288769082174642064515317564714764346917455217408045036726188477481347250271753026121514027073452498325230163654023420409409592952581829789462292061470898655644995408953036363549000101014377195730485799638798382190042784044423438080513456724644088183042399263691738141206653135866835218907387333123812857084685224982631321981634836822731481293208073836877379113870975191113943566120260121767311620688005571999448722932493277026456236576070012755294396386440315403, 2215727115301465023312810944933065178696948590338170176334174839541748777858188866110127046790784855958260818542589426308962157611342993902191504151828011266267092523033083765898138131922681950446942067697854812441875240255120516093745954746827467271825455912143384105270611572670697465604378718497752394056154492821935251787594339742206921820916512995031232279903291207961257768212779335578608360148965614248002651182707683221012716832374942782192983926779815985473665305816449628828451897607934638966959647824245261883545934069582784222734221226005, 3519223419893583854048210432332790097549031491322478027311937519416538284213708535188643493291800213303235549610207837426240197557645893441072873295111333149857102939102662392177482381862618386236414471267055803405563881017968175841166896557969999997065816379223123531239869695919672824836708464340421346216317303787507812192401188757474575523595328461789499922882338977917207746312711730893238905384806227445718831222779671738553521907585705316490211948191545140495114141870292730982555851965954481251221241537456818193015371074493365419844834158302),
   (33634135757637193840559893274937892775971034425440384465828003613237754761620752657527044021383575222494451607222953003350428422186521856315257083319342369430751902271182850598189514167488276611145578163942865867150668072808526236044430296290589514967862671254544843000707100956236360441015782253342723972896953787664967517241285268019538282666960662684950113353161310277957968574194166678960368623626716349112464553260630226327380574697183423922658196844104236764505168984694461375002938675488928737418979323588354441836691353062315678937192266254181, 32664797622471181619089095804283022375657112874873064284972179765134947288663374816250180509430266253475921565811672841090718076479972165648404847582126336773827355826229958838442410429766788436704486983103841275061284634203672358973310202162498823301867532804121709083571945104846433346004171161414626212799963575963395332938560758065480516445242964900671045007356164194548190473183903129550799213536163102076164199488699011615846246560838044074826340441659107915835271277146384217606455279843607236799832617028612724942631684297957461004595835905196, 7526656762800547424686634906845565855882868486782730569539860319000494660957241275659187097132387411215779773189627400633073857428178488144780920379399929145333331648308676362010503502441824771927970767384274941795328788001177184502907398365661363956070713135273536752719967493648273786478640548113748463914035959288177530864076386173065725134143000715199091233639841578393688253725372695892091281070334176851189414100348061357907640867827186746402330946807776205466866560216596334052955863223151610265280545266513379605186939024592657657559607926759),
   (571780307879832295289518185673944177191507585232486535919076061425041830947552795177959748363520778782405677322790201056957283177170871557359370416428820280322782338610108460169221740847300702389474828787028719741561357237744946012755315036940021754453665411327262331012020717558151305119983007081329770670254782737118693300203712536895676505834395458535169656439010789175865081512513427691029504164466737869493587606869885847817781076543451698346688718935767826245968702146466532497845541143819095201747431257813319646138449322143186770512854097799009, 515548977305168998480936068416915757968080989778344571394789643488444253454215919634486226030721162442999673581404827905902135565313003584425531633080316579122935183992928135901405505746711236740304160217621459854536584988825551693460250431139201960714604014532003676887328085008658960466647124224566448495694604128085037944333200790967880684885977009531498028307344963554259212052603315538573340502571925112188695701579202340808583593919909731259527030614987015476140928877275248943107841617554653210936190370662094634825868521002479384900776977287790, 5688099434796918728429634611786167632103842515321134426466339123992413038983815086752973219360832056157107821991563207813335426633116635797935263666064559512872809025440263021691258042158186468643855219166971513885067955077745507128348695693855586455653249273356646814192922586339880318348557781746562004253082281461990603325342470110662780765794506900553411020355025976954783753709243278831041467761612448949982263110834228084699080127947541630327734840116073827423273997660196195415884248772651225363512335626316461326151475457093288082079407038668)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_80 : DecInterval.TwoPositions.Checked (Nat.Prime 889681693085159782390005599871323431411718363118037096198078377518147000295670716527639590454186298570540032708732674326029817622162926603412536262141236145691081913938686408311050499696231495137099341031176681893567645347409047407656580572138264830941940940338141428810301078501458904923435030485468315411526045739471847162537141692422731604100314358757417828398133166492378565329604048401690461943906426018718241063063636050931108664215843210501875809522105812630631835272216811051996015550524137360063346274074053196094755371178230390402976769578356982456666835084727829196517) := ⟨
  DecInterval.MO239499.ladder_sound p_76.proof _
    [(1037781258801895615950475506998208681602586267196963062693123051486450923169808323247996943279790213490066304340864214918377468966565131876607257305818308808785849944577346855207137459637850774836896814248457126330933863386507077013150896792046139484333402721558981130786817602400645413507183708801584871549885911164814313177542650339677792885447573724513078145001734790747811418249078297830232249661050240026135439739450721252025721396321175332004006869150854674768797873173655066544653712141659199369978483754525225439247277229255195818364739439824741339, 553356884079036294831071543036303103630600339249790983781636948027380486878296801215432372935730218569111468391532039984086691165846862519757622439436818687067239478454979732957632502157045276342719855592534273476258903424093169960249082857211087175071948833030439252353106888334250893197268685780250556477279390031602658499743711225158003330693620748964322124774142092900873687383525435468427810458261756462526525180105599655682215634739420209982033844287761486513793182001397258230481419336103882134377106280704133398645319210856030399989292617107405436, 210888905757604102948833358520640573154024368038117709072165048294182018244814027951309422712427939624827179589292446479801129453989791429391402645323185176957586941505103986177041420685560050926743383891579385390405093150584807444204364475004897954054894995626547261317144525904046824982995894884574758959009803953994424153711588646337962572903063342325561867356501780650188619909562282574926538333600151581427704753802348000366797720156426704903454429343784390685777797719195694406369867126995083706338085376947032773481394730461413641839231175665242779),
   (1457666518331883780268421946654176915970311068318587120895697944994817480233389601025813258533850054077933641010873535410138074532968417668750677004495090734511796046303396815477090068669865560485130428396568631187303373578824453865594736483211215473555213129299023337322033217514268096797906463093620529880281287249866608536334895665699015784323698308144160283865110805313401026261102251426081483742712015545407032341674950379163735123926984613415328638156573855784302864060115744964647102243897200516300163482357337171931172765020529824165373645123296862354319, 95899738871547070910421138825463104993158541646309743341483773967779026840738399654315107828850921364788314384291519466242880660362330742712995944795510705243645678732881341548174481208428125987192958373816334130651841005480706342171998441781442304630683081200920891018998371188361204182382777226785714539042281043484800896074220847411919513993415426709424760841119122366444127014235397636678838824188389563350611496115672884195587537763126561182090722500447301988334455266792156998558009397337428393044988187764115159763783572318771276349165532961850336980640, 1226723739945220161553863328976442186586476473772977665021311786428245812096671244854080258399142221943531512646522955757662618181679895678436190300257724461101977354535102921232238460100359021348493805577874226732999691772948401343607211628831697543004635672283613904540700644836364804360337159400499367280616735204504513645818208416797499135930158705820650626604023117427913581581215973047805478934795929841978109147232596291678560107560655979142272895389184441555468211321817785397158538685244123207375573067208215089534511433900338044453997365077942575241999),
   (967120920250691595462250445790540066792654225119469634274910506961601543245407465371798374265970563079194788668766286285635128586537622007521349173526366839808010346433007291958215902040533043146190455589128182871102543875089818055113871003989111552670624365322281611659724022890626422154590840404192315186396957000804943508389722948526557383652774589501963308777352271298361475594241183558227777725895845500579997711297155524922519922392967860243581129775777526998588378554608346262540228881563176625340280992429121784479835698134215493060803980987331384723141763049, 801358170275615826874378689580102987012668976690495966711821387913170372593743259545773033064048082279515193563264496645219493328471268700506994232314136882451994193984096694309624407956036890782920988874679769157866583476387070944337512814068682003220716537804134605240254600597982996210873125191820614897481911001511543338029923593183339738119196804369945244682512756964439433896436105002282185592954103351723303429723279721686585950391038806091781886743850359449624136396534845886885103124729552438211952148541934982013076710226606945125815470187386702811486997814, 584907302518862782847047149226809237558900501460862985617134081239787740669744309518780988038254674400831333959616949807103457035256279113227141910267578095687443355912543838623404032069908126589704999499269929921137120562736441193845203839465667674213329450324151764769415129849403199546122795814882022289785207029696732587949649522571651944428796343741098481031600533886867554448583500964937679863238501045928529633221957554952430979166134913146203944039590666934560228289199954817056403836216616978042360805244491295536204241296083380744688410961350806044660922675),
   (889681693085159782390005599871323431411718363118037096198078377518147000295670716527639590454186298570540032708732674326029817622162926603412536262141236145691081913938686408311050499696231495137099341031176681893567645347409047407656580572138264830941940940338141428810301078501458904923435030485468315411526045739471847162537141692422731604100314358757417828398133166492378565329604048401690461943906426018718241063063636050931108664215843210501875809522105812630631835272216811051996015550524137360063346274074053196094755371178230390402976769578356982456666835084727829196517, 540611918628239304604852242719915437958107461934575593434071186775836626018469138396061091527502302364483525435787960189666085688939349792870376179722136820064206807282074213179213761208251268313433260181157800015315685095534137104720220662644837344604966970549508984196432352581567213199621727723268698770782193948699675179824969500452656365646664098352771364315965265288983551150528531178953110775680554491681552540449816698117134720300881464352639293817752997388259715343327559746825545916311546600377778496236421738662651574929199152793873227701089673406269736266675145673544, 330688265252450879301873826376692045230189843543850684575805361749395211816159164421260478039089851093234109742360286058884821285860355739414758745365806386696063098637579666129016190944884978815170201173308119397485005523182669798085353071906231351089737322834743975946210304318317589558225686570273994552439465751326557997906062263370552477256617321118726970569886568361638558958879426938507653411522868071661774878987806689532164688215290874014586274137800716983135046018759922696201956827771024514064958352207777752899740947002525833483056390704226589276032952715826582995773)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_84 : DecInterval.TwoPositions.Checked (Nat.Prime 92172356058362399496452616393972962732734462451330091244830668448539297965437706804529274375981696983509964983105413523095977173449725098723803304447048681290550184351254566888772726597032055822054691389846818819891579522326184057308282371573307435542041484756303886306901174007690264087715248494848868725684131228369964240101747939303315856062227967372255110161901221890496848620223032658323812555486454240428151202059347408782623963912005451958011537198895614409712625683525313727785868394460445602728881829932158805689748401297668224069702538147203781802810034009503676475556442208232362843515553) := ⟨
  DecInterval.MO239499.ladder_sound p_80.proof _
    [(3151875334092795561073072838664137520462294645018270020700932268033539377947472647442468777102045799945852173877227245334825834890036600077909592215887757293339795896510584338723558605273839317822201835471149630944342097172266032251104967992914230816578014169335933639846253630807118462472253245027672796412789730178968507792538520609491899840728022954462652387658216038855960634472727137556836836157093426573312923980405546285569033459842977643978852426796733937067659188565504050933886235812772406397832715350247506687258355325089440050810023591179525518013922216375622660743766202871, 0, 722776870258493357237997433455841376155146167278159381023170740832142079990790485998248885856240582016214960334141394354567140289874977489252469955173951685380469966808142649484317598917950721281811152758747710970325501133490116400127789387323848109591062089233091506373328208282673845290254657681418327234380752455203211344776827750510438567316518652708567392870610707087690905656305642837603021013380159579236134115817015830703848538007931166302252965628866859520683957217092680198253355279092270140417225849433412525903168352322783163258419024135095319100162371839883903282345383967),
   (617767565482187929970322276378170954010609750423580924057382724534573718077704638898723880312000976789387026079936540085625863638447173615270280074314000429494599995716074530389817486633672506293151559752345327665091051045764142321216573726611189240049290777189842993409865711638195218644561637454811764766112372610582103835740940238548130426505716460578913142491016461273715602360601556270599622067525407009994618793902845769680942626128740940607559962776160146644386901486969462313904057982947728299778262895547119882759994184428316766976755290499692119290147135675121379771158831137943, 6944899178426619944810445754004415699359750085151528067863882822570502801469945781673207194571930640281893221045224456451252107373139151577882193716871308800795834207606439712529415400695166313639303660411120154867486547167421338576841222788163936693681092973698314620806109243439652756636947161491797895974677748465605353036021987005589215913760245182573110189702448316592717367539587188176685085155362385351562598631671301187264135757603934756117284713609344198971681470191479751318325181191548637452683504436639446582916522375054783079445011023692339355255936561320824629717459871692, 22691707074607057014923451019182367600308020495274394588451299103225788302898969646597101723943913111938763930408380297402142640179549276247585320467084702299377878047482319861639586467492624718723443029536294881786487124017238493066500491645757162510446170694997002408810775510479645453465386134652676988219349536450630041944625242447703341474776344705258188734863365476141952531753250253571263444197489927362303033706300930432577625635332084915111019161555086487046770145022280127679298656356265033110130548450596399209035712560571763549994130706102457529933478589784189186544212116305),
   (3554016804219027161119264056003617498423037894186861056102122814247402600101034787584358483434941619469343561037874915112605593511986589808649921267528444470882433775354576773332620000603517928704500923255242670057268816666281110773958948649194171698003569841173166741086957439054537092862163100286933432479842629014427176550071700967091766510664183022838703201720177748527758788384296885750966273004372543094862934679458948048891101060537376574922357013275773685548875888955271600482872611367223152950544606329535325795295032359339639502918845476046410853555241500263065858345056099135026843, 2214150909887779329546713017125408573087661694805404329678464583221144357969502038818901967898135978662822630293757841509516931084608193192330360996423481193742864102384214996768097162409610256189526390741366351468364150569340679185893006652675299386975589692320153400051920146877293588006312277656964993351186208867062954253877918921445733732294573845735949211880553086683178049650750870245410539628449737544138518186103622754320559915018673971287690838735006350080594708082652042612637438993109820790734097058271346103178678062055844448160077394931268830121041397640605162945590009285320493, 765574906886929359662016086891590099663266205775715673902040960544445553266618568781443230408687423943546340725917732662131172849339711521709824304542049524976251447033775747290129253529828412448993839793920640336114658766741410782339632542071761578589487257842826938171463727122368182358861232855539175579390374423236128101285917617109913746095755584988944182604553834161208068966842321775104802316434496438135938815249850247578692874448936304043685168767284661579132387189423489830459869534250495821872675190813371059697066674484288726025828829149348977786395980360426317870394794461150773),
   (92172356058362399496452616393972962732734462451330091244830668448539297965437706804529274375981696983509964983105413523095977173449725098723803304447048681290550184351254566888772726597032055822054691389846818819891579522326184057308282371573307435542041484756303886306901174007690264087715248494848868725684131228369964240101747939303315856062227967372255110161901221890496848620223032658323812555486454240428151202059347408782623963912005451958011537198895614409712625683525313727785868394460445602728881829932158805689748401297668224069702538147203781802810034009503676475556442208232362843515553, 18163549452430869144307311108856640785569363267511759598666371143815785840909799362494517386000471541843511454965065873631593068957463958553057278844939605178804130749744239064414333402038291143053959972774270299677737760578809657215562032063941170956739764010667749224520645829859307280806364491584081502331354042701491452767499048817926637992067410879462697505318507521670274267998108550430643072581783770153753904364097579570402105185113117258534909518036955576592719672662229172317675398197357436408394895901578950681741797783258009270768368280502626030350969063721715163330443021234707810645182, 87565021992304319744589997352212121653847974072106312306122170769537052343332004723881488138289193851544015562626357428538502480359426522668532623462748770982541122522564164858950996416632118792593136624265386167550036804336955079466961809378440955398401116180693514067281570030210675831951081798870811908694516960281146278821697165234978364151532023483905332198092456577509450500497881426873669549102566958239785253407371379208425986983013201229642325926401609127721822694765671476957852627172437369260368238328394800366039663513990108278469931113893199441838045983370618727573227283378236895189538)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_88 : DecInterval.TwoPositions.Checked (Nat.Prime 2375937241174584899304180521789357358914688535751991020156340009647182939918988827018768442177243133015845776311628310840679890280917026449500086324413924865580921104697605388000178501732102157528197740514428810798219691996672843942877143754449779337834212468523339150035787463609395119707937818571614903851999536391581045509173604383370259907729446552898684904991450434035963458383284872801239331420707536353050449672148335796966294698351542668498874818809945814201537271004486081935323319819014301515503576773258568371962726102294699449824056183393471200247019211874684690642660399345592748469014509060383593849030784988085728556553157319698899) := ⟨
  DecInterval.MO239499.ladder_sound p_84.proof _
    [(1345071191959682495851733031037247445158794010552260021535813944669533975209632455398495700968700904080360918998457299542539594892151838365676461621795781406072998840237857894607860399230488790611244111452034627038677819969306003948299764648369275406865011387048742612876608832294224023832028621285329613816289988817639279525595023596211356508077071710470137883736046511757549721402646089322787589496535462440977499564745127710064002792351060405676440970722075168078540729542231405068248540274119980461570236135496192945134015257147177331442139506864781619909006780069250257202456918523004220284785252331, 65610236365559507940987077320494854247150638967785189871704610565357369605918199805713964832193996322892823286310984873691823711671620899030264293049923782688868157358211047769103504907282100620446380687517389275399632601726728976170297764814575711294811978889735634651621275998841489098706933217267566659587347060232934567494808137193672739899552012319760550304451970800933329521557575449133137205402362391105264347047602753535721160362829900761524987508915818771778282731531959211484370273976476073908199454965510195103346522507840175879790728202255073122183351661841103196864290439915871964096295487, 907482271435866555828797165463927883035993845297407060020278729813224325625036234552645676447118097044213768650332374407896571687223036254395357668844561568616494326941907376737244815633510529182540222751231151889275247849278392256277764432782173177418509450728909591217849924619216704330554928481028832813587676679584454587345207758865927811117771528611620418466019504467089530286128304359001923062560196236007148914570190277612508982204401388542651011597857017632922879952970733609477857971773518272765417436544896187578389631772720511173075363791130695613622383258649563876946408465345046616966944866),
   (39528462057147081761012004720161303846531128389788551713200825914167852132708025485320317038356146193503549389499566433080147465411570763343493601115722721651424779475305352527717998456768785948919222885595575354194132143018303155535698940569814878207252650922802930817513956860942189536620949879567784110555896250908956754655551235451633443766610542102307275797489139918750525680424378469362963057874989345619262211915265831423482757754180524813806062185339999024537793922078498526400727231812646865165629456430972826448562474183844986836183807262186708290884555292222870442744036947052419457590668781663907190210610169, 6613812766045038157944079336005184241390304508535229875745741003005397690231320437914717305054735387492384646275970189562304014691680630193304622624533828649246675529682608287181491646413725450156494781199952867136962896951982568802813200139744232758598991377078871344886204603323681337695253092806295809919139737649473778932406712373468571513559755195164498597920029416228064330482022688286695896102888127578305127100809470873671907183766800735690563731996695679780679115559516170920273933242784345660170243210996437566760463265491752056302090785715086454524498990894828684367999186949670154620241559227215373100625336, 25478665591520294046176875303297829667209960842296861836550831563865516938589109951904329680541448145820915060390118089799378552110536814080476007206031315996241309131651486341926683449484451860798936480396988617403796547771898589495602213158451279299758953878648148952848320414702893385018800201720867169295306900086162719042010611006439948720565924493593182034897203587410960623210323109959967015087732348278516111005968932975937816012721087290737257167978358275671606276696709111075787185030012140780573122995021077138776345761347575107168858873306776298923168850087782022891270969325816440072199824630484298044056860),
   (705102021359057312081347208414071092655683565951801674758941906412452497761100187822121890870101311238408945850641810203605906571953133664143166785125402824485765857230340691600046283970250585760354132307794798557984479980697257291125952437693722273787659645836150521027971689430186195576803207836412199737854004775548793181958336518484079917534402558653760652200383042485984829060102513611257177488289245248723319433751263420593667568256119022567874168889376974760575986802992596581313659644324667787912882240860373393271651906327024831403324705780274858561718786488626369327630106793399758239891004464077907764901420473173335237, 70264787165856812448472822477546497958751711028102923007195010634761747095801502154077774468506792513209103462968734281545743355090685222336067436451673319002189509627629502763761763756820891154918413777180756214114674686023695617828419570903732844814787956356973124385922150538033150869281637502222729905268013009221016082497822836009980406533469010175442852298390555871255294833026536133634645011396617242562686501485764175933443623145189634258188219537910239389049286335234482071910540286045950976812808850878988401441889718237840172377267201675283833035522403796147669374275730462972576532683849410041143051740015945970457663, 196735347503372493590150543723360164679340756664676072695905591790124425140216839346405901105170258599357265543367309783772251077234136944879274399337772149450189600524521500117819386601740096980159588210028351140104395283572626350186794322711975230941993641784158331307083256780964102897092361509267763012455810040705466054428011319787462438201170812727850431245440118360534040628381039547280106584282926653365701192010286503350888884921196070265797498895217162118399542280516411151912898290920048746353895385392831041636105988752790889047216886827685194527479690264770500313869056708575504994115165550005599196602788647605037003),
   (2375937241174584899304180521789357358914688535751991020156340009647182939918988827018768442177243133015845776311628310840679890280917026449500086324413924865580921104697605388000178501732102157528197740514428810798219691996672843942877143754449779337834212468523339150035787463609395119707937818571614903851999536391581045509173604383370259907729446552898684904991450434035963458383284872801239331420707536353050449672148335796966294698351542668498874818809945814201537271004486081935323319819014301515503576773258568371962726102294699449824056183393471200247019211874684690642660399345592748469014509060383593849030784988085728556553157319698899, 2049234593574419442517578041355633474211194947794820608429357007243568794502324838234825385487402801131942815421742822041238066664824350579170758993214248756292080864053811108244053320024489978233910167578823408933360762719544544344477011288104592319125436983521785199304705604282143266706792905934384485738276687923783224251824468488190603797647398013364618899989145184973649976503195429585143264764104951853984712373457761771592395907056075680308457895943997560551662101422895184927547017887931991401033518430264529733165469307904164271891524687222946343856677915154602667491798314031073112131808393487738853884239623322335965625340000753437954, 80103955146240663190221140518948287640098598004139320261858312857965257727429134269674577913581165822744721813064050176753430251515666439215137329929711043753338889732345789279284222506085292822123572573970248407598187165898873842810889820483492592697439617581410553958968325239581029119370961218513626739591249939125667444118616872927605876397425300117411450449146982116242534681100573009658178623237294794306399018297599258012908152026510258800012690955209909599083230233871234610563744784065754535701428575746788049611334809236441845040438648559315788379709388166394480472509431475626439453578053326931404537076284792626402306710627577268472)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_92 : DecInterval.TwoPositions.Checked (Nat.Prime 98216475071032122645923138689152502252572031560005345171647717464494188258699535208079068818894554390548703560808179879628496473337910199155455075444206860181539048415034593404137735994601443314048881289458591122168217102631906162587304915080304028005394915265099211330908255188315491161652269362459428048133224602306686723625441690736466318435469676987200982399509297493728618511714278110634448232785799250700923840706971044698388233704036533124511573702885520391445637686745116293593789227310459879958186367111949263902968493924749154167608923839804205681350159567586558051334055601671287561034663406343964200739092288803202495705003009707280890739507523246723364136591) := ⟨
  DecInterval.MO239499.ladder_sound p_88.proof _
    [(272624066176446303858155164877064447237274036265232743088660479604368723984930791518687922029142243088911509113359521904905677135804153479561347003243734285720819551376743824777563622226939989995062210593479883569239330161604915812825635822091162618942464809256049779307256203795252296253059628043315285968786047573348577652788981914441659025717553623308247344157293193997697185353717199882061969716966420573444104772814891742374753821128730169763524417741315058684155371123840281034906717122485798130968173581603102770707100797941142741613744552501161488366532920876506875783608903651882971194330997649016309227641103290503316458347509803968836969943037643, 160068046480446277136203546976376978777485790327631374507850921521608958415622465187482087679283619685531414616677145487195692461670482710864408117697196180786895687765560088881773450784168597928703073752056589272123254772453808786737748683101150633948029743118150714034803355746387688791046637527997146165589890071052528707306399481560338360086120915968956953726973802766382506416320095226666604230231576316501456266263824217291649708415847372879100455774316758427918017207557364396513812438314562119889828231608302394297823324323226620658223038255675398956855053027880534531187100335343578899127578323182444291340692258108051475237504257293811614204209227, 107049227719954827828254658853754050948009888428962431324769288012991913863681453519377433828797635228103590444187654413707076366958484959465699273995134189490325793115390994673552454655781969353488155354533400464520008930709859219138833349963295258163352046825799345265344830233567851802027043934386937369276434270710743800062373261922269789602838784789986856666853845220264022511448388424372434992611633368835300385199548165625705895297875810414651665335409827730885534684854526868937785181945427683878674347872167422886012236233726570437290716443645926859672576937951483206174491314242039005441671773903632516934796715450351367168528853328246751461969062),
   (118591468786754142178297496721523034548214205775376243243567308627900394933444894310629246082676875743676506464311392028633969554074806763609185946411024414288556504848883563778240175668718895647852061608163749352619108620298138378579151582609655739239972192026381653998656448650934748870080938198842149396421930694406631278963207565097735561612048590358556684416406882083945429178633865095846577373836418190052555440949920053785784313111066808021509418732811468564917775647932784297535751552769156654394476545179526854667085644109665655970007728040349893729214413708935549725594425381281155204563818135213364122933453707298893676862436959569564979353569246209, 76852640818505954611874711356845446122810595534667151061283684803160245375648992612057334501021441896394975926057575234588064515116507828607283929719640944290118403921795504728176866039397798099966272629569982151128567684330363708980962225301930115511606124365039550307479096958076738734068216338125802294761729699693260386424014783887895902494452254646665012596339328128696542729278679935495335782878648990083246944232485844851490900341455169148641618985065184627098841534937317377160973721736329674120984059118404352570000938757301121635927876883506620717156365003826238988645004526446319286802129460606159579122780335052063543541449388645313276790464965070, 85360642103346904698382178491486687188158738582945428873584224670778222107459028417750806576304168847575670363770637143338935929998329024773560900201717295141522286788985653122555593376020213314042461836933142309952239783229471919060504923261347754711310720363904270730852235788068574536036079008193519191332817378174138153609883325492139037726228718845472417803611378742175322833761359520212199961940416331615821446139248869130274035272682792087722542459924823421297478348123413910835302679866780238540485166215027325475297457647803349711768860119065797805582263859359317244722263367111175535832502333595261871613765027906856922084491496159797070650429759856),
   (78721491346522546594522591513733876425242782650517851770052953736434793758400454622972936066665240826155439697035759274175343525873073028910832067971423650302400962144708305170250941569598277806626789903745529475265974778588385448254355137142619918330450500955880247450924145240285090038955207100144214137942463282669899469500893035066812179863782849421313136132010461308943319320770318253887703264489883439405319935341734193642509655611564160433428715401506518691578919907024831648201560944492311390893854692140729265318947240206218024982364649754840493027331511950744361300664939595284310293742652647786504042791191252060912560307047490120557437486413487401680473, 37276453199690980027941875020125716659632160623779099412452557672022607313033057039628107247413705555175324233008279544809965423592820854800869089511973807224625056859789959547230359123468017996691324078620323822429302162454559355581769217114747290480589650192260282907714377875881465613251270277274071836418943412022426999666182238670733341689159028893330800152534823480883174942378699777811080457290255275404455021702443049989783574898013258358672873022079601471409310758391119919295405264406014604523039030683417146975091451089701164436275453165365680927492334867548479880982468564572633004759659905856951824186005827569648946355733423092358449417922273955931240, 60117756577791181803824964302066730784801126517573977849454082867125905707752873254725939555004923176109118972053041975511991492285418352083314272691182718274983342318372892602039431775384286427760614657762090992746582918062753181191972553344936441016335281336175603868837418599634880469661601303108117591776285491438007005716168184288340980969431781381820640020919069228186490731119796907129062308367386143739478878774903652471967173744640503532204542344554448184943998094807088983572525802510428062880592386986421903580605239373127344967814288543393389269599405578845054377702924485164052264264915192287291819061970190414947110549787148087657884074334837209205298),
   (98216475071032122645923138689152502252572031560005345171647717464494188258699535208079068818894554390548703560808179879628496473337910199155455075444206860181539048415034593404137735994601443314048881289458591122168217102631906162587304915080304028005394915265099211330908255188315491161652269362459428048133224602306686723625441690736466318435469676987200982399509297493728618511714278110634448232785799250700923840706971044698388233704036533124511573702885520391445637686745116293593789227310459879958186367111949263902968493924749154167608923839804205681350159567586558051334055601671287561034663406343964200739092288803202495705003009707280890739507523246723364136591, 20454647046527716616664270443991809436794731825176596033144096776721058751286840997610166142223872266700125059022828287243889141761548430744727641850426351117204829178782401758355042044046299265597956639854747624890012225084390492856612528662224572585857876561381338187263090405999923021359321133248442084649618159718408841061830986839527499814642525278257754308901409505641525299009407607773134354216610025195903749856124475031639383360841734250941880494981252652746844813448714692813723731269987887174198203260757767611547907350740529058711499959770575727627806876399999189525433384851050217744447383189997844970657398503350038172020463556359906105504529009442995342901, 39840140028051365793543014467661874539497782257456792641641061814468535127677251120682277538996823384807936009937886688978158244388207217819810232316778315332594462591571164565738992473936095497539477369295681794486464388103727064801606482714867830249337347423594368392665664710159281255949597732352912375536698480154356850377703384051619839980868404085187347638693001137938446314433971918626672845453957745458922769019138611918756702762693013419988735385081138284758310413415682457329390108576836713910260868780592142965828780345372701620665123275533498637637735674231751832432350167052749164984467907612027986919119503858651944582270040649566926038667098830091855688289)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_96 : DecInterval.TwoPositions.Checked (Nat.Prime 519400751492515564032974176737111996630191839905599755337134073231353127165282232254492433106358269474574826437387523259281462954596829175010705680969806253996590283003118656902349510939561161804149325965817391656031416397383362099509794713865099379133785011287786993363514107431762152991127304463411469225248661472585424462686799000395765585033766363518320745311798721088068229892911240317123894506757833409089306945893773037113633002934657436655456627648545108042746695109464066435961791671711180835448418703289114847460672739859122111118110787803910254224347254508845541291170197110277308333725790260795873051908492036033912923923627739892915423008880976267019441792234086227576054696159402254662312423750022933) := ⟨
  DecInterval.MO239499.ladder_sound p_92.proof _
    [(54062400818083549270996900686527260155429219384455773217125378758685133597200580694048509817267471745698128447843181865667667524535444764667881576667387128803472608003274256428866962007827138474624189628374406376924804497725245151264393258229648334509436886289074349053043983354573430083416295385480946211376002560335841211759954224726881844565345985838329829667978053722491133136033700073749212221116615138703188187029973036182449321422357031260488173079285895817817314776860675910510360342394109872677380991131315733576089340357231021713149743617628756133043907005759023016531266112908005160083672244715240231916865525136853382939643351663382169724697740705688311849337195935982783, 7668284526163733966503428457645259170223340408207513261919937231414609663939157030990477739244307571249396692511544934648368780334571732054021838965397024455115672226742222069566557768605913723380070522272832312637056558509985968312073438895603059734163181504288497158340979813991251106531462522577494992276884419900708425600724061389398016424033240292087764700562862548623304424418111838967590656796813605801089529717480222323794443894060692992387241732177368883529176353341936718639231703212880759101900480956145100749312746215405117690850629173479351171541322922844627246069770712763007908235088965523556648656517810225520951164733295984448079328796759206078837387083184380332335, 47569727632469553848638775592134285418213496944160482636534367631493951343432704385827854818135814098582835293958564321183590592239976075100798175265208753712367185431765940564483531881400468935287317858182357262128790595257648303424987108425721791484965767599500019355295911499134845499233321367788108354251321855914545672826140474996394268266157031862092084379938183561477362611802393196347788673088228218156646798661596261614250148498195010125966483634705211175454633601894467416911255371913678563485411398036618604243717541290320139435403503917709949679541135757903127672474375296462823108335374203013911793644941849219871828752816121850998102455499237635253710773469768903585304),
   (162511576859159149108616683463700944027220233469674054290678888548607511593184945566309820510706020067568574114216604688197008578753546962591652019462165709183238659657842414825174087795528378254720314022893465569035962320162086924700766134238322893535367280184957493253450213963847730830749383928755724311396263696369538682550422399529006824788917219005344741022935375261962599520897134196619984867032791209899576802586160493126464464040332620628726261659277635056713296138398932893294135064976089304196497550430750797699026629458347308987774515164104432913109494385422331115846443807236226289110828988706993988454336684522320777477940321039950111736193335536140733188059708021353299111, 53334844528438228684557185100991751133738508757050635342321875132973937106642173349202323119706445053391618996651357342103451336839786390925427099115046187821016700442227533992696058407962210098606910378723812170563960346036557908040947469561072865654853068942865443205588467774153302048966674773752640164858823415470027645508158355826836526837747513967092688207575403979316302041711411305929007390720010800321513246604631458553014842786307320508157838699903330580797841930647998323968199472112615154589693070409299367547612748628261593754794294704380242656494661849523851347066548614664943096291070746812672843437533956482419637265438888471112520217047073928572069188015365078893180375, 6700610057479158442559008367032013392185019298778320618702881436441437156028630358920664673401244327502017542304381584743817029315851335198998237697115157619780905586452045978675921780758826242779322722146790752638182848026505157698501150029872484377663630798882004981245030886965983719314777928903902117759935099399772715541332111564184846136974105846649729334172567193987601792688814415272983505741178909588870283098103550674330707340279565877465148711656682898498172868694659908499641961667460360095800636274632496125306712310714468902381603066777283611760062784097203611046960816398335409326911418779533759021117531839850967351303205055900968553271922022662278556528944883666852912),
   (2567363545331723077238156368412240664677260230170678295761108370024828985192365303839633595669783694618503509173529221434940921830451582356744908436944506937390774918580580482837389888435814332551440252118380258199246777935649734314883641923320758736061099660854371250727916738413823176384280009606154294792859741645628343092431869073524982007887767541326990405803441247764290002443391058295390044231257661977802187404836797582015950014627669081077554060422441138910683359223478808808211213004866448922296593316323849432688022509504880121701836299577329489125953493683098569553748415622599801005335311739712091885973572028196313780250973108733060505076929773744685216118564266773285898885778940438819774214739, 384698691382710882980293223992834160162423640621414853298343143830973040545725350047473741744238314310814197120461312185037643302562921088666735089872376755329477160998135681259131631746328203243621010393232080182271305998333518654584919416209560075487746062029064676877030742091379490444922358993312797621527554053168341068481061327316900694490597424491174007444916580437295787829201153161527061430304662429437774193287995734507868383380315914633624983990051068759451886514069819318843702676339514406210777206501966509662892399523483130632804714951527043367844113309585281420928185908085269047857730916379867960095689012540490033424725105743004761391930283787150775349743661627564744154028829640983212941933, 8199267234399635777115512998154160830241099508450552833347310072419267204061667693858437161324538275281877678960475264107751416443936447231861359520304397124523633257553526117298115948354293284485018227050265950098367950041602180998238032811250170241748202311475653206053810775992484370592430517497549140308663844578089254460876436757257468694727587214358798584595729062581011972844420311401920515468163798699133731418423641341593595277892162490127336350532962577345734553194278282764132576797476171819888349805092643389292409300617020402288714828300847790887982035457950264770104830395954555914342676469390577820990166232191946323472233268399662952981662070198126441373043827169711240765921497074027742495),
   (519400751492515564032974176737111996630191839905599755337134073231353127165282232254492433106358269474574826437387523259281462954596829175010705680969806253996590283003118656902349510939561161804149325965817391656031416397383362099509794713865099379133785011287786993363514107431762152991127304463411469225248661472585424462686799000395765585033766363518320745311798721088068229892911240317123894506757833409089306945893773037113633002934657436655456627648545108042746695109464066435961791671711180835448418703289114847460672739859122111118110787803910254224347254508845541291170197110277308333725790260795873051908492036033912923923627739892915423008880976267019441792234086227576054696159402254662312423750022933, 261859785998979464238684812327357691251019752868678899354707672427962447646274226291801377963501164130609435359799487505935626046988637644174679367188740628812805280125669985241564515061736823267773227969733001321192418552831786710590245548901400980457280177765675941267625581921319421967710281048731337409682446823958758585985599164761684687381162598321436049261454358930635341764871834973553446402018576181476884329824967428127485347148907479720463441865102845920301460228985722176320071447576227355807983225961504254324934372428890743053617238559296160646398409717914867995680512311988788543729077659737222069934201846033537673500471699152216511107752854198499915671960486908313187245068092584722683911912347419, 511584717309191410871686875867529778125518875251497323160747624210441853632367648327069343355370217279583212917807429921658224947823015828029134883091911628418411799585872391439094397679866658181523015562828315418467868387494217224061605384689960471393471531206153886301268203877520610438453139149314751698033122097011735956421904870313000414519708785778325141394963876290862536024753495291824554042609429833890875047366559227184779959582818810209014060433628701407376314960190747460879374564815912771722433447255214388844885440422318308186007530230896747032559695768043981296024338110676369023274599607495984479070127792103775925151561440527999673095770154996306997568959503334874012032650195161138414436740856392)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_100 : DecInterval.TwoPositions.Checked (Nat.Prime 34112855974789458999041121283622312818910830826309695609487426673260507596975049217857489582191260945813309371505032909300952378616889660525236390242831009903172178688296954211038412718660520323251724598648724216487071307257277909604881081061656164053683897940405923996113065922797723278650360293841022239412236042040426196162880697217049074544076972399192388443592683727368149901502193573824297509726398542536245218883756325428206960379403231871972762683223184731827300456735783807017699853320787356789819870366947377312483550993292087863149145803720496268706400852960262109338341014532601254834178783893841490967133892607454968739534661622036028704645086770176733300606974367849125147061023840282621021375513729984691490758355209008446451165591206587277697563) := ⟨
  DecInterval.MO239499.ladder_sound p_96.proof _
    [(2714260288781834414639602151097891475436869253495825512184974999112391035243681177708339935975158401684403326572172463279871233408727165695052357649669380254506895611510454436185328232187505898487365713038719203217568270476206498564680312816144505041975011441379272252370416698848737792979773144351710453683047850357694498263846065727873085386420565171932940586817646575998032269302397140455813074803719735322767361196515075505767260590809196564242470628846885030032238226669036543539955625196582925542486460397014669013763975816284535886886346078126567635053127916679050547920861823031022170741458744065816262510192265237024265898105255280550626327057322088670828135285586818942521173708900604997684279776851749070718960451, 1962466300925043575313426159250551506899234821273311750181834297312770121829738964790255009590563719437621521953821081919485552222938056057501718760298581691464663098380332376400084356364103787910015459869317493159905569187603675041854406903728247983166647102180725811230998069872846836082501820933187530818309086770679858762160061609795533151421814728601597069954076045838026729913039614008101165785170462903433275982518439364291239720176205646195525683406834892964995032889984900232326800438920993706679734379551495228611126796822101919800716352109333261022523508382677112178432894630221336380599437460658318439677224763882081985781229656953605825501612293627293981330349730492778778314358212746998501881097954471771446693, 2559976627566608590672151112019818401389944015592070390023052327937160876877911466340032570821600685960350876605566160206782164534329204340642231785905899933659526279583893223483495266823928579597945645866719794367120750776248375783448153908077097936741303913175907995521090900632491197586477057999124975174861132329521704525611772113506458045547487176455512214527754962749909649965883320165858977699237151703673613239293167658885635343124877914216609359533905020224377761211885323803572278108570981959183655063020023485206540055708358929810922950289029060358843503308278853437590892089411502619329056693127886626697341108848572421394884206980431635408264878926085731479797479505379882602326100655331480239223275746820817031),
   (79728581143048342995967604701252153116016083663559321053611276097493807160485688924155056119089635395607930497481324477960138311239526571332615957741223309447330840684984308477108244208752826321949306106975475512534055946758258922530908695867756976052195150653050771390816036273821631392160199683713505769503275877385775337274886669610732398075665602159895185650135150436835229790607688013159102428133645844225153390229510388138296891278631687507820989059017757060920793512140029786083517457492424102913295269722113490876453780129187378050056178318114804488795406158029815846399937467874540782689976323357555498243739099944762027465420846374381770667424505015638508169629643590194125190803558669465979502893585633060675476490736897969, 34720740855948020339807131890629227198906140665806276237386976012911352701892752598103680814283750869722918380156597227947832631057833632274018972741619520941342601520861518784782785001911986023109699759045247859640098867596342372696712260533766025876271369958611299225665874442385362675325302225602549187061377758281357174046162238595545920137635231135603867608031605116234248923160689945358310340609939443172027392744986865607773278650040143093521523830636014451663047302525964316439707492385342132588387044735774598666601514562671013795205651128190198015781673160181992210640471164615453390787041547825235945298656321158444937362535114825818275094199443446988584924006544455716559431612545099957079627510821242127791310496612761397, 17415811155687313700443362963633356411898319808269090056452759316038302661111425858332934440522309737023161190063618311281972085496502305437489816704008409389061989996425428000239514208626683174390129437001343274083726138002040943083131135840800315770964104693050109444176582671849086365778482699795311595512927279107882847088873260997978414541777155982605454545060943134737538939646770645059364959120699623659935576017776221353867038540585916365647306919100752885024028916817503658363831349213297373544611920457997424035152271506023355120799347213323859720171127677245259923627441986594616772199545160053337835275433739722435760211141082133448354505393749883746065808321162512367383945058224025099788972661392832124523248635279233800),
   (102519784242698830607909124941232021331851962507266873169888771001857261629112057432957078893943824613139697484688105823113415758843221136766822237676038438033865427570182208061256880420595567326199455723851188085713728671415814898651661098465655539756637386492578203901596529139861305983230946919286281601250927934985408507732765354772569842377466717811969440407742962980783134233435583031397406158743376495360320279794273937588817546569004225806596991363001078759796276602816591924344587360146571660987904952770254906325233968074444173489426015455677425853465855762361347477970155852172590291272715474993221719910157177056536033856510851472324367981750234431273777325289530417009202368929335100754927192728073932052817040156935018614267606116609637, 40265180029512348776699492847068199534364168310102118047905799332202692940770241892926599458385405586741904720988996350092575117639918826782991634098164868251478122737500726206497936661919649298778617201826809427854271509179782525157841858856322220644512558671983214811198042479686627876441884441326111677353175748336092075082345087289034873195618711598276510202529161533642220767594794423068415683447163360412575604115302972615173253642023419831821853500935032470907848330652469466741810925575005886312413310873047528823391918739761382331369571651124420959612505389195963326926685814374221897135707321492134577646092887205230651735964843777893839685249581090927465133264506061907162402255673222700725095455888149433492142388871920036672788423509177, 2360516355127241235161326498022658104807407791689050249854353447528788287407171812199219660892805777608085321911809523996523571618826724304856080848762363592253231554235155211447931242479247347948676315363828238585873505415782419203168184470317706740344558775967215320984879707611262980197299984827947804301946382009592861591832038624149409470132017530415536736246626932974166441375968395453654954588722306098134929682207757965152303046602310679606917731998659000993334721284746391100395756827064439878782455892951356239528939544362792636383217773873282645145060918950046176670013329348435271050638288172223770754452084863860965950237619087241589055437833745722180991321096202156962751286391961834691307754471020063498878797726106958642513424842746),
   (34112855974789458999041121283622312818910830826309695609487426673260507596975049217857489582191260945813309371505032909300952378616889660525236390242831009903172178688296954211038412718660520323251724598648724216487071307257277909604881081061656164053683897940405923996113065922797723278650360293841022239412236042040426196162880697217049074544076972399192388443592683727368149901502193573824297509726398542536245218883756325428206960379403231871972762683223184731827300456735783807017699853320787356789819870366947377312483550993292087863149145803720496268706400852960262109338341014532601254834178783893841490967133892607454968739534661622036028704645086770176733300606974367849125147061023840282621021375513729984691490758355209008446451165591206587277697563, 27889451918036218645184273977676789673832253774035042339385314348647350456930140082119170685075530720832110537322891316913948863455708821123658429893078422762157157302331879279368980237149759142609782806410116186932402160401297228569774274466398369200206972165367220936606910557607517487600599592302749322025054827491185310126369894780346868109800519204514740507362744783265304628392346697394813084396782978290185082763703790971343259593280384674033935122488956113105652070873735966715230534578860502894265244534087328657375829332493346421044044163152255679786892104192753575099900726283493983484814055718657522916804449338921966955411026524947633699794336722150040405957429073613124564572633033868998980289585049163616510460399751272448482627134503220937422650, 4773975818163194134819989169341874985287143998952323939272700425632916919360277575915131931192792502348794394080720970538875717590112124890659140358833105766983759505198947762824138772327028120961360570245599532998977622101600699726438498464736211776091866746818103187212018510948459689771746967380400523607092821238014577052125713631991888252607131079730994307218811947721472493636411223514373272124667743545095099580782957793412348661879731886080309741102502154959260713879225268256212752594347208123814308072037401785434828480293602640737722348809594887690289763792020378452412691195196362796197738120742347639017518855339557530993053366968665665362576980361355926959534598193142512911525582711285571724525897880110307419928511682968900812293525271388860889)]
    (by decide +kernel)⟩

set_option maxRecDepth 42000 in
set_option maxHeartbeats 0 in
def p_102 : DecInterval.TwoPositions.Checked (Nat.Prime 199999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666663) := ⟨
  DecInterval.MO239499.ladder_sound p_100.proof _
    [(616880649728648576756176093719294900796281663107511211986860507944146547382080629932307141439305639903877679539036178736133595561575610981459964868629600395528251769442106490602214201319802767118010319821054571938225149674498359253009697546524404722412730056818881096325886534328494776054832477982321177850944916359903056088540160997261240148695604988228133137037030942408271395579413816404707222592913986417528401358059525625442112372016855312725224002497588677262922030291542114790761761085628724256750251178394457191175782337207683869732380852987080284560122065292219925699323309536028235562312242523556211388150127177387714616567168630509349822094937241192032139370842855802321842522774656770328877709411228027566626523511887353863331242538024485563176813858615149, 560038616752339277773117726906119544084099686040842753280179206760944221182295316279471285574410139203393329954788925060858031820458129030291017984086080126992216619174982788639889909853934255257580682685859742895489409866400058094412475725124904165599501483942714863705609046025900918280088060643652276085820697990982544935011056351840066229532091993222815248437153046873923634460915395622059018910274114331240278552065068542510290397894446048082012935084848036618307429517125253864701025719506644052324653964801057358666491045084477261851572149918278998833945496228978698745098664732761255716221310236666379138701692213732442399136000017435793880890239728073356915788491716120704300824228533172541582763850107187912694845928584749208601507253181409258625130527649416, 570556405329784219332704374715401943840117402363270214076741699044117949454622874881222099459940618653699421583949212617743799435288619413435959421301693934434567413322280007183964725383501290656623803598460656123054729573179304079336263325002427741739458944671151987432668925831504195830462128921181675105329350407548510422287769343912351628107778752669111358723250495940523808624249143132515425774354517601761821556955229682168810014089873226009200037299995881612382150128106466265783603136374574484373315722726356413767081852799803478156140900941733872422050695543423518332415408350291171339505962067152208550234820884858733404962027381585182046824771917050374327582745930522588562793602798506254585406722802734348345664751200396410181182431933146839555609336746321),
   (199999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666663, 42488557384665358636228756021833053992281166066213805088663792899810696406739454044083041044018596261161833256645982491485145606906251298782110534427353603847880316382665151629252334807176105904618585754817136858758926055488614903257854313611389128794089863612669034761916842576004596007011973264252339575489749397158705478861250978549160307060524701216106791234325053396022213993919748060289328571612747448183531837689658347338228814753582765697569019578496302925150860309336803396575507141947754596234719284085856715623882875211014274891675094264252769204664775280915560301572200646617371826485441948613554169180552166278379467434658446389917437880547059749271890737971082869178793915943243925860973794905393961687583336509952268297848568360262573574335959711087579322785832371335213, 75980356884897250541100349755864764912536982989152003844862134599976161706348159501248659422449593820629578003781784821497511182971857105977950783487007422922660549689477786066078524017165043445792314870605603564321110552073452070785428124010633973531104878829244162129318624435347228788507996415271605782377387796813559716166232946001448078983006538017863151807616735690558419332257211953774989776274533956412824111867847289919927472502872170544830499571028701357786210124513537941147766482849803955108517384594373349435569026870783092904495746923423526607737780079608609031911296154894040620923017007432597048707286750486848018553632318121444859267367998779863051894278368672127189977628910895608226688244443060632326543742746416823825124876368593379038581079243354793733834960962037)]
    (by decide +kernel)⟩

end DecInterval.DigitCertificates

open DecInterval.TwoPositions

theorem OMA.solution : OMA.R_oeis_a213653_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k c lo hi _ hc hp
  obtain ⟨rfl, rfl⟩ := classify k c lo hi hc hp
  exact ⟨1, 757, by decide, by decide, by decide, by decide,
    twoFactors Nat.prime_three DecInterval.DigitCertificates.p_102.proof (by decide +kernel)⟩
