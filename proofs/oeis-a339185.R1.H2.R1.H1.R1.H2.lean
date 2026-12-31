import OMAReductions.R_oeis_a339185_R1_H2_R1_H1_R1

-- Step oeis-a339185.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a339185.R1.H2.R1.H1.R1
-- Certified witnesses for n in 33..50 using Pocklington primality certificates
-- and explicit composite divisors (following the verifier design in H1).

open Finset

private def countPrimesFrom (p d : ℕ) : ℕ :=
  Nat.count (fun t => (p + t).Prime) d

private def sumPrimesFrom (p d : ℕ) : ℕ :=
  ∑ t ∈ range d, if (p + t).Prime then p + t else 0

private theorem block_sum (p d : ℕ) :
    (∑ i ∈ range (countPrimesFrom p d), Nat.nth Nat.Prime (Nat.count Nat.Prime p + i)) =
      sumPrimesFrom p d := by
  induction d with
  | zero => simp [countPrimesFrom, sumPrimesFrom]
  | succ d ih =>
    have ex : countPrimesFrom p (d + 1) = countPrimesFrom p d + if (p + d).Prime then 1 else 0 :=
      Nat.count_succ (p := fun t => (p + t).Prime) d
    unfold sumPrimesFrom at ih ⊢
    rw [ex, Finset.sum_range_succ (f := fun t => if (p + t).Prime then p + t else 0)]
    by_cases hp : (p + d).Prime
    · simp only [hp, if_true, sum_range_succ, ih]
      rw [countPrimesFrom, ← Nat.count_add, Nat.nth_count hp]
    · simp [hp, ih]

private theorem countPrimesFrom_add (p d1 d2 : ℕ) :
    countPrimesFrom p (d1 + d2) = countPrimesFrom p d1 + countPrimesFrom (p + d1) d2 := by
  induction d2 with
  | zero => simp [countPrimesFrom]
  | succ d2 ih =>
    rw [← Nat.add_assoc]
    simp only [countPrimesFrom, Nat.count_succ] at ih ⊢
    rw [ih, Nat.add_assoc, Nat.add_assoc]

private theorem sumPrimesFrom_add (p d1 d2 : ℕ) :
    sumPrimesFrom p (d1 + d2) = sumPrimesFrom p d1 + sumPrimesFrom (p + d1) d2 := by
  unfold sumPrimesFrom
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_assoc]

private theorem not_prime_even_succ {x : ℕ} (hx3 : 3 ≤ x) (hxodd : x % 2 = 1) :
    ¬ (x + 1).Prime := by
  intro hp
  have hdvd : 2 ∣ x + 1 := by omega
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega

private theorem count_sum_two_prime {x : ℕ} (hx3 : 3 ≤ x) (hxodd : x % 2 = 1) (hp : x.Prime) :
    countPrimesFrom x 2 = 1 ∧ sumPrimesFrom x 2 = x := by
  have h1 : ¬ (x + 1).Prime := not_prime_even_succ hx3 hxodd
  constructor
  · simp [countPrimesFrom, Nat.count_succ, hp, h1]
  · simp [sumPrimesFrom, Finset.sum_range_succ, hp, h1]

private theorem count_sum_two_comp {x : ℕ} (hx3 : 3 ≤ x) (hxodd : x % 2 = 1) (hnp : ¬ x.Prime) :
    countPrimesFrom x 2 = 0 ∧ sumPrimesFrom x 2 = 0 := by
  have h1 : ¬ (x + 1).Prime := not_prime_even_succ hx3 hxodd
  constructor
  · simp [countPrimesFrom, Nat.count_succ, hnp, h1]
  · simp [sumPrimesFrom, Finset.sum_range_succ, hnp, h1]

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, a, e, m, acc =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * a) % m else acc
      powModAux fuel ((a * a) % m) (e / 2) m acc'

private theorem powModAux_eq :
    ∀ fuel a e m acc, e < 2 ^ fuel → powModAux fuel a e m acc = (acc * a ^ e) % m
  | 0, a, e, m, acc, he => by
    have : e = 0 := by omega
    subst this
    simp [powModAux]
  | fuel + 1, a, e, m, acc, he => by
    unfold powModAux
    split_ifs with h0 hodd
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he; omega
      rw [powModAux_eq fuel ((a * a) % m) (e / 2) m ((acc * a) % m) hlt]
      have hsq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod, Nat.mul_assoc, ← pow_succ']
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he; omega
      rw [powModAux_eq fuel ((a * a) % m) (e / 2) m acc hlt]
      have hsq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

private def powMod (a e m : ℕ) : ℕ :=
  powModAux 85 (a % m) e m 1

private theorem powMod_eq {a e m : ℕ} (he : e < 2 ^ 85) :
    powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModAux_eq 85 (a % m) e m 1 he, one_mul, ← Nat.pow_mod]

private def trialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem mem_trialPrimes_of_lt {q : ℕ} (hq : q < 71) (hp : q.Prime) : q ∈ trialPrimes := by
  have h : ∀ n < 71, n.Prime → n ∈ trialPrimes := by decide
  exact h q hq hp

private def checkSmallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 5041) &&
    trialPrimes.all (fun q => decide (p = q) || decide (p % q ≠ 0))

private theorem checkSmallPrime_spec {p : ℕ} (h : checkSmallPrime p = true) : p.Prime := by
  simp only [checkSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  rcases h with ⟨⟨hp2, hplt⟩, hall⟩
  by_contra hnp
  let q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_sq : q * q ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hq_lt : q < 71 := by nlinarith
  have hq_mem : q ∈ trialPrimes := mem_trialPrimes_of_lt hq_lt hq_prime
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_ne : p ≠ q := fun heq => hnp (heq ▸ hq_prime)
  rcases hall q hq_mem with heq | hmod
  · exact hq_ne heq
  · exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)

private inductive PCert where
  | small : PCert
  | pock (a : ℕ) (fs : List (ℕ × ℕ × ℕ × PCert)) : PCert

private def checkFactors (check : ℕ → PCert → Bool) (p a prev acc : ℕ) :
    List (ℕ × ℕ × ℕ × PCert) → Option ℕ
  | [] => some acc
  | (q, e, inv, cq) :: rest =>
    if prev < q && 1 ≤ e && check q cq then
      let x := powMod a ((p - 1) / q) p
      if 1 ≤ x && ((x - 1) * inv) % p = 1 then
        checkFactors check p a q (acc * q ^ e) rest
      else none
    else none

private def checkPCert : ℕ → ℕ → PCert → Bool
  | 0, _, _ => false
  | _ + 1, p, .small => checkSmallPrime p
  | fuel + 1, p, .pock a fs =>
    decide (2 ≤ p) && decide (p - 1 < 2 ^ 85) &&
    decide (powMod a (p - 1) p = 1) &&
    match checkFactors (checkPCert fuel) p a 0 1 fs with
    | some F => decide ((p - 1) % F = 0) && decide (p < (F + 1) * (F + 1))
    | none => false

private theorem cast_mod_zmod {r p n : ℕ} (hrp : r ∣ p) :
    ((n % p : ℕ) : ZMod r) = (n : ZMod r) := by
  have hdiv := Nat.div_add_mod n p
  have hp0 : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).2 hrp
  have h1 : ((p * (n / p) + n % p : ℕ) : ZMod r) = (n : ZMod r) := by rw [hdiv]
  push_cast at h1
  rw [hp0, zero_mul, zero_add] at h1
  exact h1

private theorem pow_div_ne_one_of_inv {r p a q inv : ℕ}
    (hr : r.Prime) (hrp : r ∣ p) (hlt : (p - 1) / q < 2 ^ 85)
    (hx1 : 1 ≤ powMod a ((p - 1) / q) p)
    (hinv : ((powMod a ((p - 1) / q) p - 1) * inv) % p = 1) :
    (a : ZMod r) ^ ((p - 1) / q) ≠ 1 := by
  have : Fact r.Prime := ⟨hr⟩
  intro hpow
  set x := powMod a ((p - 1) / q) p
  have hx_eq : x = a ^ ((p - 1) / q) % p := powMod_eq hlt
  have hx_cast : (x : ZMod r) = 1 := by
    rw [hx_eq, cast_mod_zmod hrp]
    simpa using hpow
  have hx1_cast : ((x - 1 : ℕ) : ZMod r) = 0 := by
    rw [Nat.cast_sub hx1, hx_cast, Nat.cast_one, sub_self]
  have h1 : (1 : ZMod r) = 0 := by
    have hmod := cast_mod_zmod (n := (x - 1) * inv) hrp
    rw [hinv] at hmod
    push_cast at hmod
    rw [hx1_cast, zero_mul] at hmod
    exact hmod
  exact one_ne_zero h1

private theorem prime_pow_dvd_order {r p a q e : ℕ}
    (hq : q.Prime)
    (hdvd : orderOf (a : ZMod r) ∣ p - 1)
    (hqe : q ^ e ∣ p - 1)
    (hne : (a : ZMod r) ^ ((p - 1) / q) ≠ 1) :
    q ^ e ∣ orderOf (a : ZMod r) := by
  rcases hdvd with ⟨k, hk⟩
  by_contra hnd
  have hqk : q ∣ k := by
    by_contra hnqk
    have hcop : Nat.Coprime (q ^ e) k := (hq.coprime_iff_not_dvd.2 hnqk).pow_left e
    rw [hk] at hqe
    exact hnd (hcop.dvd_of_dvd_mul_right hqe)
  rcases hqk with ⟨m, rfl⟩
  have hdiv : (p - 1) / q = orderOf (a : ZMod r) * m := by
    have hqpos : 0 < q := hq.pos
    have hmul : p - 1 = q * (orderOf (a : ZMod r) * m) := by linarith
    rw [hmul, Nat.mul_div_cancel_left _ hqpos]
  rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow] at hne
  exact hne rfl

private theorem checkFactors_acc_dvd
    {check : ℕ → PCert → Bool} {p a : ℕ} :
    ∀ (fs : List (ℕ × ℕ × ℕ × PCert)) (prev acc F : ℕ),
      checkFactors check p a prev acc fs = some F → acc ∣ F
  | [], _, acc, F, hcf => by
    simp only [checkFactors, Option.some.injEq] at hcf
    exact hcf ▸ dvd_rfl
  | (q, e, inv, cq) :: rest, prev, acc, F, hcf => by
    simp only [checkFactors] at hcf
    split_ifs at hcf
    exact dvd_trans (dvd_mul_right _ _) (checkFactors_acc_dvd rest q (acc * q ^ e) F hcf)

private theorem checkFactors_spec
    {check : ℕ → PCert → Bool}
    (hcheck : ∀ q c, check q c = true → q.Prime)
    {p a r : ℕ} (hr : r.Prime) (hrp : r ∣ p) (hp85 : p - 1 < 2 ^ 85)
    (hdvd_ord : orderOf (a : ZMod r) ∣ p - 1)
    : ∀ (fs : List (ℕ × ℕ × ℕ × PCert)) (prev acc F : ℕ),
      checkFactors check p a prev acc fs = some F →
      F ∣ p - 1 →
      acc ∣ orderOf (a : ZMod r) →
      (∀ t, t.Prime → t ∣ acc → t ≤ prev) →
      F ∣ orderOf (a : ZMod r)
  | [], prev, acc, F, hcf, _, hacc, _ => by
    simp only [checkFactors, Option.some.injEq] at hcf
    exact hcf ▸ hacc
  | (q, e, inv, cq) :: rest, prev, acc, F, hcf, hFdvd, hacc, hbound => by
    simp only [checkFactors] at hcf
    split_ifs at hcf with h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨⟨hlt_q, _⟩, hcq⟩
    rcases h2 with ⟨hx1, hinv⟩
    have hq : q.Prime := hcheck q cq hcq
    have hacc_dvd_F : acc * q ^ e ∣ F := checkFactors_acc_dvd rest q (acc * q ^ e) F hcf
    have hqe_dvd : q ^ e ∣ p - 1 := dvd_trans (dvd_mul_left _ _) (dvd_trans hacc_dvd_F hFdvd)
    have hdiv_lt : (p - 1) / q < 2 ^ 85 := lt_of_le_of_lt (Nat.div_le_self _ _) hp85
    have hne : (a : ZMod r) ^ ((p - 1) / q) ≠ 1 :=
      pow_div_ne_one_of_inv hr hrp hdiv_lt hx1 hinv
    have hqe_ord : q ^ e ∣ orderOf (a : ZMod r) :=
      prime_pow_dvd_order hq hdvd_ord hqe_dvd hne
    have hcop : Nat.Coprime acc (q ^ e) := by
      have hnq : ¬ q ∣ acc := fun hqa => by
        have := hbound q hq hqa
        omega
      exact (hq.coprime_iff_not_dvd.2 hnq).symm.pow_right e
    have hacc' : acc * q ^ e ∣ orderOf (a : ZMod r) :=
      hcop.mul_dvd_of_dvd_of_dvd hacc hqe_ord
    have hbound' : ∀ t, t.Prime → t ∣ acc * q ^ e → t ≤ q := by
      intro t ht htdvd
      rcases ht.dvd_mul.1 htdvd with hta | htqe
      · exact le_of_lt (lt_of_le_of_lt (hbound t ht hta) hlt_q)
      · have htq : t ∣ q := ht.dvd_of_dvd_pow htqe
        have := (hq.eq_one_or_self_of_dvd t htq).resolve_left ht.ne_one
        exact le_of_eq this
    exact checkFactors_spec hcheck hr hrp hp85 hdvd_ord rest q (acc * q ^ e) F hcf hFdvd hacc' hbound'

private theorem checkPCert_spec : ∀ fuel p c, checkPCert fuel p c = true → p.Prime
  | 0, _, _, h => by simp [checkPCert] at h
  | fuel + 1, p, .small, h => checkSmallPrime_spec h
  | fuel + 1, p, .pock a fs, h => by
    simp only [checkPCert, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hp2, hp85⟩, hpow⟩, hmatch⟩
    cases hcf : checkFactors (checkPCert fuel) p a 0 1 fs with
    | none => rw [hcf] at hmatch; simp at hmatch
    | some F =>
      rw [hcf] at hmatch
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      rcases hmatch with ⟨hFmod, hFlt⟩
      have hFdvd : F ∣ p - 1 := Nat.dvd_of_mod_eq_zero hFmod
      by_contra hnp
      let r := p.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrp : r ∣ p := Nat.minFac_dvd p
      have : Fact r.Prime := ⟨hr⟩
      have ha_pow : (a : ZMod r) ^ (p - 1) = 1 := by
        have hm := powMod_eq hp85 (a := a) (m := p)
        rw [hpow] at hm
        have hc := cast_mod_zmod (n := a ^ (p - 1)) hrp
        rw [← hm] at hc
        simpa using hc.symm
      have ha_ne0 : (a : ZMod r) ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at ha_pow
        exact zero_ne_one ha_pow
      have hdvd_ord : orderOf (a : ZMod r) ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_pow
      have hord_dvd_r : orderOf (a : ZMod r) ∣ r - 1 :=
        orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
      have hF_dvd_ord : F ∣ orderOf (a : ZMod r) :=
        checkFactors_spec (checkPCert_spec fuel) hr hrp hp85 hdvd_ord fs 0 1 F hcf hFdvd
          (one_dvd _) (fun t ht ht1 => (ht.ne_one (Nat.eq_one_of_dvd_one ht1)).elim)
      have hF_dvd_r : F ∣ r - 1 := dvd_trans hF_dvd_ord hord_dvd_r
      have hF_le : F ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hF_dvd_r
      have hr_sq : r * r ≤ p := by
        have := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using this
      have : F + 1 ≤ r := by have := hr.two_le; omega
      nlinarith

private def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199]

private def isSmallComp (x : ℕ) : Bool :=
  smallOddPrimes.any (fun q => decide (1 < q) && decide (q < x) && decide (x % q = 0))

private theorem not_prime_of_divisor {x d : ℕ} (hd1 : 1 < d) (hdx : d < x) (hmod : x % d = 0) :
    ¬ x.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private theorem isSmallComp_spec {x : ℕ} (h : isSmallComp x = true) : ¬ x.Prime := by
  simp only [isSmallComp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨q, _, ⟨hq1, hqx⟩, hmod⟩
  exact not_prime_of_divisor hq1 hqx hmod

private def checkSkip (x : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => isSmallComp x && checkSkip (x + 2) k

private theorem checkSkip_spec :
    ∀ k x, 3 ≤ x → x % 2 = 1 → checkSkip x k = true →
      countPrimesFrom x (2 * k) = 0 ∧ sumPrimesFrom x (2 * k) = 0
  | 0, x, _, _, _ => by simp [countPrimesFrom, sumPrimesFrom]
  | k + 1, x, hx3, hxodd, h => by
    simp only [checkSkip, Bool.and_eq_true] at h
    have hnp : ¬ x.Prime := isSmallComp_spec h.1
    have h2 := count_sum_two_comp hx3 hxodd hnp
    have ih := checkSkip_spec k (x + 2) (by omega) (by omega) h.2
    have heq : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [heq, countPrimesFrom_add, sumPrimesFrom_add, h2.1, h2.2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private inductive Entry where
  | skip (k : ℕ) : Entry
  | comp (d : ℕ) : Entry
  | pr (c : PCert) : Entry

private def checkEntries (x : ℕ) : List Entry → Option (ℕ × ℕ × ℕ)
  | [] => some (0, 0, 0)
  | .skip k :: rest =>
    if checkSkip x k then
      match checkEntries (x + 2 * k) rest with
      | some (d, cnt, tot) => some (2 * k + d, cnt, tot)
      | none => none
    else none
  | .comp a :: rest =>
    if 1 < a && a < x && x % a = 0 then
      match checkEntries (x + 2) rest with
      | some (d, cnt, tot) => some (2 + d, cnt, tot)
      | none => none
    else none
  | .pr c :: rest =>
    if checkPCert 15 x c then
      match checkEntries (x + 2) rest with
      | some (d, cnt, tot) => some (2 + d, 1 + cnt, x + tot)
      | none => none
    else none

private theorem checkEntries_spec :
    ∀ es x d cnt tot, 3 ≤ x → x % 2 = 1 →
      checkEntries x es = some (d, cnt, tot) →
      countPrimesFrom x d = cnt ∧ sumPrimesFrom x d = tot
  | [], x, d, cnt, tot, _, _, h => by
    simp only [checkEntries, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [countPrimesFrom, sumPrimesFrom]
  | .skip k :: rest, x, d, cnt, tot, hx3, hxodd, h => by
    simp only [checkEntries] at h
    split_ifs at h with hsk
    cases hrec : checkEntries (x + 2 * k) rest with
    | none => rw [hrec] at h; simp at h
    | some val =>
      rcases val with ⟨d', cnt', tot'⟩
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have h1 := checkSkip_spec k x hx3 hxodd hsk
      have h2 := checkEntries_spec rest (x + 2 * k) d' cnt' tot' (by omega) (by omega) hrec
      rw [countPrimesFrom_add, sumPrimesFrom_add, h1.1, h1.2, h2.1, h2.2]
      exact ⟨Nat.zero_add _, Nat.zero_add _⟩
  | .comp a :: rest, x, d, cnt, tot, hx3, hxodd, h => by
    simp only [checkEntries] at h
    split_ifs at h with hcomp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomp
    rcases hcomp with ⟨⟨ha1, hax⟩, hmod⟩
    cases hrec : checkEntries (x + 2) rest with
    | none => rw [hrec] at h; simp at h
    | some val =>
      rcases val with ⟨d', cnt', tot'⟩
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have h1 := count_sum_two_comp hx3 hxodd (not_prime_of_divisor ha1 hax hmod)
      have h2 := checkEntries_spec rest (x + 2) d' cnt' tot' (by omega) (by omega) hrec
      rw [countPrimesFrom_add, sumPrimesFrom_add, h1.1, h1.2, h2.1, h2.2]
      exact ⟨Nat.zero_add _, Nat.zero_add _⟩
  | .pr c :: rest, x, d, cnt, tot, hx3, hxodd, h => by
    simp only [checkEntries] at h
    split_ifs at h with hpr
    cases hrec : checkEntries (x + 2) rest with
    | none => rw [hrec] at h; simp at h
    | some val =>
      rcases val with ⟨d', cnt', tot'⟩
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have h1 := count_sum_two_prime hx3 hxodd (checkPCert_spec 15 x c hpr)
      have h2 := checkEntries_spec rest (x + 2) d' cnt' tot' (by omega) (by omega) hrec
      rw [countPrimesFrom_add, sumPrimesFrom_add, h1.1, h1.2, h2.1, h2.2]
      exact ⟨rfl, rfl⟩

private def checkBlock (p n : ℕ) (es : List Entry) (factors : List ℕ) : Bool :=
  decide (3 ≤ p) && decide (p % 2 = 1) &&
  decide (factors.length = n) &&
  factors.all checkSmallPrime &&
  match checkEntries p es with
  | some (_, cnt, tot) => decide (cnt = n) && decide (factors.prod = tot)
  | none => false

private theorem checkBlock_spec {p n : ℕ} {es : List Entry} {factors : List ℕ}
    (h : checkBlock p n es factors = true) :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i n).primeFactorsList.length = n := by
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hp3, hpodd⟩, hlen⟩, hfac⟩, hmatch⟩
  cases hent : checkEntries p es with
  | none => rw [hent] at hmatch; simp at hmatch
  | some val =>
    rcases val with ⟨d, cnt, tot⟩
    rw [hent] at hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨rfl, hprod⟩
    have hspec := checkEntries_spec es p d cnt tot hp3 hpodd hent
    refine ⟨Nat.count Nat.Prime p, ?_⟩
    have hs := block_sum p d
    rw [hspec.1, hspec.2] at hs
    have hconsec : OMA.S_oeis_a339185.consecSum (Nat.count Nat.Prime p) cnt = tot := hs
    rw [hconsec]
    have hprime_list : ∀ q ∈ factors, q.Prime := fun q hq => checkSmallPrime_spec (hfac q hq)
    exact (Nat.primeFactorsList_unique hprod hprime_list).length_eq.symm.trans hlen

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_33 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 33).primeFactorsList.length = 33 :=
  checkBlock_spec (p := 24575914221842531) (n := 33) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 101])
    (es := [
    .pr (.pock 2 [(84744531799457, 1, 18864665683238646, (.pock 3 [(2, 5, 42372265899728, .small), (29, 1, 70386798242230, .small), (31, 1, 72433083672947, .small), (449, 1, 6375651598500, .small)]))]),
    .skip 3, .comp 337, .skip 10,
    .pr (.pock 2 [(13191297139, 1, 11978685008671368, (.pock 2 [(2, 1, 6595648569, .small), (3, 2, 7272689351, .small), (97, 1, 2998490032, .small), (103, 1, 11094051752, .small)]))]),
    .comp 1187, .skip 4,
    .pr (.pock 2 [(66923, 1, 1569390015269683, (.pock 2 [(33461, 1, 22308, (.pock 2 [(239, 1, 5608, .small)]))])), (132529, 1, 19231951567223766, (.pock 13 [(2, 4, 66264, .small), (3, 1, 24974, .small), (11, 1, 62356, .small)]))]),
    .skip 6, .comp 521567, .skip 2,
    .pr (.pock 2 [(4672454443, 1, 2710871757707741, (.pock 2 [(67, 1, 21780369, .small), (3217, 1, 1533515230, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(24241239667, 1, 23705778686290725, (.pock 2 [(3, 2, 23520850912, .small), (7, 1, 10792654854, .small), (23, 1, 18626904672, .small), (197, 1, 21462756259, .small)]))]),
    .skip 2, .comp 4607297, .comp 499, .skip 8, .comp 2504587, .skip 8, .comp 19333, .skip 1,
    .pr (.pock 2 [(5, 2, 23678596420871404, .small), (151, 1, 22813762632514379, .small), (46861, 1, 1459533759566792, (.pock 6 [(2, 2, 23430, .small), (5, 1, 20177, .small), (11, 1, 28595, .small)]))]),
    .skip 5, .comp 2039, .skip 3, .comp 459427, .skip 2, .comp 383, .skip 5, .comp 449, .skip 1,
    .pr (.pock 2 [(323367292392667, 1, 16243699043723142, (.pock 2 [(804396249733, 1, 131159334604676, (.pock 2 [(67033020811, 1, 785342174953, (.pock 7 [(3, 1, 55175394658, .small), (5, 1, 58810862762, .small), (7, 1, 40902451412, .small), (31, 1, 33474978256, .small), (107, 1, 8154677340, .small)]))]))]))]),
    .skip 2, .comp 2459, .comp 1667, .skip 5, .comp 251, .skip 2, .comp 463, .skip 1, .comp 28571,
    .skip 2, .comp 1419511, .skip 6, .comp 3079, .skip 7, .comp 1451, .comp 373, .skip 7,
    .pr (.pock 2 [(883221769, 1, 22009042122667577, (.pock 2 [(3, 2, 541041410, .small), (11, 1, 76639019, .small), (13, 1, 184193092, .small), (109, 1, 805275783, .small)]))]),
    .comp 620821, .skip 1, .comp 5879, .skip 11, .comp 1931, .skip 2, .comp 38269967, .skip 6,
    .pr (.pock 2 [(3, 3, 12174923099927870, .small), (17, 1, 1860543797016227, .small), (673, 1, 21956794551408844, .small), (4003, 1, 229018524152128, .small)]),
    .skip 1, .comp 434459, .comp 643, .skip 2, .comp 541, .skip 8,
    .pr (.pock 2 [(19320687281323, 1, 24196713737535035, (.pock 2 [(153338787947, 1, 11709097530223, (.pock 2 [(157, 1, 31566562443, .small), (10859, 1, 41770745318, (.pock 2 [(2, 1, 5429, .small), (61, 1, 1495, .small)]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(2, 2, 12287957110921430, .small), (17, 1, 3447602755081187, .small), (31, 1, 23990874233521929, .small), (118861, 1, 10251246760741385, (.pock 11 [(2, 2, 59430, .small), (3, 1, 20280, .small), (5, 1, 3619, .small), (7, 1, 88107, .small)]))]),
    .skip 3, .comp 15101, .skip 1, .comp 4211, .skip 6, .comp 43933, .skip 4,
    .pr (.pock 2 [(139635876260471, 1, 11064561104915634, (.pock 2 [(19046459, 1, 21052062135017, (.pock 2 [(9523229, 1, 6348820, (.pock 2 [(16649, 1, 704364, (.pock 2 [(2081, 1, 2024, .small)]))]))]))]))]),
    .pr (.pock 3 [(3, 2, 11686385703883395, .small), (683, 1, 2013049951279869, .small), (30871, 1, 9161660109963228, (.pock 2 [(7, 3, 27593, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(189549781, 1, 9092136950496683, (.pock 2 [(451309, 1, 24633777, (.pock 6 [(2, 2, 225654, .small), (3, 1, 366289, .small), (11, 1, 266305, .small), (13, 1, 339601, .small)]))]))]),
    .skip 6,
    .pr (.pock 2 [(682664283940081, 1, 20335796194167194, (.pock 19 [(2, 4, 341332141970040, .small), (3, 1, 279500658131192, .small), (13, 1, 342971481571482, .small), (61469, 1, 380347348787336, (.pock 2 [(2, 2, 30734, .small), (11, 2, 18370, .small)]))]))]),
    .skip 4, .comp 16649, .skip 9,
    .pr (.pock 2 [(1033895197, 1, 672539740431343, (.pock 2 [(700471, 1, 117954626, (.pock 3 [(3, 2, 396256, .small), (5, 1, 289518, .small), (43, 1, 38160, .small)]))]))]),
    .skip 4, .comp 241,
    .pr (.pock 6 [(2, 1, 12287957110921479, .small), (13, 1, 5287277715040382, .small), (19, 1, 17198804763135805, .small), (23, 1, 22151821536060475, .small), (23549, 1, 20911433900199913, (.pock 2 [(29, 2, 19301, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(750089129, 1, 5293423789275424, (.pock 2 [(93761141, 1, 2941526, (.pock 2 [(2, 2, 46880570, .small), (5, 1, 62229154, .small), (11, 1, 33844970, .small), (67, 1, 92701682, .small)]))]))]),
    .skip 6, .comp 141073, .skip 2,
    .pr (.pock 2 [(2, 2, 12287957110921494, .small), (3, 3, 18893686677329102, .small), (4028363, 1, 3685134546818526, (.pock 2 [(154937, 1, 2597729, (.pock 3 [(2, 3, 77468, .small), (107, 1, 68628, .small)]))]))]),
    .skip 1, .comp 1327, .skip 6, .comp 317, .skip 11, .comp 281, .skip 2, .comp 233, .skip 1,
    .comp 10529, .comp 7681, .skip 7, .comp 7127, .skip 3, .comp 86137, .skip 1, .comp 461, .skip 12,
    .comp 239, .skip 4, .comp 3847, .comp 26055529, .skip 1, .comp 4013, .skip 11, .comp 18726893,
    .skip 2, .comp 1697, .skip 23, .comp 3049, .skip 5, .comp 1117, .skip 2,
    .pr (.pock 2 [(438855611104343, 1, 8869658150768146, (.pock 2 [(22993561, 1, 405627251345707, (.pock 11 [(2, 3, 11496780, .small), (3, 2, 20542580, .small), (5, 1, 1805397, .small), (23, 1, 4308593, .small)]))]))]),
    .skip 5, .comp 154369, .comp 6581, .skip 4, .comp 675163, .skip 2,
    .pr (.pock 2 [(36275161733, 1, 11978251459579847, (.pock 2 [(10809047, 1, 5512797753, (.pock 2 [(4787, 1, 6835262, .small)]))]))]),
    .skip 3, .comp 2003, .skip 2, .comp 331, .skip 7, .comp 307, .skip 3, .comp 269, .skip 7,
    .pr (.pock 2 [(8297, 1, 15563233612528680, (.pock 3 [(2, 3, 4148, .small), (17, 1, 87, .small)])), (63587, 1, 792138533404072, (.pock 2 [(31793, 1, 21196, (.pock 2 [(1987, 1, 261, .small)]))]))]),
    .skip 3, .comp 121469, .skip 2,
    .pr (.pock 2 [(1433581879, 1, 23049100763504928, (.pock 2 [(238930313, 1, 864700181, (.pock 2 [(807197, 1, 119619286, (.pock 2 [(13, 1, 176244, .small), (19, 2, 531195, .small)]))]))]))]),
    .skip 4, .comp 229, .skip 2, .comp 2591, .skip 3,
    .pr (.pock 2 [(54975984211, 1, 21967139557908800, (.pock 2 [(3, 2, 18260273805, .small), (7, 1, 16032097517, .small), (4549, 1, 21543062102, .small)]))]),
    .skip 2, .comp 1433, .skip 2, .comp 5851, .skip 7, .comp 9413, .skip 3, .comp 7829923, .skip 5,
    .comp 401, .skip 4, .comp 379, .skip 5, .comp 2053,
    .pr (.pock 3 [(2, 1, 12287957110921701, .small), (3, 2, 15697418193637705, .small), (11, 1, 23295168678331155, .small), (955153, 1, 22376708483974116, (.pock 5 [(2, 4, 477576, .small), (3, 4, 551369, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(93801199320013, 1, 5084845373156548, (.pock 2 [(7816766610001, 1, 17362957041409, (.pock 2 [(6059509, 1, 6828609423961, (.pock 2 [(7, 1, 3791220, .small), (13, 1, 3794022, .small), (31, 1, 4542942, .small)]))]))]))]),
    .comp 1069, .skip 4, .comp 14869, .skip 5, .comp 787, .skip 2, .comp 1039, .skip 2, .comp 383,
    .skip 3, .comp 349, .skip 4, .comp 960977, .comp 491, .skip 2, .comp 809, .skip 25, .comp 6373,
    .skip 2, .comp 14790553, .comp 190787, .skip 5, .comp 4516571, .skip 5,
    .pr (.pock 2 [(3240495018703, 1, 13929979668389898, (.pock 2 [(83000231, 1, 367215103395, (.pock 2 [(76147, 1, 27497513, (.pock 2 [(7, 3, 62485, .small)]))]))]))]),
    .skip 2, .comp 431, .skip 5,
    .pr (.pock 3 [(3, 1, 12489983748925137, .small), (5, 1, 16521621055508469, .small), (853, 1, 604171703963834, .small), (12527, 1, 11429399231461891, (.pock 2 [(6263, 1, 4176, (.pock 2 [(101, 1, 6071, .small)]))]))]),
    .skip 2, .comp 293, .skip 1, .comp 683, .comp 419, .skip 7, .comp 1619, .skip 6, .comp 1226918587,
    .skip 1, .comp 72383, .comp 24571, .skip 4, .comp 1879363, .skip 3, .comp 1173173, .skip 7,
    .comp 751, .skip 14, .comp 73605769, .skip 2,
    .pr (.pock 3 [(2, 3, 12287957110921844, .small), (11, 1, 961719605383661, .small), (67, 1, 5728143804696828, .small), (149, 1, 3633437479191585, .small), (191, 1, 22143861097331968, .small)]),
    .skip 5, .comp 87797, .comp 773, .skip 2, .comp 13913, .skip 1, .comp 977, .skip 8, .comp 586471,
    .skip 3, .comp 4814867, .skip 14, .comp 11177, .skip 1, .comp 211, .skip 2,
    .pr (.pock 2 [(722821006524817, 1, 5531589652899750, (.pock 2 [(185910752707, 1, 679471810203010, (.pock 2 [(3, 1, 101160048693, .small), (7, 2, 3421693175, .small), (37, 1, 50460621363, .small), (97, 1, 61914296116, .small)]))]))]),
    .skip 5, .comp 1459, .comp 13711, .skip 1, .comp 271, .skip 6, .comp 1291, .skip 5,
    .pr (.pock 2 [(466419841, 1, 9574235018777379, (.pock 2 [(242927, 1, 345656657, (.pock 2 [(5281, 1, 191558, (.pock 7 [(2, 5, 2640, .small), (3, 1, 1292, .small)]))]))]))]),
    .skip 4, .comp 911, .skip 2,
    .pr (.pock 2 [(405315734107, 1, 7114905550906362, (.pock 2 [(23, 2, 119813217998, .small), (1879, 1, 296296373079, .small)]))]),
    .comp 2203, .skip 2, .comp 93361409, .skip 10, .comp 547, .comp 313, .skip 19, .comp 176809,
    .skip 18, .comp 2557, .skip 1, .comp 359, .skip 3,
    .pr (.pock 13 [(2, 3, 12287957110921980, .small), (3, 3, 14641151612626125, .small), (5, 1, 15269086754828014, .small), (435151, 1, 19141300896800419, (.pock 2 [(967, 1, 17840, .small)]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_34 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 34).primeFactorsList.length = 34 :=
  checkBlock_spec (p := 1894838177) (n := 34) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5])
    (es := [
    .pr (.pock 3 [(2, 5, 947419088, .small), (7, 1, 1035979477, .small), (11, 1, 170041908, .small), (107, 1, 559435301, .small)]),
    .skip 11, .comp 1777, .skip 8,
    .pr (.pock 2 [(176461, 1, 610990514, (.pock 2 [(2, 2, 88230, .small), (3, 1, 149294, .small), (5, 1, 147793, .small), (17, 1, 51645, .small)]))]),
    .skip 3, .comp 1097, .skip 4,
    .pr (.pock 2 [(211, 1, 905762648, .small), (1303, 1, 546191255, .small)]), .skip 2, .comp 12577,
    .skip 2, .comp 233, .skip 5,
    .pr (.pock 3 [(2, 2, 947419130, .small), (5, 1, 1433003712, .small), (7, 1, 464656220, .small), (727, 1, 320563295, .small)]),
    .comp 347, .skip 2, .comp 3167, .skip 8, .comp 229, .skip 2, .comp 38839, .skip 2,
    .pr (.pock 2 [(2, 1, 947419149, .small), (3, 1, 1354760432, .small), (53, 1, 542436113, .small), (151, 1, 667443428, .small)]),
    .skip 5,
    .pr (.pock 2 [(48623, 1, 1673167124, (.pock 5 [(2, 1, 24311, .small), (7, 1, 43806, .small), (23, 1, 33038, .small)]))]),
    .skip 2,
    .pr (.pock 6 [(2, 2, 947419158, .small), (3, 1, 1720293065, .small), (7, 1, 1108729737, .small), (1459, 1, 614173318, .small)]),
    .skip 1, .comp 1193, .skip 5,
    .pr (.pock 2 [(93637, 1, 377407757, (.pock 5 [(2, 2, 46818, .small), (3, 4, 29149, .small)]))]),
    .skip 6,
    .pr (.pock 2 [(615607, 1, 1636663101, (.pock 2 [(37, 1, 469739, .small), (47, 1, 17373, .small)]))]),
    .skip 4, .comp 281, .comp 223, .skip 10, .comp 7069,
    .pr (.pock 2 [(105268799, 1, 977434551, (.pock 11 [(2, 1, 52634399, .small), (61, 1, 48534609, .small), (149, 1, 88254854, .small)]))]),
    .skip 8,
    .pr (.pock 23 [(2, 7, 947419200, .small), (3, 3, 1046610636, .small), (5, 2, 516610928, .small)]),
    .skip 8,
    .pr (.pock 2 [(9569891, 1, 1434190611, (.pock 2 [(5, 1, 7760392, .small), (11, 3, 5111955, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(49864169, 1, 737284509, (.pock 2 [(79, 1, 9334645, .small), (257, 1, 38292215, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(5, 1, 899206887, .small), (43, 1, 810443085, .small), (563, 1, 400413260, .small)]),
    .skip 2, .comp 1321, .skip 4, .comp 211, .skip 5,
    .pr (.pock 2 [(2, 1, 947419229, .small), (27917, 1, 1655620992, (.pock 2 [(997, 1, 22224, .small)]))]),
    .comp 313, .skip 2, .comp 263, .skip 1,
    .pr (.pock 2 [(262807, 1, 1294769227, (.pock 2 [(43801, 1, 208577, (.pock 31 [(2, 3, 21900, .small), (3, 1, 8481, .small), (5, 2, 24856, .small)]))]))]),
    .skip 5, .comp 401, .skip 2,
    .pr (.pock 3 [(2, 3, 947419244, .small), (163, 1, 1742497001, .small), (193, 1, 1269509673, .small)]),
    .skip 6, .comp 19927, .skip 1, .comp 4993, .skip 6, .comp 397, .skip 2,
    .pr (.pock 2 [(2148343, 1, 369709084, (.pock 2 [(51151, 1, 531724, (.pock 3 [(5, 2, 22610, .small), (11, 1, 7863, .small)]))]))]),
    .skip 1,
    .pr (.pock 2 [(13, 1, 40538989, .small), (17, 1, 302209844, .small), (883, 1, 1335715827, .small)]),
    .skip 2, .comp 28793, .skip 5,
    .pr (.pock 2 [(3407983, 1, 782952281, (.pock 2 [(567997, 1, 1731039, (.pock 2 [(2, 2, 283998, .small), (3, 1, 80165, .small), (11, 1, 558286, .small), (13, 1, 54166, .small)]))]))]),
    .comp 3229, .skip 7, .pr (.pock 2 [(1019827, 1, 802079838, (.pock 2 [(1069, 1, 807179, .small)]))]),
    .skip 9, .comp 5261, .skip 4,
    .pr (.pock 2 [(67672807, 1, 463617707, (.pock 2 [(11278801, 1, 53708577, (.pock 23 [(2, 4, 5639400, .small), (3, 2, 7635382, .small), (5, 2, 4677690, .small)]))]))]),
    .pr (.pock 3 [(3, 2, 1477711103, .small), (17, 1, 1611929550, .small), (29, 2, 1230864504, .small)]),
    .skip 4,
    .pr (.pock 2 [(149341, 1, 712696595, (.pock 2 [(2, 2, 74670, .small), (3, 1, 66979, .small), (5, 1, 6404, .small), (19, 1, 51512, .small)]))]),
    .skip 9,
    .pr (.pock 2 [(2, 2, 947419314, .small), (71, 1, 77131008, .small), (331, 1, 1620984964, .small)]),
    .skip 1, .comp 1699, .skip 2,
    .pr (.pock 2 [(43787, 1, 741071380, (.pock 2 [(21893, 1, 14596, (.pock 2 [(421, 1, 17863, .small)]))]))]),
    .comp 241, .skip 5, .comp 317, .skip 4, .comp 3461, .skip 6,
    .pr (.pock 2 [(1533041, 1, 1729822389, (.pock 2 [(19163, 1, 1169748, (.pock 2 [(11, 1, 7900, .small), (13, 1, 18356, .small)]))]))]),
    .skip 17,
    .pr (.pock 2 [(6073201, 1, 1716130495, (.pock 11 [(2, 4, 3036600, .small), (3, 2, 64843, .small), (5, 2, 3206242, .small)]))]),
    .skip 2, .comp 311, .skip 1,
    .pr (.pock 2 [(7, 2, 1380031510, .small), (53, 1, 507927835, .small), (491, 1, 1008553203, .small)]),
    .skip 8, .comp 2777, .skip 5,
    .pr (.pock 3 [(2, 5, 947419376, .small), (6907, 1, 1064532564, (.pock 2 [(1151, 1, 1206, .small)]))]),
    .skip 6,
    .pr (.pock 3 [(2, 1, 947419383, .small), (3, 1, 127495276, .small), (9833, 1, 737229419, (.pock 2 [(1229, 1, 5707, .small)]))]),
    .skip 2, .comp 2819, .skip 16, .comp 2689, .skip 12, .comp 2767, .skip 2, .comp 389, .skip 1,
    .pr (.pock 2 [(72878417, 1, 413125264, (.pock 2 [(350377, 1, 59448378, (.pock 2 [(1123, 1, 80347, .small)]))]))]),
    .skip 2, .comp 569, .comp 619, .skip 4,
    .pr (.pock 2 [(2203301, 1, 474087101, (.pock 2 [(2003, 1, 1525412, .small)]))]), .skip 5,
    .comp 4049, .skip 2,
    .pr (.pock 2 [(49864181, 1, 797635968, (.pock 2 [(53047, 1, 7526439, (.pock 2 [(421, 1, 49731, .small)]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_35 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 35).primeFactorsList.length = 35 :=
  checkBlock_spec (p := 96621766990131037) (n := 35) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 73])
    (es := [
    .pr (.pock 6 [(2, 2, 48310883495065518, .small), (3, 1, 18984896152191010, .small), (4549, 1, 81894657465882937, .small), (6547, 1, 7367232715549076, (.pock 2 [(1091, 1, 3949, .small)]))]),
    .skip 1,
    .pr (.pock 6 [(2, 5, 48310883495065520, .small), (7, 2, 44193741624642448, .small), (213481, 1, 42434523852809872, (.pock 2 [(593, 1, 23137, .small)]))]),
    .skip 17, .comp 241, .skip 2, .comp 3541, .skip 11, .comp 469982581,
    .pr (.pock 2 [(731983083258569, 1, 2413355660060668, (.pock 2 [(91497885407321, 1, 691795776726726, (.pock 2 [(969668137, 1, 24418729932450, (.pock 2 [(13467613, 1, 936864589, (.pock 2 [(2, 2, 6733806, .small), (3, 1, 2884996, .small), (701, 1, 12319097, .small)]))]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(6053, 1, 20227575361664945, (.pock 2 [(89, 1, 2982, .small)])), (484999, 1, 50683799770229302, (.pock 2 [(80833, 1, 38492, (.pock 2 [(421, 1, 32846, .small)]))]))]),
    .skip 6, .comp 8263, .skip 2, .comp 2069, .skip 2, .comp 3062201, .skip 8, .comp 441703579, .skip 1,
    .comp 1201, .skip 9, .comp 351731, .skip 4,
    .pr (.pock 2 [(965831627, 1, 36676202408760581, (.pock 2 [(2, 1, 482915813, .small), (19219, 1, 904097572, (.pock 2 [(3203, 1, 14338, .small)]))]))]),
    .comp 524599, .skip 1,
    .pr (.pock 2 [(2195949249775709, 1, 66309768568867443, (.pock 2 [(2, 2, 1097974624887854, .small), (1471, 1, 1723146239202540, .small), (17321, 1, 762151293881267, (.pock 2 [(433, 1, 6149, .small)]))]))]),
    .comp 85060421, .skip 8,
    .pr (.pock 2 [(6530877127, 1, 67541019356312496, (.pock 3 [(2, 1, 3265438563, .small), (3, 3, 3463192588, .small), (41, 1, 754428341, .small), (67, 1, 2760545263, .small)]))]),
    .skip 10, .comp 3121, .comp 8081, .skip 2, .comp 673, .skip 5, .comp 43049, .skip 1, .comp 1361,
    .skip 2, .comp 3203, .skip 3, .comp 99667, .skip 1, .comp 1777, .comp 805223, .skip 1, .comp 367613,
    .skip 9, .comp 3709, .skip 1,
    .pr (.pock 2 [(14305413511, 1, 23464612944603299, (.pock 2 [(52983013, 1, 4379401320, (.pock 2 [(2, 2, 26491506, .small), (3, 1, 39799831, .small), (1051, 1, 46015618, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(2, 1, 48310883495065661, .small), (8629, 1, 48063115815762433, (.pock 2 [(719, 1, 2457, .small)])), (30187, 1, 1514895333816679, (.pock 5 [(3, 3, 2693, .small), (13, 1, 2503, .small)]))]),
    .skip 2, .comp 4668773, .skip 6, .comp 16319, .skip 2, .comp 45988849, .skip 1, .comp 503, .skip 2,
    .pr (.pock 2 [(683641353037, 1, 88987394978753986, (.pock 2 [(2998426987, 1, 140153394523, (.pock 2 [(3, 2, 2163029345, .small), (17, 1, 1247510070, .small), (29, 1, 1109093986, .small), (71, 1, 2105082886, .small)]))]))]),
    .skip 8, .comp 307, .comp 496511, .skip 4,
    .pr (.pock 2 [(24155441747532847, 1, 6441451132675426, (.pock 2 [(70629946630213, 1, 14039162954513037, (.pock 2 [(5885828885851, 1, 64299985601327, (.pock 2 [(39238859239, 1, 2509755478887, (.pock 2 [(252181, 1, 8330941972, (.pock 6 [(2, 2, 126090, .small), (3, 3, 44112, .small), (5, 1, 222493, .small)]))]))]))]))]))]),
    .comp 389, .skip 4, .comp 796951, .skip 5, .comp 227, .skip 2, .comp 441527701, .comp 277, .skip 4,
    .pr (.pock 2 [(363794293, 1, 33766678498306566, (.pock 2 [(531863, 1, 75387582, (.pock 2 [(15643, 1, 13403, (.pock 5 [(2, 1, 7821, .small), (3, 2, 12069, .small), (11, 1, 1403, .small)]))]))]))]),
    .skip 18,
    .pr (.pock 2 [(31469, 1, 72668312364738891, (.pock 2 [(7867, 1, 2098, (.pock 3 [(3, 2, 7378, .small), (19, 1, 6739, .small)]))])), (44207, 1, 13380660689643809, (.pock 2 [(31, 2, 4651, .small)]))]),
    .skip 10, .comp 340821443, .skip 2, .comp 532187, .skip 2, .comp 1867, .skip 3, .comp 271, .skip 4,
    .comp 1051, .skip 2, .comp 67651, .skip 2, .comp 406447, .skip 6, .comp 1607, .skip 4,
    .pr (.pock 2 [(13339, 1, 80597930358282683, (.pock 2 [(3, 3, 10196, .small), (13, 1, 5147, .small)])), (17740069, 1, 57335810286288158, (.pock 6 [(2, 2, 8870034, .small), (3, 1, 12782099, .small), (859, 1, 13254690, .small)]))]),
    .skip 2, .comp 641, .skip 3, .comp 439, .skip 7,
    .pr (.pock 2 [(20850618685829, 1, 49845373368977800, (.pock 2 [(5212654671457, 1, 1390041245722, (.pock 17 [(2, 5, 2606327335728, .small), (3, 5, 3879952633623, .small), (37, 1, 4618402036437, .small), (41, 1, 3978345271845, .small)]))]))]),
    .pr (.pock 2 [(8051813915844299, 1, 31758949540590261, (.pock 2 [(24107227292947, 1, 2734980281517144, (.pock 2 [(3171169073, 1, 19509743237229, (.pock 3 [(2, 4, 1585584536, .small), (6829, 1, 2185503491, (.pock 2 [(569, 1, 2845, .small)]))]))]))]))]),
    .skip 4, .comp 541, .skip 9,
    .pr (.pock 2 [(2, 1, 48310883495065809, .small), (1301, 1, 79588750375897781, .small), (203771, 1, 24262530816748129, (.pock 2 [(5, 1, 42460, .small), (7, 1, 131816, .small), (41, 1, 105416, .small)]))]),
    .skip 1, .comp 3119, .skip 2, .comp 49037, .skip 3, .comp 587, .skip 7, .comp 333667, .skip 2,
    .pr (.pock 2 [(1052960560909, 1, 12270788789622498, (.pock 2 [(22539613, 1, 273659240369, (.pock 2 [(29, 1, 5408347, .small), (239, 1, 16803129, .small)]))]))]),
    .comp 311, .skip 4, .comp 353,
    .pr (.pock 2 [(25991535821, 1, 43622507848236500, (.pock 2 [(1606399, 1, 11708147586, (.pock 2 [(15749, 1, 1190880, (.pock 2 [(127, 1, 5208, .small)]))]))]))]),
    .skip 4, .comp 463, .skip 6,
    .pr (.pock 2 [(421384441901, 1, 26900689715562156, (.pock 2 [(113887687, 1, 338281845625, (.pock 2 [(3, 1, 5308350, .small), (11, 1, 11814636, .small), (409, 1, 109423616, .small)]))]))]),
    .skip 2, .comp 1283, .skip 11, .comp 86084741, .skip 4,
    .pr (.pock 2 [(3857464348057, 1, 31812798422711616, (.pock 2 [(1623511931, 1, 3660924097509, (.pock 2 [(5598317, 1, 366507764, (.pock 2 [(1399579, 1, 2612548, (.pock 2 [(12277, 1, 1343285, (.pock 2 [(2, 2, 6138, .small), (3, 2, 4225, .small), (11, 1, 9211, .small)]))]))]))]))]))]),
    .skip 15, .comp 5563, .skip 11,
    .pr (.pock 2 [(8422399493561, 1, 32213074272936337, (.pock 2 [(16196922103, 1, 1235266420867, (.pock 2 [(3, 1, 6904087642, .small), (67, 1, 5543895985, .small), (1489, 1, 13255399938, .small)]))]))]),
    .skip 1, .comp 3233257, .skip 5, .comp 1187, .skip 14, .comp 2663779, .comp 1319, .skip 2,
    .comp 523, .skip 2, .comp 1237, .skip 1, .comp 719, .skip 2,
    .pr (.pock 2 [(48310883495065931, 1, 32207255663377288, (.pock 2 [(31, 1, 34132703809508983, .small), (257, 1, 12356474563650983, .small), (421, 1, 30172654376861714, .small), (569, 1, 3716982860799413, .small)]))]),
    .skip 2, .comp 8398547, .comp 1579, .skip 13, .comp 3249913, .skip 3, .comp 28643, .skip 5,
    .comp 2543, .skip 8, .comp 45121, .skip 1, .comp 1321, .skip 2, .comp 661, .skip 6,
    .pr (.pock 2 [(39050457907, 1, 2287717915737998, (.pock 2 [(224427919, 1, 6947580892, (.pock 2 [(3, 1, 29871817, .small), (11, 1, 211530957, .small), (13, 1, 184080206, .small), (89, 1, 163348807, .small)]))]))]),
    .skip 2, .comp 19862233, .skip 5, .comp 1021, .skip 10, .comp 2903, .skip 3, .comp 190492103,
    .skip 10, .comp 239, .skip 2, .comp 634471, .skip 9, .comp 115214357, .skip 4, .comp 317, .skip 6,
    .pr (.pock 2 [(402590695792217, 1, 48194557477691631, (.pock 3 [(2, 3, 201295347896108, .small), (19, 1, 312881716007558, .small), (763613, 1, 353586424718656, (.pock 2 [(2, 2, 381806, .small), (349, 1, 226080, .small)]))]))]),
    .skip 4,
    .pr (.pock 2 [(1380310957001887, 1, 54789187028402889, (.pock 2 [(7041899849, 1, 1020758527093654, (.pock 2 [(12397711, 1, 714983441, (.pock 2 [(5, 1, 4908415, .small), (13, 1, 5714822, .small), (83, 1, 3259322, .small)]))]))]))]),
    .skip 12, .comp 257, .skip 2, .comp 200929, .skip 1, .comp 1033, .skip 6, .comp 383523053, .skip 7,
    .comp 5153, .comp 3634171, .skip 4, .comp 389, .skip 6, .comp 229, .skip 1, .comp 4519, .skip 2,
    .comp 98641, .skip 8,
    .pr (.pock 2 [(9662176699013221, 1, 91049250614357235, (.pock 2 [(89, 1, 5889620856240629, .small), (863, 1, 3503819133477975, .small), (1621, 1, 8765248863844826, .small)]))]),
    .comp 9740239, .skip 7, .comp 1399,
    .pr (.pock 6 [(2, 1, 48310883495066115, .small), (3, 6, 37711258675939504, .small), (7, 1, 25973889039063837, .small), (41443, 1, 28539686260626468, (.pock 2 [(6907, 1, 15130, (.pock 2 [(1151, 1, 1206, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(1659160861, 1, 30657927612778456, (.pock 2 [(3950383, 1, 758772218, (.pock 3 [(2, 1, 1975191, .small), (3, 1, 377187, .small), (541, 1, 75528, .small)]))]))]),
    .skip 2, .comp 223, .skip 1, .comp 379, .skip 9,
    .pr (.pock 5 [(2, 4, 48310883495066136, .small), (3329, 1, 58559180921548147, .small), (33083, 1, 45409031640952838, (.pock 2 [(2, 1, 16541, .small), (7, 1, 8577, .small), (17, 1, 17575, .small)]))]),
    .skip 4, .comp 311, .skip 6, .comp 27697, .skip 1,
    .pr (.pock 2 [(138031095700189, 1, 2465001150339001, (.pock 2 [(3834197102783, 1, 25268807039284, (.pock 2 [(4840559, 1, 3770213232778, (.pock 2 [(2420279, 1, 1613520, (.pock 2 [(172877, 1, 1586780, (.pock 2 [(3929, 1, 5925, .small)]))]))]))]))]))]),
    .skip 3, .comp 583862801, .skip 1, .comp 113374757, .skip 6, .comp 479, .skip 1, .comp 22990157,
    .comp 68581, .skip 4,
    .pr (.pock 2 [(236443687177, 1, 83233501911884061, (.pock 2 [(1167139, 1, 222941490752, (.pock 5 [(3, 2, 31317, .small), (7, 1, 714754, .small), (59, 1, 1090715, .small)]))]))]),
    .skip 6,
    .pr (.pock 2 [(19116503479, 1, 4444112767124930, (.pock 2 [(402131, 1, 273709660, (.pock 2 [(40213, 1, 292852, (.pock 2 [(1117, 1, 16100, .small)]))]))]))]),
    .skip 1, .comp 443, .skip 2, .comp 2063,
    .pr (.pock 2 [(681011479, 1, 22612616330066919, (.pock 2 [(5404853, 1, 481548876, (.pock 2 [(1351213, 1, 4684206, (.pock 2 [(112601, 1, 631226, (.pock 2 [(563, 1, 42390, .small)]))]))]))]))]),
    .skip 4, .comp 359, .comp 1508867, .skip 10,
    .pr (.pock 2 [(13858714693, 1, 83012425190785798, (.pock 2 [(3, 2, 7247268113, .small), (149, 1, 5693398474, .small), (409, 1, 12504473580, .small)]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_36 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 36).primeFactorsList.length = 36 :=
  checkBlock_spec (p := 140123307631) (n := 36) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 29])
    (es := [
    .pr (.pock 2 [(4670776921, 1, 73040245383, (.pock 2 [(101627, 1, 4379194779, (.pock 2 [(7, 2, 2044, .small), (17, 1, 59239, .small)]))]))]),
    .skip 4,
    .pr (.pock 2 [(9923747, 1, 24252473384, (.pock 2 [(708839, 1, 5277764, (.pock 2 [(13, 1, 25780, .small), (137, 1, 372529, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(7, 1, 94604961163, .small), (257, 1, 52692132587, .small), (263, 1, 109054766268, .small)]),
    .skip 5, .comp 10163, .skip 5, .comp 439, .comp 18917, .skip 1, .comp 12119, .comp 2917, .skip 1,
    .comp 2729, .skip 11,
    .pr (.pock 2 [(70061653853, 1, 46707769236, (.pock 2 [(60606967, 1, 13597358188, (.pock 5 [(3, 1, 28238807, .small), (7, 1, 42400682, .small), (1051, 1, 45154264, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(959748683, 1, 70661090669, (.pock 2 [(62819, 1, 835749986, (.pock 2 [(641, 1, 53179, .small)]))]))]),
    .skip 6, .comp 1697, .skip 2, .comp 1879, .skip 1, .comp 31079, .skip 2, .comp 347, .skip 3,
    .pr (.pock 2 [(2482871, 1, 113333542585, (.pock 2 [(5, 1, 2138706, .small), (13, 1, 1027804, .small), (71, 1, 881063, .small)]))]),
    .skip 1,
    .pr (.pock 3 [(2, 4, 70061653880, .small), (5, 1, 29895086354, .small), (11149, 1, 100416307233, (.pock 2 [(929, 1, 6605, .small)]))]),
    .pr (.pock 2 [(3, 2, 55468058087, .small), (31, 1, 46971326213, .small), (37, 2, 129497613925, .small)]),
    .skip 2, .comp 45589, .skip 5,
    .pr (.pock 2 [(86495869, 1, 115806900025, (.pock 2 [(2402663, 1, 74184502, (.pock 2 [(2297, 1, 803099, .small)]))]))]),
    .skip 2, .comp 124351, .skip 10, .comp 277, .skip 3, .comp 677, .skip 7, .comp 2663, .skip 2,
    .comp 509, .skip 3,
    .pr (.pock 2 [(101982029, 1, 125147199311, (.pock 2 [(142433, 1, 35679647, (.pock 2 [(4451, 1, 103931, .small)]))]))]),
    .skip 1, .comp 389, .comp 1249, .skip 7,
    .pr (.pock 2 [(35030826967, 1, 9341553858, (.pock 2 [(3, 1, 30220933661, .small), (73, 1, 34573167029, .small), (1063, 1, 22145865914, .small)]))]),
    .pr (.pock 2 [(17109073, 1, 75950026420, (.pock 5 [(2, 4, 8554536, .small), (17, 1, 12813106, .small), (29, 1, 16929191, .small)]))]),
    .skip 4,
    .pr (.pock 3 [(2, 3, 70061653940, .small), (59, 1, 31109850562, .small), (5281, 1, 112649827324, (.pock 7 [(2, 5, 2640, .small), (3, 1, 1292, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(5317369, 1, 102488845423, (.pock 17 [(2, 3, 2658684, .small), (3, 1, 2536794, .small), (7, 1, 1636679, .small), (31, 1, 4860853, .small)]))]),
    .skip 1, .comp 2239, .skip 2,
    .pr (.pock 2 [(526779353, 1, 103977800432, (.pock 2 [(11, 1, 136820461, .small), (2113, 1, 396145850, .small)]))]),
    .comp 1361, .skip 4, .comp 33479,
    .pr (.pock 2 [(834067309, 1, 102177457424, (.pock 2 [(3021983, 1, 831415519, (.pock 2 [(1510991, 1, 1007328, (.pock 2 [(5, 1, 897371, .small), (13, 1, 1229587, .small), (59, 1, 1126988, .small)]))]))]))]),
    .skip 4,
    .pr (.pock 2 [(13, 1, 96375222047, .small), (157, 1, 78462629093, .small), (1543, 1, 111058089080, .small)]),
    .skip 3, .comp 619, .skip 4, .comp 251, .comp 223, .skip 4, .comp 209533, .skip 6, .comp 271,
    .skip 1, .comp 6827, .skip 9,
    .pr (.pock 2 [(4670776933, 1, 2348435328, (.pock 2 [(389231411, 1, 77561131, (.pock 2 [(101627, 1, 137582157, (.pock 2 [(7, 2, 2044, .small), (17, 1, 59239, .small)]))]))]))]),
    .skip 4, .comp 15349, .skip 2, .comp 1229, .comp 14843, .skip 11,
    .pr (.pock 5 [(2, 29, 70061654016, .small)]), .skip 1,
    .pr (.pock 2 [(35030827009, 1, 65390877084, (.pock 7 [(2, 27, 17515413504, .small)]))]), .skip 6,
    .comp 751, .skip 14, .comp 421, .skip 5, .comp 367, .skip 1, .comp 3919,
    .pr (.pock 2 [(23353884683, 1, 24465974430, (.pock 2 [(29412953, 1, 4224391501, (.pock 2 [(159853, 1, 4338124, (.pock 22 [(2, 2, 79926, .small), (3, 1, 115237, .small), (7, 1, 12882, .small), (11, 1, 49484, .small)]))]))]))]),
    .skip 4, .comp 131939, .skip 5,
    .pr (.pock 3 [(2, 3, 70061654060, .small), (71, 1, 1608391816, .small), (2029, 1, 5143025042, .small)]),
    .comp 5171, .skip 8,
    .pr (.pock 2 [(778462823, 1, 120747693263, (.pock 2 [(389231411, 1, 259487608, (.pock 2 [(101627, 1, 137582157, (.pock 2 [(7, 2, 2044, .small), (17, 1, 59239, .small)]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(1373757923, 1, 73836054474, (.pock 2 [(686878961, 1, 457919308, (.pock 3 [(2, 4, 343439480, .small), (5, 1, 192989014, .small), (863, 1, 90475123, .small)]))]))]),
    .skip 1, .comp 7019, .skip 18,
    .pr (.pock 2 [(489743, 1, 95353787647, (.pock 2 [(11, 1, 254736, .small), (113, 1, 58344, .small)]))]),
    .skip 10, .comp 9391, .skip 2, .comp 761, .comp 111581, .skip 1, .comp 3023, .skip 12, .comp 653,
    .skip 1,
    .pr (.pock 2 [(35030827063, 1, 121440200486, (.pock 3 [(7, 2, 22231015550, .small), (11, 1, 10102367073, .small), (17, 1, 16955762670, .small), (47, 1, 16368134997, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(639307, 1, 69209233091, (.pock 2 [(11839, 1, 592032, (.pock 2 [(1973, 1, 7141, .small)]))]))]),
    .skip 2, .comp 499, .skip 1, .comp 293, .skip 9, .comp 1861, .skip 8, .comp 1607, .skip 5,
    .pr (.pock 7 [(2, 5, 70061654160, .small), (31, 1, 128532737841, .small), (491, 1, 76184766484, .small)]),
    .skip 4, .comp 1327, .skip 2,
    .pr (.pock 2 [(1311623, 1, 67127228550, (.pock 5 [(2, 1, 655811, .small), (13, 1, 1004183, .small), (61, 1, 554424, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(64811891, 1, 90779619139, (.pock 2 [(11, 1, 30851490, .small), (13, 1, 55064895, .small), (61, 1, 32894484, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(2, 2, 70061654174, .small), (269, 1, 82112307872, .small), (509, 1, 17394140637, .small)]),
    .skip 3,
    .pr (.pock 2 [(2, 2, 70061654178, .small), (3, 2, 48298397644, .small), (79, 1, 67807921312, .small), (241, 1, 117209336531, .small)]),
    .skip 1,
    .pr (.pock 3 [(2, 3, 70061654180, .small), (173, 1, 65148263938, .small), (1187, 1, 124499388115, .small)]),
    .comp 277, .skip 7, .comp 3359, .skip 3, .comp 78467, .skip 4, .comp 1092997, .skip 14,
    .pr (.pock 2 [(12900323, 1, 95100338931, (.pock 2 [(157321, 1, 12867929, (.pock 7 [(2, 3, 78660, .small), (3, 2, 82915, .small), (19, 1, 132120, .small)]))]))]),
    .skip 2, .comp 135469, .skip 2,
    .pr (.pock 2 [(2415919111, 1, 100654362023, (.pock 3 [(5, 1, 403458859, .small), (11, 1, 1652089036, .small), (1399, 1, 330211072, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(707693477, 1, 94831926114, (.pock 2 [(7, 2, 328173016, .small), (17, 1, 76619403, .small), (47, 1, 678521522, .small)]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_37 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 37).primeFactorsList.length = 37 :=
  checkBlock_spec (p := 272694457521574171) (n := 37) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 11, 11])
    (es := [
    .pr (.pock 2 [(102764352263, 1, 256661354120549388, (.pock 2 [(9711241, 1, 23808936758, (.pock 13 [(2, 3, 4855620, .small), (3, 1, 5191458, .small), (5, 1, 3455850, .small), (7, 1, 8627333, .small), (11, 1, 5519143, .small)]))]))]),
    .skip 2, .comp 14969, .skip 5, .comp 661, .skip 4, .comp 529547,
    .pr (.pock 23 [(2, 3, 136347228760787100, .small), (2203, 1, 265791264673951673, .small), (35251, 1, 223906812180114979, (.pock 3 [(3, 1, 34778, .small), (5, 3, 24851, .small)]))]),
    .skip 7, .comp 2083, .skip 2, .comp 15817, .skip 2, .comp 2311, .skip 14, .comp 443, .skip 14,
    .comp 131743, .skip 5, .comp 4649, .comp 63927427, .skip 4,
    .pr (.pock 3 [(2, 3, 136347228760787156, .small), (31, 2, 202407365052495521, .small), (383969, 1, 90566539693667615, (.pock 3 [(2, 5, 191984, .small), (13, 2, 9705, .small)]))]),
    .skip 3, .comp 15349, .skip 2, .comp 257, .skip 5, .comp 433, .skip 4, .comp 379, .skip 3,
    .comp 1181, .skip 7, .comp 4831, .skip 2, .comp 965659, .comp 153059, .skip 4, .comp 1303073,
    .skip 2, .comp 587, .comp 616016179, .skip 10, .comp 211, .skip 2, .comp 1811, .skip 9, .comp 6121,
    .skip 4, .comp 2339, .skip 2, .comp 437807663, .skip 3, .comp 1480483, .skip 2, .comp 2999, .skip 1,
    .pr (.pock 2 [(39983, 1, 156999440368955253, (.pock 2 [(19991, 1, 13328, (.pock 2 [(1999, 1, 6820, .small)]))])), (113227, 1, 18740462944496258, (.pock 3 [(3, 1, 56356, .small), (113, 1, 65896, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(199338053743841, 1, 252352719651416777, (.pock 3 [(2, 5, 99669026871920, .small), (11, 1, 131433795371631, .small), (227, 1, 78648857034076, .small), (821, 1, 16089504310777, .small)]))]),
    .skip 1, .comp 347, .skip 2, .comp 937, .skip 5, .comp 233, .comp 2389, .skip 4, .comp 31321,
    .skip 3, .comp 16067993, .skip 8, .comp 313, .skip 4, .comp 136189, .skip 3, .comp 45827, .skip 2,
    .comp 419, .skip 2,
    .pr (.pock 2 [(13156724599, 1, 52337166484649652, (.pock 2 [(3577141, 1, 3776483231, (.pock 2 [(3, 2, 1509151, .small), (5, 1, 3432684, .small), (7, 1, 1392401, .small), (17, 1, 852874, .small)]))]))]),
    .skip 8,
    .pr (.pock 2 [(7574846042265961, 1, 143319441061049131, (.pock 2 [(2036248936093, 1, 561684789001531, (.pock 2 [(53512271, 1, 1627158476902, (.pock 3 [(5, 1, 49814165, .small), (7, 1, 17023004, .small), (367, 1, 45817489, .small)]))]))]))]),
    .skip 1, .comp 47947, .comp 83701, .skip 1, .comp 281, .skip 5, .comp 449, .skip 8, .comp 5081,
    .skip 6, .comp 1307, .skip 2,
    .pr (.pock 2 [(264386379919, 1, 205162960638161782, (.pock 2 [(44064396653, 1, 197240632638, (.pock 2 [(2, 2, 22032198326, .small), (383, 1, 34570377223, .small), (443, 1, 43107012254, .small)]))]))]),
    .skip 1, .comp 733,
    .pr (.pock 7 [(3, 1, 111020092871971061, .small), (7, 1, 17357729205664896, .small), (23, 2, 107360641062469286, .small), (71, 1, 223063049001460738, .small), (1613, 1, 249092106637277526, .small)]),
    .skip 1, .comp 931313, .skip 5,
    .pr (.pock 2 [(6874193489, 1, 55239197816699991, (.pock 2 [(429637093, 1, 3711760293, (.pock 2 [(35803091, 1, 40183396, (.pock 2 [(5, 1, 10414362, .small), (43, 1, 12036146, .small), (53, 1, 1147125, .small)]))]))]))]),
    .pr (.pock 2 [(9508174948451, 1, 206726576403816550, (.pock 2 [(1388054737, 1, 4276005589956, (.pock 2 [(181873, 1, 451968093, (.pock 5 [(2, 4, 90936, .small), (3, 3, 88676, .small)]))]))]))]),
    .skip 4, .comp 373, .skip 5,
    .pr (.pock 2 [(4216185681709, 1, 135674460118671999, (.pock 2 [(350997809, 1, 3488414539179, (.pock 2 [(3133909, 1, 15262506, (.pock 2 [(3, 2, 2877148, .small), (263, 1, 2474651, .small)]))]))]))]),
    .skip 6, .comp 631, .skip 1, .comp 619, .comp 17581, .skip 1,
    .pr (.pock 2 [(1350092867293, 1, 62742508762028258, (.pock 2 [(34756793, 1, 929226061389, (.pock 2 [(620657, 1, 32373762, (.pock 2 [(38791, 1, 346833, (.pock 2 [(431, 1, 2233, .small)]))]))]))]))]),
    .comp 457, .skip 8, .comp 2963, .skip 4, .comp 1721, .skip 5, .comp 1282387, .skip 9, .comp 307,
    .skip 1, .comp 1289, .skip 3, .comp 1072327, .skip 2, .comp 223, .skip 2, .comp 136813, .skip 2,
    .comp 1597, .skip 5, .comp 251, .skip 4, .comp 257, .skip 8, .comp 3300593, .comp 4337, .skip 2,
    .comp 349, .skip 2, .comp 894810991, .skip 4, .comp 12703, .skip 6, .comp 3705343, .skip 2,
    .comp 439, .skip 2, .comp 4196981, .skip 4, .comp 239, .skip 5,
    .pr (.pock 2 [(4955378112331, 1, 138391324641992074, (.pock 2 [(4758701, 1, 3566179997793, (.pock 2 [(2, 2, 2379350, .small), (5, 2, 2526817, .small), (23, 1, 801023, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(227, 1, 172560008840280517, .small), (8922223, 1, 145628856546111605, (.pock 2 [(495679, 1, 6118123, (.pock 2 [(82613, 1, 298981, (.pock 2 [(1087, 1, 15928, .small)]))]))]))]),
    .comp 367, .skip 1, .comp 24049, .skip 11, .comp 2713,
    .pr (.pock 2 [(3756081029, 1, 23100267423562132, (.pock 2 [(134145751, 1, 188506590, (.pock 3 [(5, 3, 35887122, .small), (383, 1, 102982269, .small)]))]))]),
    .skip 1, .comp 1999, .skip 3, .comp 523, .skip 5, .comp 104750411, .skip 2,
    .pr (.pock 2 [(11614892985841, 1, 202084309635752570, (.pock 2 [(21576187, 1, 726871835449, (.pock 2 [(12889, 1, 1568285, (.pock 2 [(179, 1, 11013, .small)]))]))]))]),
    .skip 1, .comp 100110679, .skip 2, .comp 1063, .skip 5,
    .pr (.pock 2 [(1331615647, 1, 4032776485894370, (.pock 5 [(3, 3, 925605406, .small), (19, 2, 377042465, .small), (83, 1, 402794553, .small)]))]),
    .skip 2,
    .pr (.pock 5 [(2, 1, 136347228760787513, .small), (7, 1, 107208187590861235, .small), (4297, 1, 86762652414247529, .small), (11447, 1, 85403403342164529, (.pock 5 [(2, 1, 5723, .small), (59, 1, 6951, .small)]))]),
    .comp 5174431, .skip 13, .comp 3023, .skip 5,
    .pr (.pock 2 [(1340002387, 1, 68719298762438677, (.pock 2 [(24814859, 1, 647170241, (.pock 2 [(12407429, 1, 8271620, (.pock 2 [(11, 1, 4440079, .small), (419, 1, 6801769, .small)]))]))]))]),
    .skip 6, .comp 769, .skip 4, .comp 1627, .skip 9, .comp 77999, .skip 2, .comp 1823, .skip 1,
    .pr (.pock 2 [(23, 1, 42178392456739514, .small), (22941337, 1, 199704362347587553, (.pock 5 [(2, 3, 11470668, .small), (11, 1, 11827270, .small), (67, 1, 12364492, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(495008890231, 1, 27831199001565479, (.pock 2 [(1093, 1, 357181583845, .small), (3079, 1, 224652407017, .small)]))]),
    .skip 3, .comp 919, .skip 2, .comp 17123, .skip 1,
    .pr (.pock 2 [(1455394277, 1, 117810011792259343, (.pock 2 [(7, 3, 599519711, .small), (17, 1, 57982712, .small), (23, 1, 90349866, .small)]))]),
    .skip 6,
    .pr (.pock 2 [(2272453812679793, 1, 111179871508141418, (.pock 2 [(332619117781, 1, 930077152107286, (.pock 2 [(2, 2, 166309558890, .small), (5, 1, 239842363669, .small), (173, 1, 40932280161, .small), (641, 1, 85346468693, .small)]))]))]),
    .skip 4,
    .pr (.pock 2 [(634173157026919, 1, 60289459798696688, (.pock 2 [(276109451, 1, 397455764174202, (.pock 2 [(5, 2, 194930613, .small), (43, 1, 4833758, .small), (167, 1, 55140772, .small)]))]))]),
    .skip 3, .comp 4129, .skip 4,
    .pr (.pock 2 [(2, 2, 136347228760787594, .small), (11, 1, 116094616711002978, .small), (67, 1, 181009793200793912, .small), (322769, 1, 182657050898854109, (.pock 2 [(20173, 1, 232570, (.pock 2 [(41, 2, 5767, .small)]))]))]),
    .skip 8,
    .pr (.pock 2 [(199, 1, 76131576141474775, .small), (2734513, 1, 207527566514953641, (.pock 2 [(5179, 1, 1973842, (.pock 2 [(863, 1, 2384, .small)]))]))]),
    .skip 9, .comp 223732409, .skip 1,
    .pr (.pock 2 [(384076700734613, 1, 72808225507440011, (.pock 2 [(2, 2, 192038350367306, .small), (17, 1, 103385365979583, .small), (317489, 1, 320569898120983, (.pock 2 [(19843, 1, 31325, (.pock 2 [(3307, 1, 10079, .small)]))]))]))]),
    .comp 797, .skip 2, .comp 439457243, .skip 4, .comp 129529, .skip 5,
    .pr (.pock 2 [(157621387421, 1, 246389053521036269, (.pock 2 [(1125867053, 1, 63751634951, (.pock 2 [(221453, 1, 701952895, (.pock 2 [(719, 1, 209430, .small)]))]))]))]),
    .skip 3, .comp 2663, .skip 10, .comp 80363, .skip 5, .comp 80917, .skip 3, .comp 2909, .skip 2,
    .pr (.pock 2 [(15354179041, 1, 6280467951883855, (.pock 2 [(184901, 1, 6458553305, (.pock 2 [(43, 2, 33885, .small)]))]))]),
    .skip 1, .comp 10759669, .skip 5, .comp 251, .skip 8, .comp 3259, .skip 2, .comp 3019, .skip 6,
    .comp 405091, .skip 13, .comp 3449, .skip 3,
    .pr (.pock 2 [(248355607943147, 1, 267013798287113360, (.pock 2 [(11, 1, 229162489998560, .small), (2268403, 1, 125267122661972, (.pock 2 [(5179, 1, 1115274, (.pock 2 [(863, 1, 2384, .small)]))]))]))]),
    .skip 2, .comp 9421, .skip 4, .comp 2034317, .skip 2,
    .pr (.pock 2 [(2, 2, 136347228760787714, .small), (31, 1, 187165575290037245, .small), (43, 1, 177857473976003525, .small), (354677, 1, 31310847283355295, (.pock 2 [(2, 2, 177338, .small), (7, 1, 42485, .small), (53, 1, 290325, .small)]))]),
    .pr (.pock 2 [(3, 1, 58828075349082288, .small), (5, 1, 137995948708547315, .small), (11, 1, 166744819742059577, .small), (53, 1, 46488335815232086, .small), (83, 1, 59420004821862789, .small), (1663, 1, 132894543482539527, .small)]),
    .skip 2, .comp 241, .skip 4, .comp 257093,
    .pr (.pock 2 [(9524114889689, 1, 9044082444662819, (.pock 2 [(2329773701, 1, 2826888986172, (.pock 2 [(134669, 1, 1348190022, (.pock 2 [(2, 2, 67334, .small), (131, 1, 24077, .small)]))]))]))]),
    .skip 5, .comp 4483, .skip 5, .comp 751, .skip 1, .comp 40519, .skip 6, .comp 55259, .skip 2,
    .comp 8627, .skip 1, .comp 12899, .comp 30853, .skip 7,
    .pr (.pock 2 [(340892786629, 1, 227618610256728005, (.pock 2 [(8743531, 1, 103170310383, (.pock 13 [(3, 1, 8288004, .small), (5, 1, 1358813, .small), (379, 1, 57919, .small)]))]))]),
    .skip 3, .comp 834961, .skip 5, .comp 89983, .skip 1, .comp 1903651, .skip 8, .comp 241639,
    .comp 2437, .skip 1, .comp 1511,
    .pr (.pock 2 [(2248975409, 1, 90160224614592444, (.pock 2 [(140560963, 1, 728930902, (.pock 2 [(23426827, 1, 11155632, (.pock 2 [(95231, 1, 21030406, (.pock 3 [(5, 1, 79219, .small), (89, 1, 63730, .small)]))]))]))]))]),
    .skip 8, .comp 2081, .skip 5, .comp 5923, .skip 1, .comp 669081913, .skip 3,
    .pr (.pock 2 [(4607103522919, 1, 218469434923805301, (.pock 2 [(13, 1, 288634999466, .small), (491, 1, 3507651037361, .small), (1259, 1, 936355418312, .small)]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_38 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 38).primeFactorsList.length = 38 :=
  checkBlock_spec (p := 803356678297) (n := 38) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 13])
    (es := [
    .pr (.pock 2 [(128249789, 1, 611020232347, (.pock 2 [(32062447, 1, 8549986, (.pock 2 [(45673, 1, 20779039, (.pock 5 [(2, 3, 22836, .small), (3, 1, 44282, .small), (11, 1, 5718, .small)]))]))]))]),
    .skip 11, .comp 919, .skip 4, .comp 599, .skip 2, .comp 277163, .comp 9203, .skip 1, .comp 479,
    .skip 3,
    .pr (.pock 2 [(13839047, 1, 542146450048, (.pock 2 [(13, 1, 1316456, .small), (373, 1, 4424366, .small)]))]),
    .skip 2, .comp 16741, .skip 1, .comp 2969, .comp 347, .skip 4, .comp 154157, .skip 6, .comp 95111,
    .skip 7, .comp 1721, .skip 2,
    .pr (.pock 2 [(1326389, 1, 37126385802, (.pock 2 [(2, 2, 663194, .small), (7, 1, 1164335, .small), (127, 1, 567375, .small)]))]),
    .skip 8,
    .pr (.pock 2 [(52513837, 1, 385478657732, (.pock 2 [(101771, 1, 27045632, (.pock 2 [(10177, 1, 75607, (.pock 7 [(2, 6, 5088, .small), (3, 1, 5193, .small)]))]))]))]),
    .comp 187373, .skip 1, .comp 5711, .skip 6, .comp 7057, .skip 5,
    .pr (.pock 2 [(2, 1, 401678339229, .small), (83, 1, 53253017048, .small), (5413, 1, 324660530284, (.pock 5 [(2, 2, 2706, .small), (3, 1, 3200, .small), (11, 1, 5066, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(67, 1, 734310181530, .small), (17959, 1, 626506380585, (.pock 6 [(2, 1, 8979, .small), (3, 1, 14943, .small), (41, 1, 6642, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(2, 2, 401678339234, .small), (17, 1, 251644096801, .small), (223, 2, 261610533389, .small)]),
    .pr (.pock 2 [(923398481, 1, 668428492941, (.pock 3 [(2, 4, 461699240, .small), (5, 1, 488922528, .small), (19, 1, 327660735, .small), (23, 1, 263763070, .small)]))]),
    .skip 2, .comp 26801, .skip 14, .comp 64067, .skip 4, .comp 2269, .skip 14, .comp 48619, .comp 467,
    .skip 4,
    .pr (.pock 2 [(591573401, 1, 730765071418, (.pock 2 [(268897, 1, 569217666, (.pock 2 [(2801, 1, 132971, .small)]))]))]),
    .comp 257, .skip 2,
    .pr (.pock 3 [(3, 5, 557575252346, .small), (13, 2, 597037760006, .small), (23, 1, 425469424507, .small)]),
    .skip 2, .comp 30347, .skip 8, .comp 1447, .skip 4, .comp 9439, .comp 5387, .skip 2,
    .pr (.pock 2 [(1141417, 1, 101457041304, (.pock 10 [(2, 3, 570708, .small), (3, 2, 668737, .small), (83, 1, 838400, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(41, 1, 52150073823, .small), (103, 1, 638344895476, .small), (331, 1, 119758549409, .small)]),
    .skip 6, .comp 7919, .skip 2, .comp 9421, .skip 4, .comp 229, .skip 8, .comp 809063, .skip 2,
    .comp 1193, .comp 2281, .skip 11, .comp 307, .skip 1,
    .pr (.pock 2 [(1805231, 1, 469218666778, (.pock 2 [(7, 1, 1606041, .small), (17, 1, 823641, .small), (37, 1, 641013, .small)]))]),
    .skip 6,
    .pr (.pock 5 [(3, 2, 767117012313, .small), (347, 1, 730580573202, .small), (2069, 1, 473985710776, .small)]),
    .skip 2, .comp 2381, .skip 10, .comp 19603, .comp 929, .skip 13, .comp 106751, .skip 3, .comp 79193,
    .skip 1, .comp 2749, .comp 7949, .skip 7, .comp 2473,
    .pr (.pock 7 [(2, 4, 401678339400, .small), (3, 2, 2192840145, .small), (5, 2, 549991381780, .small), (13, 1, 604689938880, .small), (71, 1, 400632503213, .small)]),
    .skip 2, .comp 1427, .skip 1, .comp 1571, .skip 8, .comp 643, .skip 3,
    .pr (.pock 5 [(3, 3, 370640610414, .small), (79, 1, 164010517954, .small), (1217, 1, 643886298294, .small)]),
    .skip 1, .comp 12953, .comp 929141, .skip 4, .comp 4421, .skip 6,
    .pr (.pock 2 [(2728997, 1, 800848312261, (.pock 2 [(29663, 1, 2287372, (.pock 2 [(14831, 1, 9888, (.pock 2 [(1483, 1, 2972, .small)]))]))]))]),
    .skip 4, .comp 1201, .comp 521, .skip 4,
    .pr (.pock 2 [(4366068907, 1, 388705860752, (.pock 2 [(8176159, 1, 4316472635, (.pock 2 [(454231, 1, 3377438, (.pock 2 [(3, 2, 272744, .small), (5, 1, 217531, .small), (7, 2, 139165, .small)]))]))]))]),
    .skip 3,
    .pr (.pock 5 [(2, 4, 401678339448, .small), (85259, 1, 624247642453, (.pock 2 [(907, 1, 7058, .small)]))]),
    .skip 2, .comp 653, .skip 4,
    .pr (.pock 2 [(1420603, 1, 321713665025, (.pock 2 [(4013, 1, 594907, .small)]))]), .skip 2,
    .comp 659, .skip 8, .comp 61879,
    .pr (.pock 2 [(328974889, 1, 759918525195, (.pock 7 [(2, 3, 164487444, .small), (11, 1, 174218578, .small), (17, 1, 61229123, .small), (23, 1, 30571696, .small)]))]),
    .skip 5, .comp 563, .skip 10,
    .pr (.pock 2 [(200839169743, 1, 696242455110, (.pock 2 [(1761747103, 1, 109670801118, (.pock 2 [(94201, 1, 804361296, (.pock 11 [(2, 3, 47100, .small), (3, 1, 23156, .small), (5, 2, 52411, .small)]))]))]))]),
    .skip 2, .comp 263, .skip 5, .comp 11743, .skip 2, .comp 997, .skip 5, .comp 1429, .skip 11,
    .pr (.pock 2 [(101331569, 1, 116472148653, (.pock 3 [(2, 4, 50665784, .small), (29, 1, 90643034, .small), (107, 1, 12854054, .small)]))]),
    .skip 8, .comp 2393, .skip 2, .comp 347, .skip 9,
    .pr (.pock 2 [(2, 2, 401678339538, .small), (7, 1, 738097114679, .small), (35617, 1, 281065893948, (.pock 5 [(2, 5, 17808, .small), (7, 1, 4125, .small)]))]),
    .skip 4, .comp 620869,
    .pr (.pock 2 [(5578865827, 1, 720085297911, (.pock 2 [(17, 2, 4599063656, .small), (337, 1, 2474827513, .small)]))]),
    .skip 1, .comp 173209, .skip 6, .comp 5119, .skip 2, .comp 24029, .skip 1, .comp 228281, .comp 233,
    .skip 11,
    .pr (.pock 2 [(1653671, 1, 711676191931, (.pock 2 [(165367, 1, 486564, (.pock 2 [(9187, 1, 149197, (.pock 2 [(1531, 1, 3354, .small)]))]))]))]),
    .skip 13, .comp 5741, .comp 5861, .skip 4, .comp 12611, .skip 2, .comp 457, .skip 5, .comp 751,
    .skip 2,
    .pr (.pock 5 [(2, 1, 401678339603, .small), (449, 1, 271628337503, .small), (1069, 1, 7746623494, .small)]),
    .skip 5, .comp 547,
    .pr (.pock 3 [(5, 1, 569147976682, .small), (251, 1, 658623022317, .small), (1787, 1, 706149125640, .small)]),
    .skip 10,
    .pr (.pock 2 [(9037243, 1, 580668933431, (.pock 2 [(9473, 1, 7387502, (.pock 3 [(2, 8, 4736, .small)]))]))]),
    .skip 2, .comp 757, .skip 5, .comp 42209,
    .pr (.pock 2 [(15683821, 1, 279460847749, (.pock 2 [(6079, 1, 7424614, (.pock 2 [(1013, 1, 193, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(3, 3, 502626589952, .small), (13, 1, 148554326309, .small), (41, 1, 45779116348, .small), (157, 1, 262406260471, .small)]),
    .skip 1, .comp 623621, .skip 6,
    .pr (.pock 2 [(6375846661, 1, 543709002114, (.pock 2 [(2872003, 1, 1648553900, (.pock 2 [(7, 1, 2325936, .small), (19, 1, 1336608, .small), (59, 1, 368660, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(74842247, 1, 692060995832, (.pock 2 [(1207133, 1, 49315061, (.pock 2 [(13121, 1, 778007, (.pock 7 [(2, 6, 6560, .small), (5, 1, 7246, .small)]))]))]))]),
    .skip 1, .comp 19699, .skip 6,
    .pr (.pock 2 [(12112609, 1, 103617810605, (.pock 2 [(126173, 1, 1191349, (.pock 2 [(31543, 1, 109350, (.pock 2 [(751, 1, 4430, .small)]))]))]))]),
    .skip 11, .comp 431, .skip 2, .comp 613, .skip 1,
    .pr (.pock 2 [(391881307, 1, 501652895759, (.pock 2 [(65313551, 1, 180389808, (.pock 2 [(27793, 1, 13303410, (.pock 2 [(193, 1, 18738, .small)]))]))]))]),
    .pr (.pock 5 [(2, 3, 401678339676, .small), (17, 1, 26856992717, .small), (31, 1, 381493021702, .small), (233, 1, 678789043981, .small)]),
    .skip 1, .comp 761, .skip 11,
    .pr (.pock 2 [(40167833969, 1, 54590636657, (.pock 2 [(11257801, 1, 12989881784, (.pock 17 [(2, 3, 5628900, .small), (5, 2, 9278297, .small), (29, 1, 6102657, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(1409833, 1, 221540805823, (.pock 2 [(3, 3, 889130, .small), (61, 1, 472602, .small)]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_39 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 39).primeFactorsList.length = 39 :=
  checkBlock_spec (p := 10743953594977500407) (n := 39) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 67])
    (es := [
    .pr (.pock 2 [(9749504169671053, 1, 48018375289167334, (.pock 2 [(59290570007, 1, 4100411363110, (.pock 2 [(268237, 1, 11545449548, (.pock 2 [(7451, 1, 212451, (.pock 2 [(149, 1, 1670, .small)]))]))]))]))]),
    .comp 37357, .skip 1, .comp 449, .skip 2, .comp 6473, .skip 3, .comp 237791, .skip 4,
    .pr (.pock 2 [(34882966217459417, 1, 2022055708082014937, (.pock 3 [(2, 3, 17441483108729708, .small), (7, 1, 32128882646086713, .small), (41, 1, 20742414889114345, .small), (277, 1, 17099902831292621, .small), (373, 1, 6835756482187338, .small)]))]),
    .comp 85336387, .skip 4, .comp 8317, .skip 5, .comp 601, .skip 2, .comp 4003, .skip 2, .comp 613,
    .skip 2, .comp 2707,
    .pr (.pock 28 [(2, 6, 5371976797488750240, .small), (3, 2, 3033804443656121596, .small), (5, 1, 689103355425544372, .small), (11, 1, 2963868656193315706, .small), (89, 1, 64726363603369080, .small), (3319, 1, 9290869622764188495, .small)]),
    .skip 2, .comp 239, .skip 10, .comp 369739, .skip 3, .comp 599, .skip 5, .comp 189701, .skip 14,
    .comp 8451764273, .skip 1, .comp 21587, .skip 3,
    .pr (.pock 2 [(68294292431, 1, 6020385041143312864, (.pock 2 [(7, 2, 46015621536, .small), (13, 1, 68045218597, .small), (601, 1, 35025042296, .small)]))]),
    .skip 4, .comp 1229, .skip 5,
    .pr (.pock 2 [(94830828934627, 1, 5266130011099699369, (.pock 2 [(2, 1, 47415414467313, .small), (3, 2, 12081440070332, .small), (17, 1, 71725882015080, .small), (41, 1, 90535537338660, .small), (907, 1, 15160564491534, .small)]))]),
    .skip 9, .comp 1369927393, .skip 2, .comp 2467, .skip 4, .comp 443, .skip 3,
    .pr (.pock 5 [(2, 2, 5371976797488750318, .small), (3, 1, 10029310042584536918, .small), (286363069, 1, 1577007325156065173, (.pock 6 [(2, 2, 143181534, .small), (3, 1, 235974579, .small), (1753, 1, 94831, .small)]))]),
    .skip 1, .comp 773713, .comp 367, .skip 1, .comp 643547,
    .pr (.pock 2 [(447664733124062527, 1, 5235163007955661209, (.pock 2 [(2660205685243, 1, 32237711002528498, (.pock 2 [(4450097, 1, 1398349498533, (.pock 2 [(39733, 1, 4277265, (.pock 2 [(2, 2, 19866, .small), (7, 1, 24211, .small), (11, 1, 30558, .small)]))]))]))]))]),
    .skip 4, .comp 29063, .skip 5, .comp 907, .comp 503, .skip 2, .comp 971, .skip 8, .comp 144223,
    .skip 1, .comp 1321, .skip 8, .comp 823399319, .comp 347, .skip 2, .comp 247544081, .skip 1,
    .pr (.pock 2 [(15733, 1, 362299803423055291, (.pock 3 [(3, 2, 15292, .small), (19, 1, 6500, .small)])), (1706293, 1, 3891133591068048427, (.pock 5 [(3, 3, 41231, .small), (7, 1, 807688, .small), (37, 1, 796126, .small)]))]),
    .skip 12, .comp 32309, .skip 1, .comp 271, .comp 263, .skip 4,
    .pr (.pock 2 [(114643749146117, 1, 7992442165390537249, (.pock 2 [(634779679, 1, 31119578994290, (.pock 2 [(8138201, 1, 180751832, (.pock 2 [(5813, 1, 4236615, (.pock 2 [(1453, 1, 5038, .small)]))]))]))]))]),
    .skip 6, .comp 18691, .skip 4, .comp 160637, .skip 9, .comp 1153, .skip 2, .comp 13421, .skip 1,
    .comp 100811, .comp 1301123, .skip 8,
    .pr (.pock 6 [(2, 1, 5371976797488750423, .small), (3, 1, 10166756329613518172, .small), (13, 1, 1827018322612874170, .small), (269, 1, 1168992640239405671, .small), (197683, 1, 2380914362486232351, (.pock 2 [(701, 1, 33168, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(5, 2, 6125106168795400970, .small), (19751, 1, 6916733527535762394, (.pock 7 [(2, 1, 9875, .small), (5, 3, 18719, .small)])), (33569, 1, 8773912226866179374, (.pock 2 [(1049, 1, 26310, .small)]))]),
    .skip 9, .comp 523, .skip 10, .comp 333757, .skip 3, .comp 5827, .skip 5,
    .pr (.pock 10 [(2, 4, 5371976797488750456, .small), (7, 2, 7521371861866277126, .small), (59, 1, 1974012582686904958, .small), (92431, 1, 1265299482659192532, (.pock 5 [(3, 2, 25192, .small), (5, 1, 66732, .small), (13, 1, 6412, .small)]))]),
    .skip 1, .comp 620197, .skip 2,
    .pr (.pock 2 [(37, 1, 4490399309452060392, .small), (113, 1, 2613208113164652064, .small), (439, 1, 10459573933682917501, .small), (6229, 1, 7422303476289681186, (.pock 2 [(173, 1, 290, .small)]))]),
    .skip 9, .comp 557, .skip 2, .comp 1971349, .skip 8, .comp 2864370889, .skip 2, .comp 949139377,
    .skip 1, .comp 61657, .comp 7013, .skip 1, .comp 223, .skip 3, .comp 233, .skip 4, .comp 313,
    .skip 2, .comp 31883, .skip 2,
    .pr (.pock 2 [(2685988398744375253, 1, 9311426448980500878, (.pock 14 [(2, 2, 1342994199372187626, .small), (3, 1, 1633656176081572213, .small), (11, 1, 1154435656215014586, .small), (71, 1, 1238674874076461889, .small), (300149, 1, 1933211262521064363, (.pock 2 [(75037, 1, 20010, (.pock 2 [(2, 2, 37518, .small), (13, 2, 71582, .small)]))]))]))]),
    .skip 6, .comp 757, .skip 4, .comp 2861, .comp 6911, .skip 5,
    .pr (.pock 2 [(18303018989, 1, 9005153574689646477, (.pock 2 [(12267439, 1, 449468651, (.pock 5 [(3, 1, 6758750, .small), (17, 1, 6851170, .small), (127, 1, 4411277, .small)]))]))]),
    .skip 8, .comp 4057, .skip 10, .comp 327443, .skip 2,
    .pr (.pock 3 [(2, 3, 5371976797488750548, .small), (11, 1, 10216135358359884610, .small), (116715941, 1, 8091550585701041670, (.pock 2 [(530527, 1, 22784430, (.pock 2 [(3049, 1, 258373, .small)]))]))]),
    .skip 9, .comp 2357, .skip 1, .comp 8991713, .comp 419, .skip 4, .comp 236806111, .skip 2,
    .comp 7001, .comp 421, .skip 10, .comp 811, .skip 2,
    .pr (.pock 3 [(2, 4, 5371976797488750584, .small), (341042909, 1, 5343779311571166856, (.pock 2 [(85260727, 1, 22736194, (.pock 3 [(3, 2, 11803908, .small), (31, 1, 4207705, .small), (47, 1, 57658396, .small)]))]))]),
    .skip 3, .comp 3473191, .skip 2, .comp 3583, .skip 1, .comp 616313, .skip 6,
    .pr (.pock 2 [(1120702799159, 1, 2404762028687494432, (.pock 2 [(311, 1, 289990152323, .small), (30403, 1, 1073302069675, (.pock 2 [(563, 1, 3878, .small)]))]))]),
    .skip 4, .comp 349, .skip 3, .comp 2857, .skip 4, .comp 2339,
    .pr (.pock 2 [(820765016419, 1, 1999837551852676343, (.pock 2 [(136794169403, 1, 143308177470, (.pock 2 [(200577961, 1, 18743470781, (.pock 2 [(50651, 1, 176465328, (.pock 2 [(1013, 1, 38606, .small)]))]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(82877854878101, 1, 9983570684536500204, (.pock 2 [(2, 2, 41438927439050, .small), (5, 2, 27893748758452, .small), (155453, 1, 21409772505720, (.pock 2 [(3533, 1, 8240, .small)]))]))]),
    .skip 7,
    .pr (.pock 2 [(9086533532513, 1, 9555111377270505424, (.pock 2 [(283954172891, 1, 7988477038108, (.pock 2 [(275683663, 1, 10811772949, (.pock 2 [(100103, 1, 256002435, (.pock 2 [(50051, 1, 33368, (.pock 2 [(2, 1, 25025, .small), (5, 2, 26409, .small), (7, 1, 10661, .small)]))]))]))]))]))]),
    .skip 6, .comp 487, .skip 2, .comp 10181, .skip 2,
    .pr (.pock 2 [(3888147105691, 1, 5285522875516344472, (.pock 2 [(2579, 1, 920713978832, .small), (6101, 1, 2178650756522, (.pock 2 [(2, 2, 3050, .small), (5, 2, 3503, .small)]))]))]),
    .skip 4, .comp 263, .comp 90803, .skip 5, .comp 271, .skip 2, .comp 34941923, .skip 1, .comp 34721,
    .skip 3,
    .pr (.pock 17 [(2, 3, 5371976797488750660, .small), (3, 1, 8666376989105950990, .small), (5, 1, 5729471483411761640, .small), (23, 1, 9891918669449078227, .small), (2285317, 1, 9536351083480275675, (.pock 3 [(3, 2, 34813, .small), (11, 1, 2150617, .small), (29, 1, 924307, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(12944522403587351, 1, 5315220607348662803, (.pock 2 [(984374327269, 1, 8179005476374004, (.pock 2 [(270730013, 1, 45126890087, (.pock 2 [(7, 1, 185697868, .small), (19, 1, 213743059, .small), (281, 1, 220647793, .small)]))]))]))]),
    .skip 9,
    .pr (.pock 3 [(2, 1, 5371976797488750675, .small), (44983, 1, 3360089648531352916, (.pock 2 [(3, 3, 19341, .small), (7, 2, 40707, .small)])), (46141, 1, 6312621558740879878, (.pock 2 [(769, 1, 853, .small)]))]),
    .skip 2, .comp 1609, .skip 1, .comp 439, .skip 3, .comp 22063, .skip 8, .comp 18913, .skip 1,
    .comp 3617, .skip 9,
    .pr (.pock 2 [(2, 1, 5371976797488750705, .small), (5, 1, 6340162238768492330, .small), (103, 1, 10404820612193899279, .small), (151, 1, 9841968698476295205, .small), (24133, 1, 2800361771319488432, (.pock 2 [(2011, 1, 17727, .small)]))]),
    .skip 8, .comp 223, .skip 4, .comp 10767857, .comp 359, .skip 2, .comp 121081, .skip 2,
    .pr (.pock 2 [(7457163874367, 1, 1426257562588921703, (.pock 2 [(3728581937183, 1, 2485721291456, (.pock 2 [(54914459, 1, 1628438093941, (.pock 2 [(946801, 1, 1565124, (.pock 13 [(2, 4, 473400, .small), (3, 2, 154177, .small), (5, 2, 350932, .small)]))]))]))]))]),
    .skip 4, .comp 191413, .skip 2,
    .pr (.pock 2 [(2164374213331487, 1, 5020554331703867976, (.pock 2 [(433394743, 1, 1436967983113721, (.pock 2 [(6566587, 1, 237908469, (.pock 2 [(2903, 1, 1017399, .small)]))]))]))]),
    .pr (.pock 2 [(43937159428199, 1, 3910056852801611299, (.pock 2 [(1292269394947, 1, 33802524601877, (.pock 2 [(96279943, 1, 835052342701, (.pock 3 [(2, 1, 48139971, .small), (3, 1, 37437942, .small), (11, 2, 45709763, .small), (17, 1, 89553018, .small)]))]))]))]),
    .skip 13,
    .pr (.pock 2 [(128605415180119, 1, 6616440879102227096, (.pock 3 [(2, 1, 64302707590059, .small), (1093, 1, 38532521596110, .small), (7829, 1, 49838382208333, (.pock 2 [(103, 1, 2733, .small)]))]))]),
    .comp 5197, .skip 7,
    .pr (.pock 2 [(2685988398744375379, 1, 5013845010989500708, (.pock 2 [(26431170403499, 1, 427968648992964322, (.pock 2 [(16455941, 1, 24426661201500, (.pock 2 [(2, 2, 8227970, .small), (5, 1, 14324443, .small), (229, 1, 11106391, .small)]))]))]))]),
    .skip 2, .comp 9091, .skip 9, .comp 5381, .skip 7, .comp 2953, .skip 3,
    .pr (.pock 2 [(31849, 1, 3980865363878724221, (.pock 2 [(1327, 1, 12235, .small)])), (952921, 1, 9779912322028248437, (.pock 2 [(2647, 1, 850491, .small)]))]),
    .skip 1, .comp 2087, .skip 5, .comp 7649, .skip 2, .comp 46507159, .skip 3, .comp 311, .skip 5,
    .comp 317, .skip 8, .comp 313, .skip 1, .comp 1217, .skip 8, .comp 9533, .comp 461, .skip 10,
    .comp 27172583, .skip 9,
    .pr (.pock 2 [(6343, 1, 1071737942496844895, (.pock 2 [(151, 1, 107, .small)])), (3597281, 1, 4888572065676192255, (.pock 2 [(22483, 1, 1906154, (.pock 2 [(1249, 1, 9116, .small)]))]))]),
    .skip 1, .comp 821, .skip 5, .comp 14072147, .skip 5,
    .pr (.pock 2 [(1242437518789, 1, 9577833996853751355, (.pock 2 [(23, 1, 984046919727, .small), (67, 1, 367951198217, .small), (907, 1, 17943782491, .small)]))]),
    .skip 5, .comp 1035733, .skip 2, .comp 1627487, .comp 5213848841, .skip 2, .comp 348563, .skip 1,
    .comp 631, .skip 5, .comp 191728811, .skip 3,
    .pr (.pock 2 [(7344838703, 1, 332131627951328240, (.pock 2 [(413887, 1, 5388507257, (.pock 2 [(6271, 1, 402208, (.pock 11 [(3, 1, 5597, .small), (5, 1, 844, .small), (11, 1, 2881, .small)]))]))]))]),
    .skip 4, .comp 822878759,
    .pr (.pock 2 [(43863466007, 1, 4564635435913354725, (.pock 2 [(19, 2, 24594926490, .small), (1153, 1, 37349133681, .small)]))]),
    .skip 7,
    .pr (.pock 2 [(781075215671, 1, 86742484245797740, (.pock 2 [(1661862161, 1, 31382910918, (.pock 3 [(2, 4, 830931080, .small), (5, 1, 1300510913, .small), (7, 1, 811693165, .small), (229, 1, 376551400, .small)]))]))]),
    .skip 3,
    .pr (.pock 3 [(2, 1, 5371976797488750903, .small), (3, 1, 10257952185863488696, .small), (241, 1, 3432397172604882916, .small), (3539509, 1, 7764961180858776901, (.pock 6 [(2, 2, 1769754, .small), (3, 1, 2610174, .small), (7, 1, 3469160, .small), (29, 1, 891076, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(851672182397, 1, 7141212040127356216, (.pock 2 [(7, 1, 310982279824, .small), (89, 1, 663426935570, .small), (1511, 1, 22718095978, .small)]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_40 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 40).primeFactorsList.length = 40 :=
  checkBlock_spec (p := 4281223400059) (n := 40) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 89])
    (es := [
    .pr (.pock 2 [(14110729, 1, 123707226944, (.pock 2 [(587947, 1, 11101929, (.pock 2 [(29, 1, 448381, .small), (31, 1, 84710, .small)]))]))]),
    .skip 1, .comp 2789, .skip 17,
    .pr (.pock 2 [(2928333379, 1, 1083442610037, (.pock 2 [(2131247, 1, 2103134113, (.pock 2 [(81971, 1, 1114403, (.pock 2 [(1171, 1, 40224, .small)]))]))]))]),
    .skip 3, .comp 1783, .skip 4, .comp 1039, .skip 2, .comp 7901, .skip 3, .comp 2053, .skip 2,
    .comp 4286543, .skip 4, .comp 4517, .skip 21, .comp 1521629, .skip 5, .comp 1559, .skip 8,
    .pr (.pock 2 [(2, 2, 2140611700110, .small), (3, 1, 4175365968084, .small), (5, 1, 4204388367251, .small), (13, 1, 350483674130, .small), (5419, 1, 1529796307177, (.pock 3 [(2, 1, 2709, .small), (3, 2, 42, .small), (7, 1, 5333, .small)]))]),
    .skip 4, .comp 3362683, .skip 8,
    .pr (.pock 3 [(2, 3, 2140611700124, .small), (29, 1, 329220934560, .small), (14563, 1, 946109760439, (.pock 2 [(809, 1, 12945, .small)]))]),
    .skip 3, .comp 51899, .skip 2,
    .pr (.pock 2 [(3258160883, 1, 708865009690, (.pock 2 [(1629080441, 1, 1086053628, (.pock 2 [(3132847, 1, 1334761664, (.pock 2 [(174047, 1, 809686, (.pock 2 [(5119, 1, 61548, (.pock 2 [(853, 1, 4794, .small)]))]))]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(2719501, 1, 192099679946, (.pock 3 [(5, 3, 1999419, .small), (7, 2, 881117, .small)]))]),
    .skip 1, .comp 1651553, .skip 3, .comp 130087, .skip 2, .comp 653, .skip 1, .comp 971, .skip 3,
    .pr (.pock 10 [(3, 2, 1010375402349, .small), (13, 2, 2652024392101, .small), (101, 1, 2026333423589, .small), (113, 1, 2405010159343, .small)]),
    .skip 1, .pr (.pock 2 [(1889, 1, 3472092644480, .small), (2447, 1, 2756268791538, .small)]),
    .skip 6, .comp 2281, .skip 2, .comp 283, .skip 1, .comp 803629, .skip 5,
    .pr (.pock 2 [(2140611700169, 1, 1427074466780, (.pock 2 [(4745189, 1, 1155969399351, (.pock 2 [(169471, 1, 1773738, (.pock 3 [(2, 1, 84735, .small), (3, 2, 131271, .small), (5, 1, 76731, .small), (7, 1, 8655, .small)]))]))]))]),
    .comp 449, .skip 2,
    .pr (.pock 2 [(2632978721, 1, 819143623329, (.pock 2 [(16456117, 1, 575130656, (.pock 2 [(1371343, 1, 7964841, (.pock 2 [(3, 1, 165172, .small), (7, 1, 424197, .small), (103, 1, 1093167, .small)]))]))]))]),
    .skip 1, .comp 311, .skip 2, .comp 2383, .comp 433651, .skip 4, .comp 523, .skip 5,
    .pr (.pock 2 [(214061170019, 1, 1373706924113, (.pock 2 [(107030585009, 1, 71353723340, (.pock 2 [(4929559, 1, 63275883018, (.pock 6 [(2, 1, 2464779, .small), (3, 1, 3557742, .small), (17, 1, 2261907, .small), (31, 1, 4120808, .small)]))]))]))]),
    .comp 421, .skip 11, .comp 439, .skip 2, .comp 37501, .skip 4, .comp 3299, .skip 6,
    .pr (.pock 2 [(2528857, 1, 1000352013214, (.pock 2 [(3, 2, 1767283, .small), (11, 1, 2065024, .small), (31, 1, 790424, .small)]))]),
    .skip 5, .comp 2551, .skip 1,
    .pr (.pock 2 [(86882527, 1, 800379564495, (.pock 2 [(117727, 1, 3099210, (.pock 2 [(2803, 1, 22267, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(2270001803, 1, 604169476825, (.pock 2 [(2462041, 1, 1274844723, (.pock 11 [(2, 3, 1231020, .small), (3, 2, 1148496, .small), (5, 1, 938534, .small), (7, 1, 2273434, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(428122340047, 1, 1096461907061, (.pock 2 [(31, 1, 426723875848, .small), (131, 1, 283270488761, .small), (227, 1, 282556486305, .small)]))]),
    .comp 2147237, .skip 2,
    .pr (.pock 2 [(237845744471, 1, 652742727711, (.pock 2 [(31, 1, 45352820549, .small), (131, 1, 151888728567, .small), (227, 1, 15160451018, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(305801671463, 1, 1084482519197, (.pock 2 [(7, 2, 48030157039, .small), (163, 1, 122504490804, .small), (229, 1, 177743260887, .small)]))]),
    .skip 11, .comp 3037, .skip 2,
    .pr (.pock 2 [(66894115633, 1, 1835555179770, (.pock 2 [(19, 1, 66390317914, .small), (47, 1, 58401279411, .small), (353, 1, 34342482930, .small)]))]),
    .skip 3, .comp 59513, .skip 5, .comp 539321, .skip 1, .comp 342847, .comp 21011, .skip 5,
    .pr (.pock 11 [(2, 1, 2140611700275, .small), (3, 3, 3246961117475, .small), (5, 2, 2696224060905, .small), (23, 1, 1567869699570, .small), (107, 1, 2029662951053, .small)]),
    .skip 4, .comp 1723, .comp 2681713, .skip 2, .comp 6359, .skip 14, .comp 6971, .skip 1,
    .pr (.pock 2 [(103, 1, 2875626224772, .small), (65123, 1, 2089858672178, (.pock 2 [(32561, 1, 21708, (.pock 6 [(2, 4, 16280, .small), (5, 1, 5407, .small), (11, 1, 6488, .small)]))]))]),
    .skip 3, .comp 1693, .skip 2, .comp 271, .skip 1, .comp 46199, .skip 5,
    .pr (.pock 2 [(673, 1, 2693185839651, .small), (8807, 1, 1017964590016, (.pock 2 [(7, 1, 6229, .small), (17, 1, 696, .small)]))]),
    .skip 2, .comp 6761, .skip 3, .comp 233, .skip 1,
    .pr (.pock 2 [(88000481, 1, 633768218374, (.pock 3 [(2, 5, 44000240, .small), (5, 1, 37524728, .small), (67, 1, 82901305, .small)]))]),
    .comp 20663, .skip 7, .comp 2039, .skip 5, .comp 857, .skip 2, .comp 227, .skip 14, .comp 193939,
    .comp 277, .skip 1, .comp 1619, .skip 6,
    .pr (.pock 2 [(11984971, 1, 2531214304437, (.pock 2 [(399499, 1, 4164588, (.pock 2 [(6053, 1, 482, (.pock 2 [(89, 1, 2982, .small)]))]))]))]),
    .skip 4, .comp 224467, .comp 31547, .skip 4,
    .pr (.pock 7 [(2, 1, 2140611700379, .small), (1372531, 1, 498966827642, (.pock 2 [(45751, 1, 269783, (.pock 3 [(3, 1, 4071, .small), (5, 3, 19303, .small)]))]))]),
    .skip 3, .comp 234161, .skip 11, .comp 671777, .skip 13,
    .pr (.pock 2 [(23523205499, 1, 89239997021, (.pock 2 [(47, 1, 10928517097, .small), (53, 1, 19259106488, .small), (263, 1, 11237713345, .small)]))]),
    .comp 14897, .skip 7,
    .pr (.pock 2 [(2, 2, 2140611700418, .small), (619, 1, 2969323825007, .small), (1607, 1, 2099332434758, .small)]),
    .skip 17, .comp 115061, .skip 2,
    .pr (.pock 2 [(211, 1, 1831803882443, .small), (683, 1, 3827366610435, .small), (2801, 1, 3127740748378, .small)]),
    .skip 3, .comp 30707, .skip 5, .comp 263, .skip 1,
    .pr (.pock 2 [(89, 1, 916185931592, .small), (137, 1, 1534360716951, .small), (953, 1, 2528496802745, .small)]),
    .skip 6, .comp 57457, .skip 1,
    .pr (.pock 2 [(90627083, 1, 2069534232575, (.pock 2 [(7, 1, 63698523, .small), (13, 1, 58128351, .small), (577, 1, 44245180, .small)]))]),
    .skip 3,
    .pr (.pock 14 [(2, 5, 2140611700464, .small), (3, 8, 3957004810394, .small), (139, 1, 3785827296735, .small)]),
    .skip 1, .comp 66853, .skip 2, .comp 9539, .skip 3, .comp 242629, .skip 2, .comp 76333, .skip 2,
    .pr (.pock 3 [(3, 1, 3796995512028, .small), (7, 2, 2993331507619, .small), (43, 1, 115150793769, .small), (647, 1, 3899646245762, .small)]),
    .skip 1, .comp 526501, .skip 8, .comp 1332823,
    .pr (.pock 2 [(423967459, 1, 123865888233, (.pock 2 [(1333231, 1, 2832061, (.pock 2 [(2339, 1, 154058, .small)]))]))]),
    .skip 2, .comp 37561, .skip 13, .comp 3331, .comp 431, .skip 1,
    .pr (.pock 2 [(6351963503, 1, 1744795715105, (.pock 2 [(92317, 1, 1407704067, (.pock 6 [(2, 2, 46158, .small), (3, 1, 61179, .small), (7, 2, 25414, .small)]))]))]),
    .skip 2, .comp 10429, .skip 6,
    .pr (.pock 2 [(11653583, 1, 499856556187, (.pock 5 [(2, 1, 5826791, .small), (31, 1, 3906624, .small), (101, 1, 8544195, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(2140611700523, 1, 1427074467016, (.pock 2 [(43, 1, 1929677541004, .small), (67, 1, 342734001395, .small), (2293, 1, 1945453822713, .small)]))]),
    .skip 6,
    .pr (.pock 2 [(46424023, 1, 985894346885, (.pock 2 [(7737337, 1, 43476466, (.pock 2 [(3, 3, 3414166, .small), (113, 1, 6971707, .small)]))]))]),
    .skip 4, .comp 193463, .skip 5, .comp 919, .skip 6,
    .pr (.pock 2 [(293878597, 1, 2756512793475, (.pock 2 [(2226353, 1, 279550636, (.pock 3 [(2, 4, 1113176, .small), (347, 1, 1228129, .small)]))]))]),
    .skip 4, .comp 139901, .comp 883, .skip 5, .comp 256561, .skip 7,
    .pr (.pock 2 [(101778799, 1, 116947239317, (.pock 2 [(17327, 1, 39362909, (.pock 2 [(8663, 1, 5776, (.pock 5 [(2, 1, 4331, .small), (61, 1, 4990, .small)]))]))]))]),
    .skip 5, .comp 1301, .skip 3, .comp 90599, .skip 10, .comp 572699, .comp 547, .skip 2, .comp 251,
    .skip 2,
    .pr (.pock 2 [(1667143069, 1, 3368065290555, (.pock 2 [(252139, 1, 1321047118, (.pock 2 [(42023, 1, 116064, (.pock 2 [(21011, 1, 14008, (.pock 2 [(191, 1, 6142, .small)]))]))]))]))]),
    .skip 1, .comp 4129, .skip 5, .comp 2657, .skip 6,
    .pr (.pock 2 [(83, 1, 395384499437, .small), (32917, 1, 535137040262, (.pock 2 [(211, 1, 32681, .small)]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_41 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 41).primeFactorsList.length = 41 :=
  checkBlock_spec (p := 101863005539975622049) (n := 41) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 53])
    (es := [
    .pr (.pock 11 [(2, 5, 50931502769987811024, .small), (4363, 1, 11009004656449895401, .small), (470399, 1, 24304397791571181457, (.pock 2 [(235199, 1, 156800, (.pock 2 [(5113, 1, 139620, (.pock 19 [(2, 3, 2556, .small), (3, 2, 3432, .small)]))]))]))]),
    .skip 1, .comp 4738289, .skip 8, .comp 449, .comp 181787, .skip 2, .comp 14745859, .skip 1,
    .comp 857, .skip 3,
    .pr (.pock 2 [(697909174453, 1, 91409599359800090932, (.pock 2 [(2769480851, 1, 342945907606, (.pock 2 [(2915243, 1, 1803998851, (.pock 2 [(132511, 1, 2222348, (.pock 2 [(631, 1, 44499, .small)]))]))]))]))]),
    .skip 2, .comp 226511, .skip 1, .comp 557, .skip 3,
    .pr (.pock 2 [(2974352110267, 1, 10856462683721689579, (.pock 2 [(495725351711, 1, 1369146209488, (.pock 2 [(812664511, 1, 289425636403, (.pock 2 [(552833, 1, 373308800, (.pock 3 [(2, 7, 276416, .small), (7, 1, 522331, .small)]))]))]))]))]),
    .skip 5, .comp 503, .skip 13, .comp 383611, .skip 3, .comp 519287, .skip 1, .comp 3539, .skip 3,
    .comp 75389, .skip 10, .comp 853, .comp 1783, .skip 1, .comp 859,
    .pr (.pock 2 [(1319434801429699, 1, 7242669185222527833, (.pock 2 [(73301933412761, 1, 512647957012843, (.pock 2 [(3809871799, 1, 15758636487769, (.pock 2 [(466553, 1, 3663478135, (.pock 2 [(2011, 1, 394698, .small)]))]))]))]))]),
    .skip 1, .comp 1516289, .skip 3, .comp 2089, .skip 7,
    .pr (.pock 2 [(72972891750263, 1, 7690579005067859372, (.pock 2 [(179736186577, 1, 17926453898296, (.pock 2 [(3744503887, 1, 106367807742, (.pock 2 [(1604329, 1, 1533159841, (.pock 7 [(2, 3, 802164, .small), (11, 1, 1396914, .small), (59, 1, 797594, .small)]))]))]))]))]),
    .skip 11, .comp 1663, .skip 3, .comp 863, .skip 1, .comp 353, .skip 2,
    .pr (.pock 2 [(12970697471, 1, 4349841179285588575, (.pock 2 [(29, 1, 6821259457, .small), (59, 1, 3701660505, .small), (557, 1, 12671105925, .small)]))]),
    .skip 8, .comp 3943, .comp 10558119931, .skip 8, .comp 30661, .skip 4, .comp 10789, .skip 2,
    .comp 36873553, .skip 2,
    .pr (.pock 2 [(47642458036949, 1, 89352524283033793977, (.pock 2 [(2, 2, 23821229018474, .small), (2099191, 1, 7383304225521, (.pock 2 [(3, 1, 296702, .small), (5, 1, 992650, .small), (167, 1, 1107195, .small)]))]))]),
    .comp 521, .skip 2, .comp 307, .skip 2, .comp 461, .skip 1, .comp 6213607, .skip 2, .comp 10067,
    .skip 11, .comp 727,
    .pr (.pock 2 [(3, 3, 46239678489198688756, .small), (53, 2, 49350600521028262259, .small), (186097, 1, 34023941135814253013, (.pock 2 [(3877, 1, 17104, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(25465751384993905597, 1, 6790867035998374826, (.pock 2 [(2, 2, 12732875692496952798, .small), (4721, 1, 15585940359383819910, .small), (1005989, 1, 12612825148370141462, (.pock 2 [(5351, 1, 722569, (.pock 2 [(107, 1, 5309, .small)]))]))]))]),
    .comp 2547833, .skip 4, .comp 62477, .skip 2, .comp 3086700593, .skip 5, .comp 251, .skip 3,
    .pr (.pock 2 [(49018209743, 1, 70006780801426298016, (.pock 2 [(277, 1, 29968492428, .small), (5711, 1, 21229931723, (.pock 2 [(571, 1, 642, .small)]))]))]),
    .skip 2, .comp 1843003, .skip 11, .comp 263, .skip 5, .comp 401, .skip 1, .comp 563, .skip 2,
    .comp 971, .skip 6, .comp 80039, .skip 2, .comp 2143, .skip 5, .comp 9851, .skip 22,
    .pr (.pock 2 [(69443322037, 1, 19812782563581658802, (.pock 2 [(11, 1, 28108365100, .small), (149, 1, 16583663135, .small), (331, 1, 65621387535, .small)]))]),
    .comp 15287, .skip 1,
    .pr (.pock 2 [(22518895006147, 1, 95623193698152551185, (.pock 2 [(48742196983, 1, 7568755224893, (.pock 2 [(153277349, 1, 26806383503, (.pock 2 [(5474191, 1, 88899970, (.pock 2 [(182473, 1, 1934355, (.pock 2 [(7603, 1, 56136, (.pock 2 [(181, 1, 255, .small)]))]))]))]))]))]))]),
    .skip 3, .comp 2327466181, .skip 2, .comp 2010061, .skip 1, .comp 3061, .skip 3, .comp 601, .skip 5,
    .pr (.pock 2 [(24253096557137053, 1, 7747797489016147579, (.pock 2 [(1077229997, 1, 17520182827750006, (.pock 2 [(109, 1, 814027551, .small), (601, 1, 433543982, .small)]))]))]),
    .skip 4, .comp 1279, .skip 2, .comp 631, .skip 2, .comp 31081019, .skip 2,
    .pr (.pock 2 [(2, 2, 50931502769987811314, .small), (7, 1, 54960120932766155310, .small), (540674119, 1, 37730190295134983079, (.pock 3 [(3, 2, 390690415, .small), (37, 1, 127659913, .small), (83, 1, 116879403, .small)]))]),
    .skip 5, .comp 1427, .skip 5, .comp 383, .skip 2, .comp 1567637, .comp 4919, .skip 4, .comp 2549,
    .comp 2729, .skip 11,
    .pr (.pock 2 [(204592491379, 1, 54732588783874764476, (.pock 2 [(3, 2, 195271333706, .small), (11, 1, 149981759585, .small), (17, 1, 163014499757, .small), (19, 1, 150545574282, .small), (37, 1, 148670647213, .small)]))]),
    .skip 14, .comp 2551, .skip 1, .comp 395761169, .skip 2, .comp 293, .skip 12,
    .pr (.pock 2 [(5351, 1, 79106096520423593776, (.pock 2 [(107, 1, 5309, .small)])), (2539267, 1, 3946963572872714543, (.pock 2 [(4363, 1, 482327, .small)]))]),
    .skip 2, .comp 98953, .skip 1, .comp 3613, .skip 3,
    .pr (.pock 6 [(2, 2, 50931502769987811390, .small), (3, 1, 100358865452264318311, .small), (5, 1, 28934934717362033277, .small), (5387, 1, 57744317668417906598, (.pock 2 [(2693, 1, 1796, .small)])), (50723, 1, 23146295704714913163, (.pock 2 [(3623, 1, 7573, .small)]))]),
    .skip 7, .comp 257, .comp 3547, .skip 10,
    .pr (.pock 2 [(5, 1, 5252438336067448866, .small), (113, 1, 35201931217663614283, .small), (389, 1, 7964898455457362399, .small), (52901, 1, 39700515092295782962, (.pock 2 [(23, 2, 21308, .small)]))]),
    .comp 1824719873, .skip 2, .comp 39901, .skip 5, .comp 2328895301, .skip 2,
    .pr (.pock 6 [(2, 1, 50931502769987811423, .small), (3, 2, 20324893998870203059, .small), (547, 1, 38257565615647363683, .small), (1061251, 1, 21667811384155083538, (.pock 2 [(3, 1, 541507, .small), (5, 4, 76135, .small)]))]),
    .skip 2, .comp 9433, .skip 1, .comp 1447, .skip 5, .comp 9227, .comp 158563, .skip 5,
    .comp 18119887, .skip 2, .comp 5740181, .skip 8,
    .pr (.pock 2 [(585419572068825419, 1, 16009640211802597666, (.pock 2 [(15405778212337511, 1, 88867585225955097, (.pock 2 [(949083413, 1, 11980905375965709, (.pock 2 [(196579, 1, 827073733, (.pock 3 [(3, 2, 170086, .small), (67, 1, 168394, .small)]))]))]))]))]),
    .skip 2, .comp 12646057, .skip 2,
    .pr (.pock 2 [(3, 7, 31912524511375365770, .small), (41, 1, 40165560626312253116, .small), (541193, 1, 28331156763141434657, (.pock 2 [(1109, 1, 126488, .small)]))]),
    .skip 5, .comp 5039, .skip 2,
    .pr (.pock 2 [(2001080574021209, 1, 57859858074500077812, (.pock 2 [(13967003839, 1, 881762529096640, (.pock 2 [(577483, 1, 6073811881, (.pock 2 [(883, 1, 282761, .small)]))]))]))]),
    .skip 4, .comp 1973, .comp 1697, .skip 1, .comp 409, .skip 6, .comp 26921, .skip 2, .comp 52163,
    .skip 1,
    .pr (.pock 2 [(1129671925493, 1, 99084581875197382241, (.pock 2 [(59, 1, 663599140086, .small), (349, 1, 549382814210, .small), (449, 1, 815092097950, .small)]))]),
    .skip 2, .comp 263, .skip 2, .comp 1801, .comp 12375683, .skip 2, .comp 769, .skip 2, .comp 317,
    .skip 1, .comp 883, .skip 5, .comp 183379057, .skip 18,
    .pr (.pock 5 [(2, 4, 50931502769987811528, .small), (3, 1, 43373412380995862535, .small), (9829, 1, 86788419107066961021, (.pock 2 [(2, 2, 4914, .small), (3, 3, 9579, .small)])), (52433, 1, 56720768988117648342, (.pock 3 [(2, 4, 26216, .small), (29, 1, 23355, .small)]))]),
    .skip 10, .comp 1399, .comp 172014487, .skip 2, .comp 701, .skip 1,
    .pr (.pock 2 [(1251234560127449, 1, 39815071693580546856, (.pock 2 [(13, 1, 978940016627481, .small), (79, 1, 588749771547274, .small), (151, 1, 1132149222133938, .small), (727, 1, 1101329775924582, .small)]))]),
    .skip 5, .comp 3347, .skip 6, .comp 16759, .skip 1, .comp 632209577, .skip 2, .comp 503, .skip 2,
    .pr (.pock 2 [(44742111461, 1, 68020618303663781517, (.pock 2 [(2, 2, 22371055730, .small), (5, 1, 25022683763, .small), (43, 1, 38937956905, .small), (709, 1, 23379707101, .small)]))]),
    .skip 11, .comp 33119, .skip 12, .comp 4969, .skip 2, .comp 5408962763, .skip 1, .comp 7447333,
    .skip 3, .comp 211, .skip 4, .comp 1669, .skip 2,
    .pr (.pock 2 [(67464662925053, 1, 8684459957305460745, (.pock 2 [(16866165731263, 1, 58469374535046, (.pock 2 [(5021, 1, 10875740527672, .small), (7523, 1, 12419851775838, (.pock 2 [(3761, 1, 2508, .small)]))]))]))]),
    .skip 12, .comp 43577, .skip 4, .comp 1429, .skip 2, .comp 227, .skip 5, .comp 401, .skip 8,
    .pr (.pock 2 [(47, 1, 33104604338219659185, .small), (491, 1, 50505834335640113558, .small), (1223, 1, 12809722124972972237, .small), (3607, 1, 96020789857242586658, .small)]),
    .skip 6, .comp 1423, .skip 2, .comp 12653, .skip 4, .comp 523, .skip 3,
    .pr (.pock 2 [(3, 1, 81067215612152599347, .small), (3572342701, 1, 23144986318649166206, (.pock 2 [(65789, 1, 3185481843, (.pock 2 [(16447, 1, 4386, (.pock 2 [(2741, 1, 12270, .small)]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(3931, 1, 28025717944171121260, .small), (3489047, 1, 1998324920634915108, (.pock 2 [(11, 1, 436602, .small), (17, 1, 2250545, .small), (19, 1, 1337472, .small)]))]),
    .skip 2, .comp 457, .skip 2, .comp 367, .skip 3, .comp 13375403, .skip 2, .comp 3947, .skip 4,
    .comp 301949, .skip 6, .comp 8209, .skip 2, .comp 572717603, .skip 14, .comp 30853, .skip 2,
    .comp 251, .skip 7, .comp 569, .skip 6, .comp 2053, .skip 2, .comp 22477960147, .skip 4, .comp 797,
    .skip 3, .comp 4374553, .skip 1, .comp 2720540689, .skip 2, .comp 2980829, .skip 5, .comp 1337459,
    .comp 378783841, .skip 5, .comp 17827, .skip 7, .comp 7233487, .skip 6,
    .pr (.pock 2 [(59, 1, 70108579073666885271, .small), (10657, 1, 81571846685607214019, (.pock 7 [(2, 5, 5328, .small), (3, 2, 8432, .small)])), (43627, 1, 6929523504405381646, (.pock 2 [(661, 1, 34091, .small)]))]),
    .skip 1, .comp 2406919, .skip 6, .comp 787, .skip 4, .comp 271, .skip 2,
    .pr (.pock 3 [(2, 3, 50931502769987811788, .small), (23, 1, 85283335530186665267, .small), (31, 1, 100546931121606738854, .small), (103, 1, 95131877922202419880, .small), (60763, 1, 25748060897279557503, (.pock 2 [(13, 1, 57050, .small), (19, 1, 18681, .small)]))]),
    .comp 4622478967, .skip 1, .comp 232513, .skip 2, .comp 1747,
    .pr (.pock 3 [(2, 1, 50931502769987811795, .small), (3, 1, 91081402249759636034, .small), (17, 1, 3104429039191057617, .small), (109008413, 1, 73839469784733779582, (.pock 2 [(36877, 1, 66543190, (.pock 2 [(439, 1, 465, .small)]))]))]),
    .skip 8, .comp 1307, .skip 5, .comp 1201603891, .skip 2, .comp 115523, .skip 10, .comp 333367,
    .skip 5,
    .pr (.pock 2 [(10311343891, 1, 25251503879311543695, (.pock 2 [(488921, 1, 1294951433, (.pock 2 [(719, 1, 112395, .small)]))]))]),
    .skip 2, .comp 27799, .skip 6, .comp 241, .skip 2, .comp 1342051, .skip 2,
    .pr (.pock 5 [(2, 2, 50931502769987811846, .small), (3, 2, 72347995972783120269, .small), (7, 1, 41014874305550480694, .small), (17, 1, 42591851920457453347, .small), (4804337, 1, 56111740715534708632, (.pock 3 [(2, 4, 2402168, .small), (17, 2, 331319, .small)]))]),
    .skip 13,
    .pr (.pock 2 [(19147181492476621, 1, 58837598840971398022, (.pock 2 [(1077229997, 1, 18286592201612969, (.pock 2 [(109, 1, 814027551, .small), (601, 1, 433543982, .small)]))]))]),
    .skip 3,
    .pr (.pock 2 [(14261971897, 1, 20457176676280192703, (.pock 2 [(676051, 1, 2555681152, (.pock 2 [(4507, 1, 199396, .small)]))]))]),
    .skip 1, .comp 759029, .skip 8, .comp 364173307, .comp 254623, .skip 2, .comp 377963, .skip 1,
    .pr (.pock 2 [(15991509575309, 1, 38190388887431284699, (.pock 2 [(3997877393827, 1, 1066100638354, (.pock 2 [(10673473, 1, 2578992141813, (.pock 5 [(2, 6, 5336736, .small), (3, 1, 2229531, .small), (23, 1, 7566610, .small)]))]))]))]),
    .skip 3, .comp 409, .skip 4, .comp 6073, .skip 2, .comp 739, .comp 42491, .skip 4, .comp 76389479,
    .skip 3,
    .pr (.pock 2 [(109211, 1, 624979792254497932, (.pock 3 [(5, 1, 72625, .small), (67, 1, 30255, .small)])), (38531347, 1, 83092467696667977061, (.pock 2 [(131059, 1, 16928137, (.pock 2 [(809, 1, 25271, .small)]))]))]),
    .skip 2, .comp 5087, .skip 1,
    .pr (.pock 3 [(2, 3, 50931502769987811908, .small), (37, 1, 82254862930064581791, .small), (811, 1, 48632067219254747852, .small), (123209, 1, 99386522875646494962, (.pock 2 [(15401, 1, 109197, (.pock 6 [(2, 3, 7700, .small), (5, 2, 7536, .small)]))]))]),
    .skip 11, .comp 47460851, .comp 29191, .skip 2, .comp 724309, .skip 4, .comp 653, .skip 5,
    .comp 17791, .comp 4139, .skip 4, .comp 1032172157, .skip 6, .comp 829, .skip 1, .comp 262333087,
    .comp 22277, .skip 1, .comp 2237, .skip 20, .comp 104309, .skip 6, .comp 4093, .skip 2, .comp 1181,
    .skip 1, .comp 1185329, .skip 6, .comp 389, .skip 7, .comp 61631, .skip 3,
    .pr (.pock 3 [(2, 1, 50931502769987812005, .small), (5, 1, 80115920903439311704, .small), (11, 1, 12694062416705931931, .small), (31, 1, 10018655148139177095, .small), (3856613, 1, 32699731596012649319, (.pock 2 [(964153, 1, 3342398, (.pock 2 [(1913, 1, 567081, .small)]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_42 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 42).primeFactorsList.length = 42 :=
  checkBlock_spec (p := 11751030521353) (n := 42) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 19])
    (es := [
    .pr (.pock 2 [(4411047493, 1, 737291628950, (.pock 2 [(122529097, 1, 953739999, (.pock 5 [(2, 3, 61264548, .small), (3, 2, 72783517, .small), (23, 2, 68015924, .small)]))]))]),
    .skip 1, .comp 79601, .skip 5, .comp 211, .skip 15,
    .pr (.pock 2 [(1030792151, 1, 4873437964007, (.pock 2 [(896341, 1, 604754032, (.pock 2 [(14939, 1, 573664, (.pock 2 [(2, 1, 7469, .small), (7, 1, 1327, .small), (11, 1, 175, .small)]))]))]))]),
    .skip 2, .comp 1451, .skip 1,
    .pr (.pock 2 [(5, 1, 11089785338574, .small), (79, 1, 2366273622398, .small), (11423, 1, 9867603651904, (.pock 2 [(5711, 1, 3808, (.pock 2 [(571, 1, 642, .small)]))]))]),
    .comp 985213, .skip 7, .comp 677827, .skip 3, .comp 1021, .skip 1, .comp 5197, .skip 5, .comp 1381,
    .skip 2, .comp 5711, .skip 5, .comp 1303,
    .pr (.pock 2 [(24619181, 1, 8849507031218, (.pock 2 [(13831, 1, 10015986, (.pock 2 [(461, 1, 4910, .small)]))]))]),
    .skip 2, .comp 286721, .skip 5, .comp 5581, .skip 2, .comp 1229, .skip 4, .comp 563,
    .pr (.pock 2 [(61199459, 1, 10502508650194, (.pock 2 [(1330423, 1, 2620102, (.pock 2 [(221737, 1, 485710, (.pock 2 [(9239, 1, 16459, (.pock 2 [(149, 1, 8043, .small)]))]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(1999, 1, 3216778642422, .small), (16061, 1, 5304981937911, (.pock 12 [(2, 2, 8030, .small), (5, 1, 7846, .small), (11, 1, 13647, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(5875515260759, 1, 3917010173840, (.pock 7 [(2, 1, 2937757630379, .small), (11, 1, 39484414604, .small), (13, 1, 4298934995261, .small), (9613, 1, 1426856039630, (.pock 2 [(2, 2, 4806, .small), (3, 3, 2175, .small)]))]))]),
    .pr (.pock 13 [(2, 4, 5875515260760, .small), (3, 1, 9492064298854, .small), (181957, 1, 9344450864551, (.pock 5 [(2, 2, 90978, .small), (3, 1, 103290, .small), (59, 1, 86694, .small)]))]),
    .skip 10, .comp 44129, .skip 6, .comp 477809, .skip 1, .comp 619,
    .pr (.pock 2 [(37726679, 1, 1822890101633, (.pock 2 [(1714849, 1, 1863405, (.pock 2 [(17863, 1, 1458544, (.pock 2 [(229, 1, 13359, .small)]))]))]))]),
    .skip 1, .comp 121421, .skip 5, .comp 2011, .skip 8, .comp 2281,
    .pr (.pock 2 [(1958505086933, 1, 2051767233930, (.pock 2 [(21288098771, 1, 23340481390, (.pock 2 [(5, 1, 10406475112, .small), (229, 1, 6015194210, .small), (271, 1, 13080415439, .small)]))]))]),
    .skip 1, .comp 4987, .skip 6,
    .pr (.pock 5 [(2, 4, 5875515260808, .small), (3, 1, 6221097889781, .small), (67, 1, 7061925582826, .small), (2551, 1, 6062293923931, .small)]),
    .skip 1, .comp 14071, .comp 2410949, .skip 1,
    .pr (.pock 2 [(215638979, 1, 7414044766352, (.pock 2 [(107819489, 1, 71879660, (.pock 2 [(15527, 1, 100732800, (.pock 2 [(1109, 1, 11482, .small)]))]))]))]),
    .skip 11,
    .pr (.pock 2 [(33574372919, 1, 11158795233794, (.pock 2 [(16787186459, 1, 11191457640, (.pock 2 [(2808161, 1, 11652268867, (.pock 2 [(17551, 1, 569660, (.pock 3 [(3, 3, 7761, .small), (5, 2, 15663, .small)]))]))]))]))]),
    .skip 5, .comp 829, .skip 6, .comp 295973, .skip 7,
    .pr (.pock 2 [(356567257, 1, 7972460852230, (.pock 2 [(4952323, 1, 71921656, (.pock 2 [(275129, 1, 3019288, (.pock 2 [(17, 3, 207812, .small)]))]))]))]),
    .skip 3,
    .pr (.pock 2 [(2, 2, 5875515260850, .small), (5, 2, 4648078350578, .small), (31, 1, 11010732916257, .small), (1621, 1, 2369228454699, .small)]),
    .skip 7,
    .pr (.pock 2 [(4126777, 1, 4014887370475, (.pock 5 [(2, 3, 2063388, .small), (3, 1, 4107046, .small), (107, 1, 4681, .small)]))]),
    .skip 5,
    .pr (.pock 2 [(91804925951, 1, 1128184040115, (.pock 2 [(1836098519, 1, 41781295067, (.pock 2 [(52153, 1, 833678647, (.pock 5 [(2, 3, 26076, .small), (41, 1, 30430, .small)]))]))]))]),
    .skip 6,
    .pr (.pock 2 [(53, 1, 5546172922166, .small), (167, 1, 10815396212875, .small), (2083, 1, 9760818809556, .small)]),
    .skip 11,
    .pr (.pock 2 [(72537225443, 1, 1133791857433, (.pock 2 [(299740601, 1, 40015687538, (.pock 3 [(2, 3, 149870300, .small), (5, 2, 26013760, .small), (17, 1, 274789394, .small), (23, 1, 128038739, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(2, 2, 5875515260886, .small), (3, 1, 6051552452665, .small), (17, 1, 1210717174477, .small), (44293, 1, 1348132859686, (.pock 2 [(3691, 1, 18907, .small)]))]),
    .skip 2, .comp 33587, .skip 10,
    .pr (.pock 6 [(2, 3, 5875515260900, .small), (5, 2, 1914033483297, .small), (95789, 1, 1855772775179, (.pock 2 [(311, 1, 92236, .small)]))]),
    .comp 3076807, .skip 2, .comp 971, .skip 4, .comp 607067,
    .pr (.pock 2 [(356740453, 1, 6249932460141, (.pock 2 [(9909457, 1, 309175058, (.pock 2 [(206447, 1, 8658344, (.pock 2 [(947, 1, 103248, .small)]))]))]))]),
    .skip 2, .comp 337, .skip 7,
    .pr (.pock 2 [(5875515260921, 1, 3917010173948, (.pock 2 [(8640463619, 1, 3137799980371, (.pock 2 [(4320231809, 1, 2880154540, (.pock 3 [(2, 7, 2160115904, .small), (683, 1, 323791104, .small)]))]))]))]),
    .skip 2, .comp 715019, .skip 5,
    .pr (.pock 2 [(21728173, 1, 7175359222952, (.pock 2 [(2, 2, 10864086, .small), (19, 1, 18012261, .small), (157, 1, 11025234, .small)]))]),
    .comp 587, .skip 4,
    .pr (.pock 2 [(734439407617, 1, 6739875413995, (.pock 5 [(2, 32, 367219703808, .small)]))]),
    .skip 6, .comp 4296401, .skip 11, .comp 881, .skip 7, .comp 997,
    .pr (.pock 2 [(69480101, 1, 10542330408046, (.pock 2 [(14783, 1, 64787569, (.pock 2 [(389, 1, 1070, .small)]))]))]),
    .skip 4, .comp 569,
    .pr (.pock 2 [(64150183, 1, 10116088546526, (.pock 2 [(3, 2, 20156, .small), (1061, 1, 58649980, .small)]))]),
    .skip 2, .comp 257, .skip 10,
    .pr (.pock 2 [(734439407623, 1, 10282667220765, (.pock 2 [(42844441, 1, 649051129490, (.pock 7 [(2, 3, 21422220, .small), (5, 1, 7142836, .small), (557, 1, 4552889, .small)]))]))]),
    .skip 14,
    .pr (.pock 2 [(1153, 1, 5065910649078, .small), (7963, 1, 2631134442982, (.pock 2 [(1327, 1, 632, .small)]))]),
    .skip 15, .comp 601, .skip 5, .comp 22343, .skip 7, .comp 622483, .skip 3, .comp 3821, .skip 1,
    .comp 61343, .skip 3,
    .pr (.pock 2 [(17, 1, 10812887444300, .small), (347, 1, 11628700663864, .small), (3719, 1, 9983595809731, .small)]),
    .skip 1,
    .pr (.pock 2 [(113829073, 1, 7011300329370, (.pock 2 [(338777, 1, 51202391, (.pock 2 [(17, 1, 158422, .small), (47, 1, 30661, .small)]))]))]),
    .skip 2, .comp 109391, .skip 3,
    .pr (.pock 2 [(1501921079, 1, 577807056999, (.pock 2 [(52103, 1, 1013099249, (.pock 2 [(239, 1, 33834, .small)]))]))]),
    .skip 4,
    .pr (.pock 2 [(87559651, 1, 2482100455011, (.pock 2 [(3, 3, 2703124, .small), (5, 2, 86068362, .small), (79, 1, 43218830, .small)]))]),
    .pr (.pock 6 [(2, 2, 5875515261054, .small), (3, 2, 5036423287262, .small), (246787, 1, 3428783661315, (.pock 2 [(41131, 1, 231118, (.pock 2 [(457, 1, 21698, .small)]))]))]),
    .skip 13, .comp 499, .comp 409, .skip 5,
    .pr (.pock 2 [(5, 2, 7148891288358, .small), (59, 1, 11620650558778, .small), (113, 1, 542372727159, .small), (283, 1, 6790160836773, .small)]),
    .skip 2, .comp 5023, .skip 5, .comp 3137, .skip 1, .comp 1033, .skip 9,
    .pr (.pock 5 [(2, 4, 5875515261096, .small), (1201, 1, 5902581175739, .small), (1223, 1, 4547734981013, .small)]),
    .skip 2, .comp 55633, .skip 5, .comp 863, .skip 4, .comp 183191, .skip 3, .comp 2351, .skip 1,
    .comp 1291, .skip 2, .comp 2199833, .skip 5, .comp 2704157, .skip 9, .comp 1163, .skip 4, .comp 443,
    .skip 12,
    .pr (.pock 2 [(70952617, 1, 637449713300, (.pock 2 [(140779, 1, 68008852, (.pock 3 [(3, 4, 50992, .small), (11, 1, 23074, .small)]))]))]),
    .skip 1, .comp 1409, .comp 1061, .skip 1, .comp 401, .skip 2, .comp 1129, .skip 6,
    .pr (.pock 5 [(2, 5, 5875515261168, .small), (7, 1, 10736499752351, .small), (83, 1, 8686559451094, .small), (233, 1, 2707414940222, .small)]),
    .skip 4,
    .pr (.pock 2 [(5875515261173, 1, 3917010174116, (.pock 2 [(759895921, 1, 850616217401, (.pock 13 [(2, 4, 379947960, .small), (3, 2, 514282476, .small), (7, 3, 216657423, .small)]))]))]),
    .comp 311, .skip 4, .comp 6499453, .skip 6, .comp 1019, .skip 1, .comp 41519,
    .pr (.pock 2 [(5621927, 1, 9478898248053, (.pock 2 [(28979, 1, 5391123, (.pock 2 [(14489, 1, 9660, (.pock 2 [(1811, 1, 3466, .small)]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(189532750361, 1, 3389189773424, (.pock 3 [(2, 3, 94766375180, .small), (97, 1, 80269994723, .small), (1301, 1, 118568434611, .small)]))]),
    .skip 2, .comp 2459, .comp 5669, .skip 20, .comp 283, .skip 7, .comp 2092319, .skip 3, .comp 2053,
    .skip 1, .comp 257,
    .pr (.pock 3 [(7, 2, 8111000566026, .small), (11, 1, 8866692756954, .small), (37, 1, 10858650888827, .small), (1663, 1, 3170103218582, .small)])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_43 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 43).primeFactorsList.length = 43 :=
  checkBlock_spec (p := 2697588049880515294357) (n := 43) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 29, 47])
    (es := [
    .pr (.pock 2 [(967, 1, 465437161015299994702, .small), (63084971, 1, 2297870516809233428054, (.pock 2 [(5, 1, 355810, .small), (13, 1, 16265304, .small), (179, 1, 50897085, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(471606302426663513, 1, 11314066022430161736, (.pock 2 [(134898827925247, 1, 9004975589970904, (.pock 2 [(291988805033, 1, 101886455673824, (.pock 2 [(36498600629, 1, 14885703786, (.pock 2 [(690059, 1, 21202800499, (.pock 2 [(3557, 1, 545407, .small)]))]))]))]))]))]),
    .skip 3, .comp 4919, .skip 8, .comp 2851, .skip 7, .comp 67079, .skip 2, .comp 63031, .skip 5,
    .comp 853, .comp 233, .skip 2,
    .pr (.pock 2 [(179, 1, 1839300966225220865564, .small), (439, 1, 1918256695743163909212, .small), (2836081, 1, 1591187361658109028458, (.pock 7 [(2, 4, 1418040, .small), (3, 3, 308061, .small), (5, 1, 2351996, .small)]))]),
    .skip 16,
    .pr (.pock 2 [(1245024749209, 1, 722313064020505204127, (.pock 7 [(2, 3, 622512374604, .small), (71, 1, 475974676435, .small), (79, 1, 849337723234, .small), (157, 1, 890151469202, .small)]))]),
    .skip 2, .comp 1543, .comp 3319, .skip 5, .comp 10939, .skip 4, .comp 941, .skip 6, .comp 601,
    .skip 5,
    .pr (.pock 2 [(1013726497759, 1, 244029667516424389836, (.pock 2 [(3, 1, 920811847550, .small), (13, 1, 597491810926, .small), (149, 1, 50462259851, .small), (331, 1, 868564041873, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(20255844781577, 1, 1877468618832231612926, (.pock 2 [(2531980597697, 1, 12471245610618, (.pock 2 [(3596563349, 1, 1931812672031, (.pock 2 [(7, 2, 410883052, .small), (1279, 1, 257580079, .small)]))]))]))]),
    .skip 6,
    .pr (.pock 2 [(1037724145631, 1, 80863414751028660866, (.pock 2 [(182376827, 1, 34529770690, (.pock 2 [(15277, 1, 176119294, (.pock 6 [(2, 2, 7638, .small), (3, 1, 5362, .small), (19, 1, 8071, .small)]))]))]))]),
    .skip 2, .comp 19922492599, .skip 4, .comp 277, .skip 3, .comp 431, .skip 2, .comp 498551, .skip 5,
    .pr (.pock 2 [(740688646315352909, 1, 1322235548889902113917, (.pock 2 [(34325994631, 1, 683953254147962286, (.pock 2 [(1144199821, 1, 8757968965, (.pock 2 [(229759, 1, 279730944, (.pock 6 [(2, 1, 114879, .small), (3, 1, 154480, .small), (149, 1, 183732, .small)]))]))]))]))]),
    .skip 1, .comp 1192561, .skip 12, .comp 17807, .skip 5, .comp 4703, .skip 2, .comp 256877, .skip 1,
    .comp 227, .skip 2,
    .pr (.pock 2 [(3025165018773371, 1, 793461248755932986909, (.pock 3 [(5, 1, 755021402236450, .small), (11, 1, 204917216523986, .small), (67, 1, 271220361343523, .small), (107, 1, 2899672155274960, .small), (173, 1, 1040473002894154, .small)]))]),
    .skip 5, .comp 2063, .comp 3461, .skip 4, .comp 25831664933, .skip 2, .comp 599, .comp 4621679,
    .skip 1, .comp 353, .skip 3, .comp 67307, .skip 5, .comp 1627, .skip 1, .comp 393571, .skip 2,
    .pr (.pock 2 [(883455341443, 1, 678255484901271527310, (.pock 2 [(12111751, 1, 679442612181, (.pock 5 [(3, 2, 11201147, .small), (5, 3, 11125782, .small), (7, 1, 1077034, .small)]))]))]),
    .skip 2, .comp 254491, .skip 3, .comp 3347, .skip 1, .comp 283, .skip 5,
    .pr (.pock 2 [(304737850649, 1, 1221515315867092373703, (.pock 2 [(494704303, 1, 7396449361, (.pock 2 [(186119, 1, 107638035, (.pock 2 [(93059, 1, 62040, (.pock 2 [(7, 1, 21157, .small), (17, 2, 846, .small)]))]))]))]))]),
    .skip 6, .comp 944367509, .skip 1, .comp 8243, .comp 20483, .skip 22, .comp 21548563, .skip 3,
    .comp 5189323921, .skip 2, .comp 3532597, .skip 1, .comp 27467807, .skip 9,
    .pr (.pock 2 [(143086376513, 1, 1037062780724519983630, (.pock 2 [(10025671, 1, 47795772136, (.pock 2 [(334189, 1, 5781336, (.pock 2 [(9283, 1, 23002, (.pock 2 [(3, 1, 7136, .small), (7, 1, 668, .small), (13, 1, 1880, .small)]))]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(1493517349637479, 1, 864190972465656653210, (.pock 2 [(19000042613, 1, 271785629774238, (.pock 2 [(4750010653, 1, 16466703598, (.pock 2 [(110909, 1, 451296887, (.pock 2 [(2, 2, 55454, .small), (7, 1, 3770, .small), (17, 1, 11870, .small)]))]))]))]))]),
    .skip 2, .comp 57283, .skip 10,
    .pr (.pock 2 [(269758804988051529487, 1, 2035716495119997856931, (.pock 2 [(245530360112837, 1, 255059432256315642652, (.pock 2 [(7129, 1, 132274043802460, (.pock 7 [(2, 3, 3564, .small), (3, 4, 416, .small)])), (75941, 1, 41301947183059, (.pock 2 [(3797, 1, 51014, .small)]))]))]))]),
    .skip 3, .comp 349759, .skip 1, .comp 27011, .skip 2, .comp 233, .skip 8, .comp 179453, .skip 2,
    .comp 4643, .skip 6, .comp 4761397, .skip 1,
    .pr (.pock 2 [(2, 1, 1348794024940257647465, .small), (5, 1, 1233386007467909679399, .small), (2377, 1, 931107484733258645247, .small), (3216667, 1, 456458517743493216472, (.pock 2 [(536111, 1, 1480688, (.pock 2 [(53611, 1, 27251, (.pock 2 [(1787, 1, 735, .small)]))]))]))]),
    .comp 92867, .skip 2, .comp 1253301311, .skip 4,
    .pr (.pock 2 [(55201523489410561, 1, 2601095936409765471346, (.pock 2 [(67174751131, 1, 46293183964149122, (.pock 2 [(2239158371, 1, 5164744125, (.pock 2 [(5, 1, 115264830, .small), (11113, 1, 363590431, (.pock 2 [(463, 1, 6824, .small)]))]))]))]))]),
    .skip 3, .comp 827, .skip 7,
    .pr (.pock 2 [(613646053203028957, 1, 1719055881630687585939, (.pock 2 [(4171426489, 1, 165396765322044133, (.pock 29 [(2, 3, 2085713244, .small), (3, 2, 2298833090, .small), (4783, 1, 33582844, .small)]))]))]),
    .skip 3, .comp 3221, .skip 8, .comp 242873, .skip 8,
    .pr (.pock 2 [(462968800993, 1, 483663836279864426512, (.pock 7 [(2, 5, 231484400496, .small), (3, 2, 65488461208, .small), (23, 1, 37124388993, .small), (359, 1, 220104571861, .small)]))]),
    .skip 7,
    .pr (.pock 3 [(2, 3, 1348794024940257647516, .small), (41, 1, 1044296360201883558400, .small), (131, 1, 1650290786021630373216, .small), (3119411, 1, 736227012898388202747, (.pock 2 [(44563, 1, 185800, (.pock 2 [(1061, 1, 41592, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(3003995601203246431, 1, 708794722683656842187, (.pock 2 [(9103016973343171, 1, 1606956642177762855, (.pock 2 [(5, 1, 511533267236373, .small), (53, 1, 7100814670331357, .small), (353, 1, 5992039076888637, .small), (1669, 1, 2725024139862499, .small)]))]))]),
    .skip 3, .comp 883, .skip 1, .comp 1151, .skip 3,
    .pr (.pock 2 [(123381606320761, 1, 2480118456272476076733, (.pock 2 [(2629616503, 1, 30843100447720, (.pock 2 [(438269417, 1, 83479889, (.pock 3 [(2, 3, 219134708, .small), (13, 1, 278711611, .small), (23, 1, 248721196, .small), (43, 1, 309210070, .small)]))]))]))]),
    .skip 5, .comp 8761, .skip 5,
    .pr (.pock 2 [(660269681963, 1, 269901080701074776505, (.pock 2 [(275341819, 1, 175064846652, (.pock 2 [(45890303, 1, 205413738, (.pock 2 [(10331, 1, 8915062, (.pock 2 [(1033, 1, 7160, .small)]))]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(442166080826881, 1, 1060767540945000606757, (.pock 7 [(2, 9, 221083040413440, .small), (77029, 1, 87560394122425, (.pock 2 [(2, 2, 38514, .small), (3, 1, 21829, .small), (7, 2, 13299, .small)]))]))]),
    .skip 1, .comp 617, .skip 6, .comp 277, .skip 1,
    .pr (.pock 2 [(5, 1, 1252847167142357955063, .small), (307, 1, 2511511878656261729957, .small), (1319, 1, 1481801273262536874544, .small), (40847, 1, 46331013702111295249, (.pock 2 [(1571, 1, 30850, .small)]))]),
    .comp 587, .skip 1, .comp 447449, .skip 2, .comp 2237, .skip 6,
    .pr (.pock 2 [(53934501956984071, 1, 479829254163498908773, (.pock 6 [(2, 1, 26967250978492035, .small), (3, 1, 903807506834878, .small), (5, 1, 47622018221201173, .small), (13693397, 1, 7292924853658770, (.pock 2 [(3423349, 1, 6390252, (.pock 2 [(95093, 1, 184128, (.pock 2 [(23773, 1, 82414, (.pock 2 [(283, 1, 15415, .small)]))]))]))]))]))]),
    .skip 2, .comp 88237, .skip 13, .comp 823837733, .comp 21231919081, .skip 11, .comp 499, .skip 5,
    .comp 34471, .skip 4, .comp 13591, .comp 389, .skip 2, .comp 353317, .skip 5, .comp 4620912697,
    .skip 1,
    .pr (.pock 2 [(1348794024940257647621, 1, 899196016626838431748, (.pock 2 [(221747185601, 1, 1207419132975370207051, (.pock 3 [(2, 6, 110873592800, .small), (79, 1, 84949627653, .small), (1289, 1, 131790316997, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(168599253117532205953, 1, 1872114169476092410822, (.pock 2 [(13320607839373, 1, 102614903746635953939, (.pock 5 [(2, 2, 6660303919686, .small), (3, 2, 9275303720193, .small), (137, 1, 9074417038206, .small), (1523, 1, 7931840084325, .small)]))]))]),
    .skip 5, .comp 349, .skip 8,
    .pr (.pock 2 [(1506222940453519, 1, 154046056293740280572, (.pock 2 [(47, 1, 1250684044136244, .small), (67, 1, 103012428538838, .small), (113, 1, 1483011869375841, .small), (653, 1, 200232529262073, .small)]))]),
    .comp 257, .skip 7, .comp 1783664723,
    .pr (.pock 2 [(9565915070498281189, 1, 955371327094085106785, (.pock 2 [(462968800993, 1, 7811781366207586608, (.pock 7 [(2, 5, 231484400496, .small), (3, 2, 65488461208, .small), (23, 1, 37124388993, .small), (359, 1, 220104571861, .small)]))]))]),
    .skip 5,
    .pr (.pock 3 [(2, 1, 1348794024940257647655, .small), (5, 1, 262118824402175598017, .small), (347, 1, 656871229017214174619, .small), (14976821, 1, 2459848279160050012226, (.pock 2 [(9479, 1, 11448676, (.pock 2 [(677, 1, 254, .small)]))]))]),
    .skip 4, .comp 17004473, .skip 2, .comp 2909, .skip 11, .comp 4773983, .comp 29723, .skip 2,
    .comp 383, .skip 1, .comp 12799, .skip 2, .comp 659, .skip 5, .comp 252775741, .skip 3, .comp 281,
    .skip 1, .comp 263, .skip 8, .comp 11279, .skip 2, .comp 211, .comp 371828293, .skip 8,
    .comp 17852009821, .skip 7, .comp 293, .skip 6, .comp 241, .skip 4, .comp 14323, .skip 12,
    .comp 27093383, .skip 8,
    .pr (.pock 2 [(21048595894822997, 1, 201542140985300342724, (.pock 2 [(12865889911261, 1, 17777349229240714, (.pock 2 [(3020161951, 1, 6404833675420, (.pock 5 [(3, 5, 1598603502, .small), (5, 2, 255038722, .small), (13, 1, 1565728210, .small)]))]))]))]),
    .skip 2, .comp 15374213, .skip 1,
    .pr (.pock 2 [(2418212015706001, 1, 2183369941865169030631, (.pock 2 [(6831107389, 1, 2060048369939816, (.pock 5 [(3, 2, 6791316824, .small), (7, 1, 5792615662, .small), (37, 2, 5044088260, .small)]))]))]),
    .skip 8,
    .pr (.pock 2 [(7558725103620547, 1, 2392939384726502851988, (.pock 2 [(1259787517270091, 1, 239959527099065, (.pock 2 [(2, 1, 629893758635045, .small), (5, 1, 425546077808360, .small), (19, 1, 1237278844106564, .small), (37, 1, 1248520354534141, .small), (7927, 1, 252097716381994, (.pock 2 [(1321, 1, 2894, .small)]))]))]))]),
    .pr (.pock 2 [(18407287955513581, 1, 683947809164736643140, (.pock 2 [(1837054686179, 1, 12444443705491139, (.pock 2 [(8067377, 1, 683163237236, (.pock 2 [(6907, 1, 4978223, (.pock 2 [(1151, 1, 1206, .small)]))]))]))]))]),
    .skip 2, .comp 1879, .skip 7, .comp 25741, .skip 6,
    .pr (.pock 2 [(2, 1, 1348794024940257647793, .small), (139, 1, 22367500462205000776, .small), (317983117, 1, 205488910773479899869, (.pock 2 [(27067, 1, 56532087, (.pock 2 [(347, 1, 9295, .small)]))]))]),
    .skip 1, .comp 643, .skip 2,
    .pr (.pock 2 [(674397012470128823899, 1, 1258874423277573804612, (.pock 2 [(7120717158119, 1, 406171989312384043275, (.pock 2 [(76786477, 1, 6749654370205, (.pock 2 [(11447, 1, 57335970, (.pock 5 [(2, 1, 5723, .small), (59, 1, 6951, .small)]))]))]))]))]),
    .skip 6, .comp 5527, .skip 2, .comp 618733223, .skip 5, .comp 4595441, .skip 1, .comp 701, .skip 2,
    .comp 23803607, .skip 6, .comp 4201, .skip 2, .comp 631913, .skip 1, .comp 3733, .skip 3,
    .comp 7393, .skip 5,
    .pr (.pock 2 [(15877317806032391, 1, 1492251392691031039770, (.pock 2 [(12120089928269, 1, 3423262987473054, (.pock 2 [(2, 2, 6060044964134, .small), (229, 1, 3623901464542, .small), (6121, 1, 6250881303306, (.pock 7 [(2, 3, 3060, .small), (3, 2, 2424, .small), (5, 1, 4649, .small)]))]))]))]),
    .skip 19,
    .pr (.pock 2 [(365560618187279, 1, 1792457739324914731592, (.pock 2 [(274033446917, 1, 60219520254578, (.pock 2 [(102711187, 1, 160066961330, (.pock 2 [(51407, 1, 41995312, (.pock 2 [(25703, 1, 17136, (.pock 2 [(181, 1, 17220, .small)]))]))]))]))]))]),
    .skip 3, .comp 31391, .skip 2, .comp 1057562393, .skip 1, .comp 29447942863,
    .pr (.pock 2 [(527230783589, 1, 2376553703581696661651, (.pock 2 [(179, 1, 439896871852, .small), (21767, 1, 285523772830, (.pock 2 [(10883, 1, 7256, (.pock 2 [(5441, 1, 3628, (.pock 3 [(2, 6, 2720, .small), (5, 1, 2168, .small)]))]))]))]))]),
    .skip 4, .comp 43172939, .skip 2, .comp 509, .comp 300154999, .skip 2, .comp 271, .skip 1,
    .comp 169681, .skip 5, .comp 4715261, .skip 2, .comp 907, .skip 3, .comp 1237, .skip 4, .comp 467,
    .comp 160841, .skip 5, .comp 233, .skip 2, .comp 28541178041, .skip 7,
    .pr (.pock 2 [(5372885866067, 1, 1223036844629454559856, (.pock 2 [(2686442933033, 1, 1790961955356, (.pock 2 [(29, 1, 1921647835575, .small), (82729, 1, 2053265762860, (.pock 2 [(383, 1, 70400, .small)]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(70181, 1, 1466508573354082161680, (.pock 3 [(5, 1, 37314, .small), (11, 2, 42685, .small)])), (58844909, 1, 189709041879062768299, (.pock 2 [(14711227, 1, 3922994, (.pock 2 [(2451871, 1, 11675577, (.pock 3 [(2, 1, 1225935, .small), (3, 5, 2063300, .small), (5, 1, 580592, .small)]))]))]))]),
    .comp 1172009, .skip 2, .comp 2887, .skip 2, .comp 28223513, .skip 2, .comp 4451, .skip 10,
    .comp 491, .skip 2, .comp 811, .comp 563, .skip 11,
    .pr (.pock 2 [(28602201686711573, 1, 777461349659894804923, (.pock 2 [(224920543, 1, 4667831522129093, (.pock 5 [(11, 1, 88971083, .small), (23, 1, 115746939, .small), (61, 1, 113848960, .small)]))]))]),
    .skip 1, .comp 503, .comp 1301, .skip 4, .comp 3931, .comp 247651, .skip 4, .comp 281,
    .comp 142517503, .skip 1, .comp 2161, .skip 5, .comp 144504197, .skip 5, .comp 146649007, .skip 3,
    .comp 3019, .skip 11, .comp 2846695092110153, .skip 2, .comp 4571341, .skip 10, .comp 8117, .skip 2,
    .pr (.pock 2 [(23, 1, 379714904453797300101, .small), (109, 1, 409294387850080751809, .small), (134978621, 1, 1112641377410598613195, (.pock 2 [(964133, 1, 6232666, (.pock 2 [(18541, 1, 686741, (.pock 6 [(2, 2, 9270, .small), (3, 2, 7091, .small), (5, 1, 6191, .small)]))]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_44 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 44).primeFactorsList.length = 44 :=
  checkBlock_spec (p := 9495782239147) (n := 44) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 19])
    (es := [
    .pr (.pock 2 [(226090053313, 1, 312050027477, (.pock 5 [(2, 6, 113045026656, .small), (3, 1, 190247567451, .small), (2647, 1, 205553474647, .small)]))]),
    .skip 10,
    .pr (.pock 2 [(577321391, 1, 9078247387060, (.pock 2 [(23, 1, 118683989, .small), (1427, 1, 166824300, .small)]))]),
    .skip 6, .comp 76837, .skip 1,
    .pr (.pock 2 [(4747891119593, 1, 3165260746396, (.pock 2 [(13044517, 1, 1542925560110, (.pock 2 [(14891, 1, 12826790, (.pock 2 [(1489, 1, 2460, .small)]))]))]))]),
    .comp 3377807, .skip 4, .comp 1901, .skip 6, .comp 2017, .skip 1, .comp 302227, .skip 12, .comp 587,
    .skip 1,
    .pr (.pock 2 [(279287712919, 1, 4609003730432, (.pock 2 [(558149, 1, 88888584268, (.pock 2 [(139537, 1, 37210, (.pock 5 [(2, 4, 69768, .small), (3, 3, 29223, .small)]))]))]))]),
    .comp 367, .skip 1, .comp 40949, .skip 8, .comp 4447, .skip 2,
    .pr (.pock 2 [(8252351, 1, 6590802147681, (.pock 2 [(165047, 1, 5055776, (.pock 2 [(11789, 1, 124226, (.pock 2 [(421, 1, 9274, .small)]))]))]))]),
    .skip 2, .comp 1721, .skip 2,
    .pr (.pock 2 [(1106218807, 1, 9049232681837, (.pock 2 [(342059, 1, 513699562, (.pock 2 [(171029, 1, 114020, (.pock 2 [(11, 1, 29058, .small), (13, 2, 118420, .small)]))]))]))]),
    .skip 9,
    .pr (.pock 2 [(5351461, 1, 3354714605821, (.pock 2 [(2, 2, 2675730, .small), (3, 1, 5316658, .small), (5, 1, 1220227, .small), (79, 1, 1855668, .small)]))]),
    .skip 4, .comp 719, .skip 3,
    .pr (.pock 2 [(68810016227, 1, 1851553993455, (.pock 2 [(7, 1, 57301151448, .small), (73, 1, 6699843599, .small), (1733, 1, 7217710694, .small)]))]),
    .skip 11, .comp 168293, .skip 2,
    .pr (.pock 2 [(59, 1, 9176940966382, .small), (83, 1, 6226014954712, .small), (2699, 1, 2736905019362, .small)]),
    .skip 4, .comp 227,
    .pr (.pock 2 [(395657593307, 1, 5932861204970, (.pock 2 [(1499, 1, 195047555928, .small), (9851, 1, 329443607390, (.pock 2 [(197, 1, 3882, .small)]))]))]),
    .skip 1,
    .pr (.pock 2 [(11, 1, 3010128783398, .small), (13, 2, 8087407957656, .small), (23, 1, 4235125721301, .small), (761, 1, 3012456497051, .small)]),
    .skip 6,
    .pr (.pock 2 [(36805357517, 1, 6282949720025, (.pock 2 [(9201339379, 1, 17175833508, (.pock 2 [(6638773, 1, 6766461388, (.pock 2 [(4649, 1, 4705020, .small)]))]))]))]),
    .skip 2, .comp 311, .skip 1, .comp 29383, .skip 2, .comp 685063, .skip 2, .comp 17707, .skip 3,
    .pr (.pock 7 [(2, 3, 4747891119708, .small), (3, 1, 4533689206626, .small), (11, 1, 2350920937994, .small), (17, 1, 246722305458, .small), (1879, 1, 4024975248422, .small)]),
    .skip 1, .comp 44171, .comp 9769, .skip 13, .comp 1153, .comp 2903, .skip 2,
    .pr (.pock 2 [(10189679, 1, 7142044390866, (.pock 2 [(5094839, 1, 3396560, (.pock 2 [(363917, 1, 2324289, (.pock 2 [(2, 2, 181958, .small), (7, 1, 55743, .small), (41, 1, 344804, .small)]))]))]))]),
    .skip 4, .comp 353, .skip 3, .comp 614843, .skip 10, .comp 3100697, .skip 3, .comp 1941763, .skip 2,
    .pr (.pock 2 [(73013027, 1, 3426788802112, (.pock 2 [(203947, 1, 5846097, (.pock 2 [(1789, 1, 54940, .small)]))]))]),
    .skip 2, .comp 98327, .skip 1,
    .pr (.pock 2 [(563, 1, 6306818237927, .small), (8623, 1, 7336542242442, (.pock 2 [(479, 1, 3631, .small)]))]),
    .skip 2, .comp 12433, .skip 6, .comp 146051, .skip 8, .comp 683, .skip 10, .comp 3253, .skip 3,
    .comp 1217, .skip 2, .comp 701, .skip 7, .comp 359, .skip 8,
    .pr (.pock 2 [(949578223963, 1, 8558270992121, (.pock 2 [(2, 1, 474789111981, .small), (3, 1, 505546953617, .small), (17, 1, 752261851798, .small), (14033, 1, 68877849, (.pock 2 [(877, 1, 4416, .small)]))]))]),
    .comp 503, .skip 2, .comp 479, .skip 4, .comp 1961887, .skip 5, .comp 9491, .comp 153749, .skip 1,
    .comp 211, .skip 2, .comp 82223, .skip 2, .comp 1657,
    .pr (.pock 2 [(299740601, 1, 923504712516, (.pock 3 [(2, 3, 149870300, .small), (5, 2, 26013760, .small), (17, 1, 274789394, .small), (23, 1, 128038739, .small)]))]),
    .skip 5, .comp 66191, .skip 4,
    .pr (.pock 2 [(431626465441, 1, 2089269828001, (.pock 2 [(299740601, 1, 366455163950, (.pock 3 [(2, 3, 149870300, .small), (5, 2, 26013760, .small), (17, 1, 274789394, .small), (23, 1, 128038739, .small)]))]))]),
    .skip 2, .comp 3229, .skip 5, .comp 2339, .skip 3, .comp 6949, .skip 1,
    .pr (.pock 2 [(64160690809, 1, 8443263455528, (.pock 2 [(4236707, 1, 26597626101, (.pock 2 [(353, 2, 4072038, .small)]))]))]),
    .skip 6, .comp 1999, .skip 2, .comp 268537, .skip 2, .comp 881, .skip 13, .comp 787,
    .pr (.pock 2 [(13, 1, 6795115366296, .small), (61, 2, 170393825595, .small), (71, 1, 6208268080600, .small)]),
    .skip 13, .comp 2137, .comp 409, .skip 4,
    .pr (.pock 2 [(59, 1, 1661526247192, .small), (141619, 1, 184914098958, (.pock 2 [(23603, 1, 85421, (.pock 2 [(11801, 1, 7868, (.pock 3 [(2, 3, 5900, .small), (5, 2, 51, .small)]))]))]))]),
    .comp 4396283, .skip 7,
    .pr (.pock 2 [(678270159989, 1, 3624313394724, (.pock 2 [(44146717, 1, 389807373698, (.pock 2 [(3678893, 1, 3255753, (.pock 3 [(2, 2, 1839446, .small), (7, 1, 1695454, .small), (83, 1, 329146, .small)]))]))]))]),
    .skip 6,
    .pr (.pock 2 [(7536335111, 1, 4000921770967, (.pock 7 [(2, 1, 3768167555, .small), (5, 1, 3885324323, .small), (17, 1, 1353156311, .small), (719, 1, 5778776044, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(32038133, 1, 4301523599593, (.pock 2 [(67307, 1, 19032250, (.pock 2 [(461, 1, 38259, .small)]))]))]),
    .comp 271, .skip 4, .comp 6361, .skip 3, .comp 6781, .skip 14,
    .pr (.pock 7 [(2, 4, 4747891119960, .small), (3, 1, 5662609624422, .small), (5, 1, 8052621485385, .small), (53, 1, 3236856434208, .small), (487, 1, 55277580637, .small)]),
    .skip 2, .comp 264221, .skip 5, .comp 229, .skip 10, .comp 295291, .comp 103591, .skip 1,
    .comp 94561, .comp 4817, .skip 5, .comp 38749, .skip 2, .comp 2243, .skip 4, .comp 223, .skip 2,
    .comp 251, .skip 6, .comp 1549, .skip 2, .comp 275963, .skip 2, .comp 937, .skip 1, .comp 17321,
    .skip 8, .comp 22073, .comp 26321, .skip 2, .comp 44221, .skip 4,
    .pr (.pock 2 [(3348301213, 1, 853049196981, (.pock 2 [(3, 4, 1669969887, .small), (59, 1, 3107382092, .small), (71, 1, 387677558, .small)]))]),
    .skip 5, .comp 467729, .comp 821, .skip 8, .comp 12437, .skip 2, .comp 13177, .skip 1,
    .pr (.pock 2 [(252480251, 1, 4236614766143, (.pock 2 [(91811, 1, 162508942, (.pock 2 [(9181, 1, 7090, (.pock 2 [(2, 2, 4590, .small), (3, 3, 8844, .small)]))]))]))]),
    .skip 18, .comp 8837, .skip 8, .comp 646403, .skip 1, .comp 1613, .skip 5, .comp 16427, .skip 11,
    .pr (.pock 2 [(29128166381, 1, 9082327859854, (.pock 2 [(5, 1, 24943738178, .small), (37, 1, 15029364728, .small), (1907, 1, 22138317964, .small)]))]),
    .comp 457, .skip 5, .comp 198689, .skip 2, .comp 491, .skip 2, .comp 1171, .skip 1, .comp 463,
    .comp 521, .skip 8, .comp 439, .skip 1, .comp 1579, .skip 2, .comp 283, .skip 5, .comp 22273,
    .comp 2743541, .skip 7,
    .pr (.pock 2 [(9176513, 1, 4472098213029, (.pock 3 [(2, 6, 4588256, .small), (127, 1, 7400182, .small)]))]),
    .pr (.pock 2 [(21099769, 1, 1702988778732, (.pock 2 [(23761, 1, 17836403, (.pock 7 [(2, 4, 11880, .small), (3, 3, 10845, .small)]))]))]),
    .skip 5, .comp 28901, .skip 5, .comp 23627, .skip 1, .comp 1783, .skip 5, .comp 7867, .comp 397,
    .skip 10,
    .pr (.pock 2 [(431626465471, 1, 3756243325886, (.pock 2 [(4257931, 1, 408029811562, (.pock 2 [(141931, 1, 4161367, (.pock 2 [(3, 2, 81134, .small), (5, 1, 11960, .small), (19, 1, 105317, .small)]))]))]))]),
    .skip 6, .comp 106441, .skip 1, .comp 1381, .comp 747557, .skip 1, .comp 98297, .comp 347, .skip 1,
    .pr (.pock 2 [(33771667, 1, 2644817004876, (.pock 2 [(5628611, 1, 15545688, (.pock 2 [(2, 1, 2814305, .small), (5, 1, 1496749, .small), (13, 1, 3913296, .small), (29, 1, 2588250, .small)]))]))]),
    .skip 3, .comp 1951, .skip 4,
    .pr (.pock 2 [(50117603, 1, 8597058299395, (.pock 2 [(88547, 1, 34401108, (.pock 2 [(44273, 1, 29516, (.pock 2 [(2767, 1, 26984, .small)]))]))]))]),
    .skip 9, .comp 617, .skip 2,
    .pr (.pock 2 [(17, 1, 2260154039673, .small), (431, 1, 6476770827064, .small), (2861, 1, 9175296626829, .small)]),
    .skip 14, .comp 620317, .skip 1, .comp 1913, .comp 76649, .skip 7, .comp 2293957, .comp 110110069,
    .skip 4, .comp 18191, .skip 2, .comp 1303, .skip 2,
    .pr (.pock 2 [(346662611, 1, 8274377601912, (.pock 2 [(4952323, 1, 242869259, (.pock 2 [(275129, 1, 3019288, (.pock 2 [(17, 3, 207812, .small)]))]))]))]),
    .skip 2, .comp 1789, .skip 6,
    .pr (.pock 2 [(693527771, 1, 1049428414501, (.pock 2 [(13, 1, 442186871, .small), (47, 1, 388406267, .small), (223, 1, 115583491, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(146848049, 1, 5401414275663, (.pock 2 [(38083, 1, 84671171, (.pock 2 [(577, 1, 5978, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(13, 1, 653586307351, .small), (89, 1, 8971454541848, .small), (8117, 1, 6789862453956, (.pock 2 [(2029, 1, 3788, .small)]))]),
    .skip 3,
    .pr (.pock 2 [(5, 2, 7572355045419, .small), (283, 1, 5644398259669, .small), (1543, 1, 9180359215192, .small)]),
    .skip 4, .comp 233, .skip 5,
    .pr (.pock 2 [(24503221, 1, 5584533536858, (.pock 2 [(19447, 1, 18591494, (.pock 2 [(463, 1, 11569, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(2576175323, 1, 1704502173127, (.pock 2 [(7, 1, 1570952849, .small), (43, 1, 2450739358, .small), (271, 1, 1053687394, .small)]))]),
    .skip 3, .comp 1653923, .skip 5, .comp 95737, .skip 1, .comp 203713, .skip 6, .comp 809, .skip 1,
    .pr (.pock 2 [(987087551, 1, 506656846293, (.pock 2 [(23, 2, 121445313, .small), (67, 1, 273024554, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(1884831727, 1, 2564127316457, (.pock 2 [(8490233, 1, 1491881847, (.pock 2 [(1061279, 1, 7424792, (.pock 2 [(8699, 1, 974526, (.pock 2 [(4349, 1, 2900, .small)]))]))]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_45 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 45).primeFactorsList.length = 45 :=
  checkBlock_spec (p := 31516721425028578427281) (n := 45) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7, 11, 101])
    (es := [
    .pr (.pock 2 [(653331704498934047, 1, 31132293526408245976074, (.pock 2 [(6488622247, 1, 645272024097741728, (.pock 2 [(3, 1, 5554936431, .small), (19, 1, 5733179360, .small), (3467, 1, 1710303524, .small)]))]))]),
    .skip 4, .comp 773, .skip 14, .comp 643, .comp 739, .skip 1, .comp 61927, .skip 6,
    .comp 17396105509, .skip 7, .comp 16189, .skip 2, .comp 5351, .skip 3,
    .pr (.pock 2 [(3, 2, 20193232998664922705188, .small), (5, 1, 3001357279085201992327, .small), (11, 1, 14115958352330841623810, .small), (2161, 1, 29261537117095475543420, .small), (231299, 1, 4476400369923119743503, (.pock 2 [(1061, 1, 22077, .small)]))]),
    .skip 5, .comp 263, .skip 1, .comp 17517949, .skip 2, .comp 353, .skip 3, .comp 4943, .skip 2,
    .pr (.pock 2 [(2665036481061100831, 1, 10919170289106814984032, (.pock 2 [(88834549368703361, 1, 2203393154631540492, (.pock 2 [(593298583, 1, 51247955524813478, (.pock 2 [(98883097, 1, 216601070, (.pock 5 [(2, 3, 49441548, .small), (13, 1, 83587159, .small), (557, 1, 80821127, .small)]))]))]))]))]),
    .skip 2, .comp 9753983243, .skip 1, .comp 34741859, .skip 6,
    .pr (.pock 2 [(1168089364612201, 1, 12469171039629720954707, (.pock 2 [(53088697, 1, 599203874762969, (.pock 2 [(9103, 1, 3117030, (.pock 2 [(3, 1, 1574, .small), (37, 1, 5180, .small)]))]))]))]),
    .skip 4, .comp 94638403, .skip 14, .comp 42689, .skip 5, .comp 2790647, .skip 2, .comp 2712128537,
    .skip 3, .comp 367, .skip 1, .comp 158371, .comp 7211, .skip 11, .comp 100597141, .skip 1,
    .comp 571, .skip 3, .comp 9553410703, .skip 5, .comp 223, .skip 8,
    .pr (.pock 7 [(2, 4, 15758360712514289213784, .small), (3, 4, 25833168519189096388784, .small), (313, 1, 48326438756921353516, .small), (715303, 1, 19087298358395877409189, (.pock 5 [(2, 1, 357651, .small), (3, 2, 601844, .small), (7, 2, 24138, .small)]))]),
    .skip 1, .comp 373, .skip 9, .comp 479, .skip 1, .comp 1051, .comp 17219729, .skip 4, .comp 821,
    .skip 3, .comp 9456067, .skip 1, .comp 9497, .skip 8, .comp 883, .skip 14, .comp 1627, .comp 727,
    .skip 2, .comp 2411, .skip 1, .comp 624577,
    .pr (.pock 5 [(2, 1, 15758360712514289213841, .small), (7, 1, 13824962492447783633221, .small), (67, 1, 11889808902053621430028, .small), (291608861, 1, 22187462483511849293715, (.pock 2 [(51521, 1, 225144670, (.pock 3 [(2, 6, 25760, .small), (5, 1, 6928, .small)]))]))]),
    .skip 1, .comp 3617, .skip 2, .comp 8011, .skip 2, .comp 202546397, .comp 919637611, .skip 5,
    .comp 1129, .skip 2, .comp 509, .skip 1, .comp 421, .skip 2, .comp 235483, .skip 3, .comp 271342147,
    .skip 4, .comp 100379, .skip 6, .comp 2074841, .skip 8, .comp 5857, .skip 5, .comp 229, .skip 2,
    .comp 379, .skip 5,
    .pr (.pock 2 [(600303135573607, 1, 8034066382164680065406, (.pock 3 [(2, 1, 300151567786803, .small), (107, 1, 407093580734457, .small), (227393, 1, 104906633431521, (.pock 3 [(2, 6, 113696, .small), (11, 1, 225544, .small)]))]))]),
    .skip 13, .comp 13789, .skip 6, .comp 1069, .skip 8,
    .pr (.pock 2 [(9363185780731, 1, 16996066480002284392964, (.pock 2 [(312106192691, 1, 7089136071244, (.pock 2 [(31210619269, 1, 229121945954, (.pock 2 [(136888681, 1, 10973150373, (.pock 7 [(2, 3, 68444340, .small), (5, 1, 6135683, .small), (761, 1, 20519170, .small)]))]))]))]))]),
    .skip 1, .comp 227, .skip 18, .comp 269, .skip 4, .comp 283, .skip 8, .comp 331, .skip 3,
    .comp 93151, .skip 4,
    .pr (.pock 2 [(2, 2, 15758360712514289213978, .small), (1301, 1, 7726964439589178052641, .small), (49544291, 1, 21051532058158106188576, (.pock 2 [(291437, 1, 18856742, (.pock 2 [(72859, 1, 136004, (.pock 2 [(12143, 1, 2313, (.pock 2 [(467, 1, 6712, .small)]))]))]))]))]),
    .pr (.pock 2 [(5300491326106387223, 1, 11430524192324718180197, (.pock 2 [(70754349335323, 1, 2608366948416351783, (.pock 2 [(25580025067, 1, 1395487747147, (.pock 2 [(4263337511, 1, 15429221469, (.pock 2 [(426333751, 1, 1041871337, (.pock 5 [(3, 1, 400099030, .small), (5, 4, 20190706, .small), (23, 1, 72441661, .small)]))]))]))]))]))]),
    .skip 5,
    .pr (.pock 2 [(393649, 1, 28461208396770537308028, (.pock 17 [(2, 4, 196824, .small), (59, 1, 146556, .small)])), (1566893, 1, 22387319469367780758775, (.pock 2 [(2, 2, 783446, .small), (19, 1, 174963, .small), (53, 1, 1377355, .small)]))]),
    .skip 4,
    .pr (.pock 2 [(92696239485378171847, 1, 12216406997918020899028, (.pock 3 [(3, 2, 73996754636404260540, .small), (7, 1, 25381065552643404647, .small), (449, 1, 63136690518427007991, .small), (453823, 1, 78146843507497585875, (.pock 2 [(1759, 1, 10293, .small)]))]))]),
    .skip 2, .comp 769, .comp 277, .skip 4, .comp 557, .skip 6, .comp 2663, .skip 4, .comp 409, .skip 2,
    .comp 6029, .skip 9, .comp 317, .skip 4, .comp 601, .skip 5,
    .pr (.pock 2 [(202316693939, 1, 534329289361257124980, (.pock 2 [(29, 2, 184806978194, .small), (887, 1, 126239226141, .small)]))]),
    .comp 4283, .skip 8,
    .pr (.pock 2 [(3, 2, 14266748951663206628818, .small), (1093, 1, 19431267929618524273450, .small), (45655873, 1, 8077644011202976696034, (.pock 2 [(237791, 1, 22973381, (.pock 3 [(5, 1, 29788, .small), (7, 1, 137716, .small), (43, 1, 157444, .small)]))]))]),
    .skip 2, .comp 1013, .skip 2, .comp 499, .skip 7,
    .pr (.pock 2 [(11, 1, 17928022370414276229275, .small), (13, 2, 22554730335369494879840, .small), (7499, 1, 27251490577951004265563, (.pock 2 [(163, 1, 646, .small)])), (22907, 1, 15172597164340560284389, (.pock 2 [(881, 1, 11529, .small)]))]),
    .comp 3199753, .skip 2, .comp 114193349, .skip 16, .comp 8627, .skip 3, .comp 757, .skip 8,
    .comp 7268730071, .skip 1, .comp 1579, .skip 2, .comp 863, .skip 6,
    .pr (.pock 2 [(8755956847453, 1, 27424847753573901991532, (.pock 5 [(2, 2, 4377978423726, .small), (3, 1, 1849704273771, .small), (269063, 1, 3967922675141, (.pock 2 [(4639, 1, 52277, .small)]))]))]),
    .skip 5, .comp 659, .skip 8,
    .pr (.pock 11 [(2, 4, 15758360712514289214120, .small), (3, 1, 17985700391076771473194, .small), (5, 1, 29655610943129212072757, .small), (19, 2, 18935531311350619878212, .small), (109, 1, 8022499970144504539571, .small), (45127, 1, 1483928625258611266662, (.pock 12 [(2, 1, 22563, .small), (3, 2, 3644, .small), (23, 1, 6803, .small)]))]),
    .skip 2, .comp 521, .skip 2, .comp 8761, .skip 8,
    .pr (.pock 5 [(3, 3, 8107641892872283107118, .small), (5, 1, 29740575960821315412753, .small), (7, 1, 22393502820836450511976, .small), (37, 1, 1197928065937120755535, .small), (7801979, 1, 5114729679124558355712, (.pock 2 [(3900989, 1, 2600660, (.pock 2 [(2, 2, 1950494, .small), (7, 2, 3373040, .small), (13, 1, 3127258, .small)]))]))]),
    .skip 4, .comp 1373, .skip 3, .comp 32009, .skip 1, .comp 563, .skip 3, .comp 400465943, .skip 4,
    .pr (.pock 2 [(1348118264159, 1, 26285721003824059081894, (.pock 2 [(674059132079, 1, 449372754720, (.pock 2 [(23, 1, 72230321684, .small), (487, 1, 369414596775, .small), (617, 1, 568545801747, .small)]))]))]),
    .skip 2, .comp 24749, .skip 2, .comp 967, .skip 2, .comp 3319, .comp 1303, .skip 4,
    .comp 62372601853, .comp 3217, .skip 4,
    .pr (.pock 3 [(2, 6, 15758360712514289214176, .small), (13, 1, 23936204752446035711959, .small), (67, 1, 16822130658560305509256, .small), (3500111, 1, 18588024350784970973988, (.pock 2 [(4217, 1, 3447081, .small)]))]),
    .skip 2, .comp 347, .skip 3, .comp 22481, .skip 4, .comp 26162312261, .comp 7723, .skip 1,
    .comp 45309191, .skip 6,
    .pr (.pock 2 [(1433330596871, 1, 23657597433016842469953, (.pock 2 [(2429373893, 1, 807561966112, (.pock 2 [(488611, 1, 2305410259, (.pock 5 [(3, 2, 335743, .small), (5, 1, 62115, .small), (61, 1, 129684, .small)]))]))]))]),
    .skip 1, .comp 5167, .skip 2, .comp 2207, .comp 425583703, .skip 8, .comp 1386245579, .skip 2,
    .comp 569, .skip 13, .comp 778111, .skip 8,
    .pr (.pock 2 [(193, 2, 941254142831563791665, .small), (229, 1, 1100850168552840308061, .small), (192757, 1, 15230692084363640617401, (.pock 2 [(16063, 1, 110241, (.pock 2 [(2677, 1, 8159, .small)]))]))]),
    .skip 5, .comp 128987, .comp 28859, .skip 1,
    .pr (.pock 2 [(1969795089064286151781, 1, 18686888600172968215398, (.pock 2 [(25749783444857, 1, 1784286981982254089211, (.pock 2 [(29, 1, 6777221649026, .small), (173, 1, 6593655458532, .small), (1549, 1, 11500246279370, .small)]))]))]),
    .comp 1035625729, .skip 4, .comp 66874940189, .comp 51487, .skip 2, .comp 10079, .skip 2,
    .comp 3691, .skip 1,
    .pr (.pock 5 [(2, 1, 15758360712514289214263, .small), (23, 1, 4611865279731489247532, .small), (59, 1, 11279661243873098095581, .small), (383, 1, 22399442331369289277660, .small), (206203, 1, 30133593612914186580193, (.pock 2 [(34367, 1, 153834, (.pock 2 [(17183, 1, 11456, (.pock 5 [(2, 1, 8591, .small), (11, 2, 8757, .small)]))]))]))]),
    .skip 2, .comp 257, .skip 8, .comp 479, .skip 12, .comp 37361, .skip 2, .comp 8941, .skip 2,
    .pr (.pock 2 [(2371909586159, 1, 19644948184018761338043, (.pock 2 [(7366178839, 1, 854322208164, (.pock 2 [(1264363, 1, 3977694968, (.pock 2 [(19157, 1, 890996, (.pock 2 [(4789, 1, 8940, .small)]))]))]))]))]),
    .skip 8, .comp 643, .skip 1, .comp 1368353617, .skip 2, .comp 2919475303, .comp 1163, .skip 1,
    .comp 18886329863, .skip 2, .comp 2175461, .comp 24841, .skip 8, .comp 38810809, .skip 1,
    .comp 83308207, .skip 2, .comp 839, .skip 3, .comp 106321, .skip 2, .comp 571, .skip 8,
    .pr (.pock 2 [(13629972376121099, 1, 9834734583150834206052, (.pock 2 [(55653893233, 1, 6709265064416595, (.pock 2 [(165636587, 1, 4668094455, (.pock 2 [(82818293, 1, 55212196, (.pock 2 [(20704573, 1, 71775854, (.pock 5 [(2, 2, 10352286, .small), (3, 5, 6844429, .small), (7, 1, 12371716, .small)]))]))]))]))]))]),
    .skip 8, .comp 10627, .skip 1, .comp 18181, .skip 2,
    .pr (.pock 2 [(71, 1, 8030988379614247149779, .small), (269, 1, 30109373623439496126576, .small), (33243703, 1, 3509153579156389011370, (.pock 2 [(41, 1, 11066610, .small), (337, 1, 28489241, .small)]))]),
    .skip 3, .comp 2311, .skip 4, .comp 509, .skip 2, .comp 233, .skip 2, .comp 26053, .skip 3,
    .comp 647, .skip 2, .comp 11657, .skip 2, .comp 463, .skip 1, .comp 823, .skip 6, .comp 1367,
    .skip 4, .comp 226547, .comp 547, .skip 8,
    .pr (.pock 2 [(431696165783, 1, 25784368316051296385156, (.pock 3 [(7, 1, 209530370939, .small), (94999, 1, 387934058559, (.pock 3 [(2, 1, 47499, .small), (3, 1, 88063, .small), (71, 1, 77868, .small)]))]))]),
    .skip 10,
    .pr (.pock 2 [(139, 1, 18285402282160919322823, .small), (1399, 1, 24381337730772052278731, .small), (2467, 1, 14386890372052442554862, .small), (15809, 1, 6678603445315718224704, (.pock 3 [(2, 6, 7904, .small), (13, 1, 4754, .small)]))]),
    .comp 409, .skip 5, .comp 719959, .skip 7, .comp 15345199, .skip 15,
    .pr (.pock 2 [(252837144311, 1, 14368236031831603809461, (.pock 2 [(5, 1, 241888057545, .small), (89, 1, 21948879691, .small), (2939, 1, 192005393048, .small)]))]),
    .skip 5, .comp 46941487, .skip 2, .comp 6733, .skip 1,
    .pr (.pock 2 [(2, 1, 15758360712514289214461, .small), (91781, 1, 24996102547685294832034, (.pock 2 [(353, 1, 41979, .small)])), (1122529, 1, 15531281468137000356583, (.pock 2 [(1063, 1, 231821, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(53620293147438103, 1, 3023375089630140520268, (.pock 2 [(3631335036397, 1, 31708223562317324, (.pock 5 [(2, 2, 1815667518198, .small), (3, 1, 1552304770537, .small), (347, 1, 2476905526289, .small), (809, 1, 2126598356108, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(2, 2, 15758360712514289214470, .small), (23, 1, 18259893443209355944622, .small), (53, 1, 3594293949714986793485, .small), (50038019, 1, 27586268995942865237099, (.pock 2 [(23, 1, 27642493, .small), (59, 1, 46175840, .small), (103, 1, 26930671, .small)]))]),
    .skip 5,
    .pr (.pock 2 [(3939590178128572303619, 1, 25707757083944879659695, (.pock 2 [(69983916202997, 1, 1445817167165886882068, (.pock 2 [(148594643, 1, 11206287778972, (.pock 2 [(10613903, 1, 74564888, (.pock 2 [(17749, 1, 3322917, (.pock 2 [(3, 2, 14158, .small), (17, 1, 5880, .small)]))]))]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(2645567, 1, 20472569823839175981565, (.pock 3 [(7, 1, 637067, .small), (11, 1, 2287453, .small), (41, 1, 1141168, .small)])), (46486423, 1, 23009004190190880672520, (.pock 2 [(31, 1, 37325712, .small), (227, 1, 27970532, .small)]))]),
    .skip 5, .comp 1583, .skip 3, .comp 3269977, .skip 8,
    .pr (.pock 2 [(2626393452085714869083, 1, 16870489221895639540015, (.pock 2 [(489398169948469, 1, 973868702530125440474, (.pock 6 [(2, 2, 244699084974234, .small), (11, 1, 13477946540054, .small), (821377, 1, 438856883537718, (.pock 5 [(2, 7, 410688, .small), (3, 2, 562257, .small)]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(1779234312503, 1, 7269394703364170958783, (.pock 2 [(393114077, 1, 96864361089, (.pock 2 [(98278519, 1, 183453236, (.pock 3 [(2, 1, 49139259, .small), (3, 1, 66317496, .small), (13, 1, 15503904, .small), (179, 1, 88585530, .small)]))]))]))]),
    .skip 5,
    .pr (.pock 2 [(2, 2, 15758360712514289214506, .small), (7, 1, 24344585663206259673144, .small), (73, 1, 28490865602923452604822, .small), (6203, 1, 24420780465151869404508, (.pock 2 [(443, 1, 666, .small)])), (29669, 1, 24075475673097833792433, (.pock 2 [(7417, 1, 1978, (.pock 2 [(103, 1, 2202, .small)]))]))]),
    .skip 3, .comp 205847, .skip 2, .comp 5023, .skip 4, .comp 811, .comp 38226395839, .skip 1,
    .comp 211, .skip 2, .comp 2659, .skip 6, .comp 673, .skip 2, .comp 9103247, .skip 4,
    .pr (.pock 7 [(2, 1, 15758360712514289214539, .small), (51197, 1, 16812134125630007270715, (.pock 2 [(12799, 1, 23892, (.pock 13 [(2, 1, 6399, .small), (3, 4, 7726, .small)]))])), (3466633, 1, 27182208197393063303434, (.pock 5 [(2, 3, 1733316, .small), (13, 1, 1735621, .small), (41, 1, 1104800, .small)]))]),
    .comp 165503776807, .skip 2, .comp 18587, .skip 1, .comp 1619, .skip 9, .comp 68777, .skip 5,
    .comp 1019, .skip 1, .comp 189691,
    .pr (.pock 7 [(2, 3, 15758360712514289214564, .small), (97, 1, 5468862348971369668114, .small), (2971, 1, 22698691431298274313765, .small), (234007, 1, 16851616610380918081419, (.pock 2 [(907, 1, 187128, .small)]))]),
    .skip 4, .comp 17383, .skip 5, .comp 366199, .skip 2,
    .pr (.pock 2 [(60044485523069, 1, 26603226914108169917610, (.pock 2 [(134680831, 1, 14038880176884, (.pock 3 [(3, 1, 63818974, .small), (5, 1, 59403024, .small), (983, 1, 134655017, .small)]))]))]),
    .skip 5, .comp 4339971341, .skip 6, .comp 1093, .skip 2, .comp 16360543, .skip 10, .comp 443,
    .skip 2,
    .pr (.pock 3 [(2, 5, 15758360712514289214608, .small), (23, 1, 10314815744355181704144, .small), (5419, 1, 22365005636445611716233, (.pock 3 [(2, 1, 2709, .small), (3, 2, 42, .small), (7, 1, 5333, .small)])), (44647, 1, 19293049785830471105652, (.pock 2 [(1063, 1, 29621, .small)]))]),
    .comp 149627, .skip 8, .comp 3701, .skip 1, .comp 2478709, .skip 5, .comp 3259, .skip 3, .comp 601,
    .skip 7, .comp 433, .comp 503, .skip 5,
    .pr (.pock 2 [(2, 1, 15758360712514289214645, .small), (5, 1, 21511766876906872940887, .small), (67, 1, 21665992131836586422128, .small), (967, 1, 6195390510075704216767, .small), (306209, 1, 15102162212747054961990, (.pock 2 [(1367, 1, 33281, .small)]))]),
    .skip 7, .comp 63391, .comp 1579913891, .skip 5,
    .pr (.pock 2 [(30829832751328969, 1, 20513525786204299015431, (.pock 2 [(11664076097, 1, 24205383249091087, (.pock 3 [(2, 6, 5832038048, .small), (67, 1, 7685424138, .small), (241, 1, 1791732561, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(2385461809342157011, 1, 28879754738762844742697, (.pock 3 [(2, 1, 1192730904671078505, .small), (5, 1, 1504487657483157024, .small), (202881377, 1, 526605688302599743, (.pock 2 [(6340043, 1, 179089837, (.pock 2 [(137827, 1, 5307156, (.pock 7 [(3, 2, 116357, .small), (13, 1, 82457, .small), (19, 1, 134966, .small)]))]))]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_46 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 46).primeFactorsList.length = 46 :=
  checkBlock_spec (p := 69412647109199) (n := 46) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 11])
    (es := [
    .pr (.pock 2 [(2936485621, 1, 56208900200374, (.pock 2 [(71867, 1, 1258887505, (.pock 2 [(35933, 1, 23956, (.pock 2 [(691, 1, 22436, .small)]))]))]))]),
    .skip 3,
    .pr (.pock 2 [(16456293767, 1, 45555748962330, (.pock 2 [(225509, 1, 6608097685, (.pock 2 [(56377, 1, 15034, (.pock 2 [(3, 5, 46760, .small)]))]))]))]),
    .skip 5, .comp 32377, .skip 4, .comp 991, .comp 3449, .skip 2, .comp 1259, .skip 1, .comp 10853,
    .skip 9, .comp 2174603, .skip 8, .comp 499, .skip 1,
    .pr (.pock 2 [(967, 1, 1876860153233, .small), (13297, 1, 42132064059320, (.pock 2 [(277, 1, 8571, .small)]))]),
    .skip 3, .comp 28837, .skip 5,
    .pr (.pock 2 [(183631341559, 1, 2227151220816, (.pock 2 [(7, 1, 170918454215, .small), (97, 1, 94936002173, .small), (2549, 1, 113757709707, .small)]))]),
    .skip 1, .comp 239, .skip 2, .comp 283, .skip 2,
    .pr (.pock 2 [(455469541, 1, 9667190554596, (.pock 2 [(7591159, 1, 115953695, (.pock 3 [(3, 4, 2557769, .small), (47, 1, 5819632, .small)]))]))]),
    .comp 216397, .skip 2,
    .pr (.pock 2 [(398923259249, 1, 45221621618025, (.pock 2 [(24932703703, 1, 320496048260, (.pock 2 [(62021651, 1, 24245214305, (.pock 2 [(5, 2, 10851542, .small), (509, 1, 25858274, .small)]))]))]))]),
    .skip 1, .comp 2809973, .skip 8, .comp 5861, .skip 5, .comp 9739, .comp 317, .skip 1, .comp 787,
    .comp 3469, .skip 1, .comp 4955099, .skip 3,
    .pr (.pock 2 [(131180117, 1, 6034989798506, (.pock 2 [(32795029, 1, 61217388, (.pock 2 [(3, 2, 17874880, .small), (7, 1, 25495883, .small), (181, 1, 1204937, .small)]))]))]),
    .skip 17,
    .pr (.pock 5 [(2, 3, 34706323554708, .small), (3, 1, 33652677300118, .small), (374771, 1, 53748445646284, (.pock 2 [(3407, 1, 311849, .small)]))]),
    .skip 2, .comp 673, .skip 1,
    .pr (.pock 2 [(307, 1, 15567816329243, .small), (77569, 1, 24146055292298, (.pock 13 [(2, 8, 38784, .small), (3, 1, 17268, .small)]))]),
    .skip 6, .comp 2341, .skip 4,
    .pr (.pock 2 [(20720193167, 1, 686158397237, (.pock 2 [(933931, 1, 10011367732, (.pock 2 [(1153, 1, 122159, .small)]))]))]),
    .skip 2, .comp 54133, .comp 617, .skip 4, .comp 233, .skip 9, .comp 373, .skip 5, .comp 660103,
    .skip 5, .comp 1907, .skip 4, .comp 4993, .skip 6,
    .pr (.pock 5 [(2, 5, 34706323554768, .small), (401321, 1, 60856959636314, (.pock 3 [(2, 3, 200660, .small), (5, 1, 270940, .small), (79, 1, 212956, .small)]))]),
    .skip 2, .comp 1697, .skip 14, .comp 214673, .skip 1, .comp 269,
    .pr (.pock 2 [(1877742983, 1, 33627106740503, (.pock 2 [(1703941, 1, 320395930, (.pock 2 [(4057, 1, 960046, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(18025373, 1, 43821143099911, (.pock 2 [(265079, 1, 7879711, (.pock 2 [(12049, 1, 96027, (.pock 2 [(251, 1, 1647, .small)]))]))]))]),
    .skip 4,
    .pr (.pock 3 [(2, 5, 34706323554800, .small), (5, 2, 1182559081245, .small), (43, 1, 9200678858614, .small), (719, 1, 64478675761102, .small)]),
    .skip 3, .comp 449, .skip 5, .comp 2503, .skip 5,
    .pr (.pock 5 [(2, 10, 34706323554816, .small), (14173, 1, 4522504972717, (.pock 2 [(1181, 1, 5998, .small)]))]),
    .skip 7,
    .pr (.pock 2 [(18944499757, 1, 45948357010352, (.pock 2 [(2478349, 1, 12416847165, (.pock 2 [(1601, 1, 1243532, .small)]))]))]),
    .skip 5, .comp 661, .skip 2, .comp 1531, .skip 11, .comp 359, .comp 463, .skip 1, .comp 5003,
    .comp 6257, .skip 5,
    .pr (.pock 2 [(2313754903657, 1, 18992508554165, (.pock 11 [(2, 3, 1156877451828, .small), (3, 2, 1163355516371, .small), (113, 1, 358364266389, .small), (317, 1, 1753979245023, .small)]))]),
    .skip 2, .comp 2111, .skip 1,
    .pr (.pock 2 [(410920241, 1, 24490800897085, (.pock 6 [(2, 4, 205460120, .small), (5, 1, 286379267, .small), (353, 1, 229786601, .small)]))]),
    .comp 521, .skip 1, .comp 66041, .skip 2, .comp 241, .skip 2, .comp 643, .skip 11, .comp 476407,
    .skip 6, .comp 6032749, .skip 2,
    .pr (.pock 2 [(11568774518297, 1, 12119668542978, (.pock 3 [(2, 3, 5784387259148, .small), (19, 1, 10002067652284, .small), (86509, 1, 1925095536342, (.pock 6 [(2, 2, 43254, .small), (3, 5, 47404, .small)]))]))]),
    .skip 2, .comp 145759, .skip 8, .comp 28051, .skip 1, .comp 1409, .skip 8,
    .pr (.pock 2 [(33565109821, 1, 24049304472875, (.pock 2 [(2, 2, 16782554910, .small), (5, 1, 20231112564, .small), (11, 1, 30109689505, .small), (29, 1, 12749243863, .small), (97, 1, 23510191957, .small)]))]),
    .comp 37511, .skip 2, .comp 3761, .skip 5, .comp 227, .skip 1,
    .pr (.pock 2 [(13631706031, 1, 13463219224287, (.pock 2 [(454390201, 1, 13341252681, (.pock 3 [(3, 2, 308522168, .small), (5, 2, 234885833, .small), (11, 1, 98745056, .small), (53, 1, 167316582, .small)]))]))]),
    .skip 2, .comp 4283, .skip 3, .comp 223, .skip 5, .comp 283, .skip 13, .comp 551347, .skip 2,
    .comp 261599867, .skip 3, .comp 1555691, .skip 4, .comp 769,
    .pr (.pock 2 [(259122307, 1, 25374223863723, (.pock 2 [(168043, 1, 182239760, (.pock 2 [(4001, 1, 59677, .small)]))]))]),
    .skip 4, .comp 1889, .skip 3,
    .pr (.pock 5 [(3, 3, 214258181960, .small), (5, 2, 35557669510715, .small), (71317, 1, 45869841359375, (.pock 2 [(283, 1, 20956, .small)]))]),
    .skip 4, .comp 853, .comp 327209, .skip 4, .comp 727, .skip 12, .comp 1051, .skip 1, .comp 7823,
    .skip 3,
    .pr (.pock 2 [(74637254957, 1, 60744010304486, (.pock 2 [(1696301249, 1, 67757647109, (.pock 2 [(26504707, 1, 1612400419, (.pock 2 [(33721, 1, 10044600, (.pock 2 [(281, 1, 23575, .small)]))]))]))]))]),
    .skip 10,
    .pr (.pock 2 [(4338290444377, 1, 56144435767279, (.pock 2 [(2876591, 1, 1385742377836, (.pock 7 [(2, 1, 1438295, .small), (5, 1, 1917736, .small), (307, 1, 2012768, .small)]))]))]),
    .skip 6, .comp 251, .skip 10, .comp 284293, .comp 491, .skip 19, .comp 20240281, .comp 389, .skip 1,
    .comp 40253, .comp 2210107, .skip 4, .comp 321647, .skip 5,
    .pr (.pock 2 [(493618597, 1, 64151076929573, (.pock 2 [(29153, 1, 3856253, (.pock 2 [(911, 1, 20110, .small)]))]))]),
    .skip 15,
    .pr (.pock 2 [(2995539751, 1, 37973345877073, (.pock 7 [(3, 2, 2878905648, .small), (5, 3, 1408201724, .small), (89, 1, 1154608226, .small)]))]),
    .skip 2, .comp 1321, .skip 4, .comp 4908437, .skip 3, .comp 2551, .skip 1, .comp 881, .comp 10687,
    .skip 8, .comp 480383, .skip 8,
    .pr (.pock 2 [(129270161, 1, 26276149154672, (.pock 3 [(2, 4, 64635080, .small), (5, 1, 43882442, .small), (383, 1, 71609594, .small)]))]),
    .skip 13, .comp 3671, .skip 2, .comp 204331, .skip 3, .comp 93497, .skip 4,
    .pr (.pock 2 [(510124547, 1, 63154607322601, (.pock 2 [(167, 1, 461088608, .small), (577, 1, 457195437, .small)]))]),
    .skip 3, .comp 3169, .skip 4, .comp 569, .skip 9,
    .pr (.pock 7 [(2, 3, 34706323555164, .small), (3, 3, 25300128656381, .small), (233161, 1, 17758374199719, (.pock 7 [(2, 3, 116580, .small), (5, 1, 150380, .small), (29, 1, 57058, .small)]))]),
    .skip 8, .comp 307, .skip 4, .comp 523, .skip 2, .comp 1279, .skip 2, .comp 6090479, .skip 5,
    .comp 557, .comp 1549, .skip 4, .comp 23053, .skip 12,
    .pr (.pock 2 [(22337897, 1, 28165476710564, (.pock 3 [(2, 3, 11168948, .small), (7, 1, 265565, .small), (239, 1, 17052275, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(93765649, 1, 12186182606789, (.pock 2 [(1953451, 1, 35219003, (.pock 2 [(1447, 1, 207271, .small)]))]))]),
    .skip 3,
    .pr (.pock 3 [(3, 1, 36077194084956, .small), (5, 1, 55517989191461, .small), (13, 1, 51752687374909, .small), (60289, 1, 24500602081290, (.pock 7 [(2, 7, 30144, .small), (3, 1, 28118, .small)]))]),
    .skip 2, .comp 3115883, .skip 4, .comp 350003, .comp 653, .skip 1,
    .pr (.pock 2 [(17353161777613, 1, 60157627495726, (.pock 2 [(1446096814801, 1, 16751415996802, (.pock 13 [(2, 4, 723048407400, .small), (3, 1, 298516883320, .small), (5, 2, 1007558139190, .small), (11, 1, 1067981431571, .small), (163, 1, 907840994326, .small)]))]))]),
    .skip 2, .comp 4049, .comp 4547, .skip 5, .comp 1163, .skip 4, .comp 1076077, .skip 2, .comp 9689,
    .skip 3, .comp 18539, .skip 4, .comp 449, .comp 211, .skip 4, .comp 629009, .skip 5, .comp 4889,
    .skip 3,
    .pr (.pock 2 [(312669581579, 1, 55517965337536, (.pock 2 [(156334790789, 1, 104223193860, (.pock 2 [(2, 2, 78167395394, .small), (11, 1, 124232713020, .small), (17, 1, 75887270886, .small), (1097, 1, 138317292897, .small)]))]))]),
    .skip 4, .comp 251,
    .pr (.pock 2 [(91797457, 1, 26595530123072, (.pock 5 [(2, 4, 45898728, .small), (3, 1, 79744547, .small), (271, 1, 55852009, .small)]))]),
    .skip 2, .comp 859, .skip 1, .comp 148079, .skip 2, .comp 1801, .skip 5,
    .pr (.pock 2 [(311930503, 1, 16563412893071, (.pock 2 [(3999109, 1, 302628677, (.pock 2 [(9007, 1, 1284952, (.pock 3 [(2, 1, 4503, .small), (3, 1, 6369, .small), (19, 1, 5491, .small)]))]))]))]),
    .skip 5, .comp 1139041, .skip 12, .comp 6899, .skip 2, .comp 457, .skip 8,
    .pr (.pock 11 [(2, 4, 34706323555320, .small), (587, 1, 19918571512156, .small), (9839, 1, 44821214737670, (.pock 2 [(4919, 1, 3280, .small)]))]),
    .skip 7, .comp 2437, .skip 12, .comp 3472933, .skip 7, .comp 13001, .comp 1201, .skip 4, .comp 419,
    .pr (.pock 2 [(2892193629613, 1, 60910494965000, (.pock 2 [(15228163, 1, 1166562682404, (.pock 2 [(3, 4, 14893327, .small), (61, 1, 9296895, .small)]))]))]),
    .skip 1, .comp 2293, .skip 6,
    .pr (.pock 2 [(30048764983, 1, 66782489664311, (.pock 2 [(71, 1, 2192369883, .small), (5923, 1, 10848482834, (.pock 2 [(2, 1, 2961, .small), (3, 2, 4091, .small), (7, 1, 381, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(3, 2, 56678491427754, .small), (157, 1, 49219661416260, .small), (22543, 1, 44696709557377, (.pock 2 [(17, 2, 3819, .small)]))]),
    .skip 2, .comp 2281, .skip 1, .comp 479, .skip 2, .comp 223, .skip 5, .comp 2267, .skip 2,
    .comp 367, .skip 5,
    .pr (.pock 2 [(53, 1, 64515883890429, .small), (172877, 1, 14707182789904, (.pock 2 [(3929, 1, 5925, .small)]))]),
    .skip 14, .comp 3491, .skip 8,
    .pr (.pock 2 [(754485294683, 1, 54349155674201, (.pock 2 [(53891806763, 1, 561523481540, (.pock 2 [(997147, 1, 41726739415, (.pock 2 [(1787, 1, 316476, .small)]))]))]))]),
    .comp 487, .skip 1,
    .pr (.pock 2 [(4958046222203, 1, 44135478542004, (.pock 2 [(2479023111101, 1, 1652682074068, (.pock 2 [(2, 2, 1239511555550, .small), (5, 2, 2240639595507, .small), (73, 1, 1674790796003, .small), (251, 1, 1817964804138, .small)]))]))]),
    .skip 8, .comp 68737, .skip 2, .comp 233, .skip 5, .comp 272131, .comp 375359, .skip 2, .comp 1231,
    .skip 2, .comp 6481, .skip 4, .comp 14591, .skip 12, .comp 753427, .skip 11,
    .pr (.pock 2 [(34845706381, 1, 49906046730247, (.pock 2 [(2, 2, 17422853190, .small), (3, 1, 9113433419, .small), (5, 1, 7961561099, .small), (8093, 1, 71525872, (.pock 2 [(17, 2, 4863, .small)]))]))]),
    .skip 1,
    .pr (.pock 2 [(2, 2, 34706323555478, .small), (47, 1, 45578823539449, .small), (103, 1, 21096826921493, .small), (449, 1, 11602150931484, .small)])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_47 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 47).primeFactorsList.length = 47 :=
  checkBlock_spec (p := 145641330661240035738289) (n := 47) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 331])
    (es := [
    .pr (.pock 2 [(165993456358435039, 1, 87957036452853167854656, (.pock 2 [(5323274909, 1, 68593053951039187, (.pock 2 [(347563, 1, 3687752925, (.pock 2 [(19309, 1, 335629, (.pock 2 [(1609, 1, 17239, .small)]))]))]))]))]),
    .skip 4, .comp 2221, .skip 3, .comp 18230659, .skip 7, .comp 3052073, .skip 2, .comp 2081, .skip 5,
    .comp 194844209107, .skip 3, .comp 881, .skip 1, .comp 337, .skip 6, .comp 15559939, .skip 1,
    .comp 323719652917,
    .pr (.pock 2 [(2083, 1, 117051297489044232175786, .small), (2231943653, 1, 56468340263442662050876, (.pock 2 [(2, 2, 1115971826, .small), (101, 1, 752056452, .small), (211, 1, 1248748482, .small)]))]),
    .skip 1, .comp 4212977,
    .pr (.pock 2 [(8091185036735557541021, 1, 15170103850589789450172, (.pock 2 [(81527, 1, 7810628845056513025645, (.pock 2 [(40763, 1, 27176, (.pock 2 [(229, 1, 20630, .small)]))])), (4727473, 1, 3134148300723599388147, (.pock 5 [(2, 4, 2363736, .small), (149, 1, 2737361, .small)]))]))]),
    .skip 10, .comp 1129, .skip 3, .comp 1868063651, .skip 4,
    .pr (.pock 2 [(190339, 1, 119564304101307104808743, (.pock 2 [(31723, 1, 178254, (.pock 2 [(311, 1, 9772, .small)]))])), (3105499, 1, 45131799052739936690448, (.pock 2 [(11, 1, 2664246, .small), (211, 1, 988783, .small)]))]),
    .skip 6, .comp 2137, .skip 2,
    .pr (.pock 2 [(3, 1, 70999670871785575618668, .small), (7, 1, 101293664658108098615979, .small), (2311, 1, 81039378871089630461872, .small), (11269031, 1, 56344462898068430337253, (.pock 11 [(2, 1, 5634515, .small), (5, 1, 8807485, .small), (541, 1, 8968718, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(1693503844898139950447, 1, 87884906432793733338854, (.pock 2 [(292836788326627, 1, 379789040248927202418, (.pock 2 [(205464031, 1, 267869795842749, (.pock 2 [(3, 1, 196915543, .small), (5, 1, 159976400, .small), (991, 1, 182361346, .small)]))]))]))]),
    .skip 2, .comp 203649007, .skip 5, .comp 257, .comp 1823, .skip 2, .comp 283, .skip 10, .comp 293,
    .skip 3, .comp 9043481, .skip 4, .comp 3181, .skip 3, .comp 631, .skip 1,
    .pr (.pock 2 [(6310282957592722519, 1, 116449632895400897889550, (.pock 2 [(4363957785333833, 1, 3626571746198450625, (.pock 2 [(11933, 1, 1535782673725779, (.pock 2 [(157, 1, 3072, .small)])), (75611, 1, 1719814605878195, (.pock 2 [(7561, 1, 51516, (.pock 13 [(2, 3, 3780, .small), (3, 3, 2087, .small)]))]))]))]))]),
    .skip 5, .comp 2683, .skip 8, .comp 197748569, .skip 14,
    .pr (.pock 2 [(7145754204461, 1, 42046459722248363518677, (.pock 2 [(2, 2, 3572877102230, .small), (5, 1, 2683697222159, .small), (487, 1, 4217361461735, .small), (967, 1, 3775949840185, .small)]))]),
    .skip 2, .comp 86939, .skip 2, .comp 641, .skip 3, .comp 937, .skip 13, .comp 644753,
    .pr (.pock 2 [(2216479681753, 1, 68753418714410917366846, (.pock 2 [(13193331439, 1, 1495637537644, (.pock 2 [(1951099, 1, 12871759537, (.pock 2 [(2, 1, 975549, .small), (3, 1, 551918, .small), (433, 1, 1752877, .small)]))]))]))]),
    .skip 2, .comp 239, .skip 14, .comp 569, .skip 5,
    .pr (.pock 2 [(24273555110206672623113, 1, 4623534306706032880593, (.pock 3 [(2, 3, 12136777555103336311556, .small), (85931, 1, 10232129360246781031860, (.pock 2 [(661, 1, 25780, .small)])), (586319, 1, 1745460035986994391337, (.pock 2 [(4129, 1, 416810, .small)]))]))]),
    .skip 5, .comp 1819759, .skip 5, .comp 2535271, .skip 1, .comp 2858023267637, .skip 5,
    .pr (.pock 2 [(90152367908699609, 1, 124445145476408470780696, (.pock 2 [(662885058152203, 1, 69246833091639145, (.pock 2 [(110480843025367, 1, 336703521601119, (.pock 2 [(11, 1, 29426820985514, .small), (29, 1, 39514166133314, .small), (173, 1, 67033442841220, .small), (1973, 1, 100853866640462, .small)]))]))]))]),
    .skip 6, .comp 19391, .skip 1, .comp 1319, .skip 5, .comp 1419247, .comp 739, .skip 4, .comp 821,
    .comp 279577, .skip 4, .comp 14249, .skip 21, .comp 241, .skip 1,
    .pr (.pock 2 [(2, 2, 72820665330620017869410, .small), (5, 1, 12740255672913043789427, .small), (1091, 1, 103278359843030063366313, .small), (19707341, 1, 71336303198407253331792, (.pock 2 [(12473, 1, 8158054, (.pock 2 [(1559, 1, 2837, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(19, 1, 75775733469274942691741, .small), (23, 1, 15631077263782980715291, .small), (1122713153, 1, 103651316025709731956113, (.pock 2 [(1594763, 1, 452693615, (.pock 2 [(2, 1, 797381, .small), (13, 1, 335136, .small), (83, 1, 1134179, .small)]))]))]),
    .skip 2, .comp 5827, .skip 2, .comp 29821718501, .comp 679907, .skip 2, .comp 7813849, .skip 7,
    .pr (.pock 2 [(1651973987219437351, 1, 61298309831927793876150, (.pock 2 [(9850231709, 1, 272430911758903338, (.pock 2 [(2, 2, 4925115854, .small), (43, 1, 894418670, .small), (1481, 1, 3523749244, .small)]))]))]),
    .skip 2, .comp 3559, .comp 276581, .skip 2, .comp 6547, .skip 1, .comp 2872433, .skip 2,
    .comp 407065411, .comp 1951, .skip 10, .comp 6053, .skip 5, .comp 613, .skip 6, .comp 445561433,
    .skip 14, .comp 19210430341, .skip 1, .comp 35548151, .comp 389, .skip 2, .comp 253679, .skip 11,
    .pr (.pock 2 [(2, 1, 72820665330620017869501, .small), (233, 1, 118807787981514223351741, .small), (3557, 1, 133365627627900941639051, .small), (419317, 1, 50463284523941041666360, (.pock 2 [(2, 2, 209658, .small), (3, 1, 31084, .small), (83, 1, 257351, .small)]))]),
    .skip 11, .comp 337, .skip 1, .comp 12671, .skip 2, .comp 607001, .skip 2, .comp 267403, .skip 6,
    .comp 5059, .skip 2, .comp 997, .skip 1, .comp 24466383167, .comp 27230103067, .skip 11,
    .comp 867829, .skip 1, .comp 577, .comp 1416754159, .skip 4, .comp 8807, .skip 5, .comp 2314373,
    .comp 229, .skip 1, .comp 1549, .comp 25703, .skip 1, .comp 617327, .skip 3, .comp 496623089,
    .skip 10, .comp 277, .skip 6, .comp 659, .skip 1,
    .pr (.pock 2 [(2, 2, 72820665330620017869590, .small), (5, 1, 118574110484358494497957, .small), (7, 1, 50053573893361489458167, .small), (9679, 1, 82863415548507183236449, (.pock 2 [(1613, 1, 1690, .small)])), (500719, 1, 130686716584671473029006, (.pock 2 [(4909, 1, 172950, .small)]))]),
    .skip 8,
    .pr (.pock 2 [(11072018447714766287, 1, 29718154659124342627999, (.pock 5 [(2, 1, 5536009223857383143, .small), (17, 2, 3192012128285387704, .small), (241, 1, 4201627361071391461, .small), (28123, 1, 6580075936746600156, (.pock 2 [(2, 1, 14061, .small), (3, 1, 5009, .small), (43, 1, 15845, .small)]))]))]),
    .skip 6,
    .pr (.pock 2 [(568387465700526217, 1, 84121630444578335393512, (.pock 2 [(11103052541423, 1, 508925380609378777, (.pock 2 [(6104261, 1, 5153332003877, (.pock 2 [(37, 1, 3449144, .small), (73, 1, 1265401, .small)]))]))]))]),
    .skip 4,
    .pr (.pock 2 [(1764109240306693909, 1, 101920683595158776887943, (.pock 2 [(2, 2, 882054620153346954, .small), (3, 1, 1605634687129664351, .small), (151, 1, 270990050165505992, .small), (1908031, 1, 416119671406217704, (.pock 2 [(63601, 1, 773472, (.pock 7 [(2, 4, 31800, .small), (5, 2, 17153, .small)]))]))]))]),
    .skip 6, .comp 347, .skip 1, .comp 271, .skip 12, .comp 281, .skip 5, .comp 13751, .skip 1,
    .comp 439, .skip 2, .comp 183577, .comp 16436120147, .skip 2, .comp 65366714939, .skip 2,
    .pr (.pock 2 [(8843774469767, 1, 51666652029273440514559, (.pock 2 [(45586466339, 1, 508223830095, (.pock 2 [(171377693, 1, 16290998044, (.pock 2 [(27803, 1, 82666766, (.pock 2 [(13901, 1, 9268, (.pock 2 [(139, 1, 436, .small)]))]))]))]))]))]),
    .skip 7, .comp 419, .skip 6, .comp 1621, .skip 7, .comp 20551, .skip 3, .comp 673593042281, .skip 1,
    .pr (.pock 2 [(410569266397, 1, 53458768854253696357641, (.pock 2 [(53, 1, 138737809426, .small), (547, 1, 49801113938, .small), (757, 1, 102939852874, .small)]))]),
    .comp 797, .skip 1, .comp 71333, .skip 2, .comp 223, .skip 6, .comp 181569544477, .skip 10,
    .pr (.pock 2 [(28846996378756579, 1, 124780445589781773585574, (.pock 2 [(3, 2, 10508400732426667, .small), (11, 1, 10167501755053756, .small), (113, 1, 26819259168609443, .small), (49613, 1, 20627459126634776, (.pock 2 [(2, 2, 24806, .small), (79, 1, 8375, .small)]))]))]),
    .skip 5, .comp 103857959, .skip 2, .comp 1893478931, .skip 2, .comp 3343, .skip 3,
    .pr (.pock 2 [(1047706394700283, 1, 74169689360183165215424, (.pock 3 [(2, 1, 523853197350141, .small), (3, 1, 220415720158864, .small), (691, 1, 448129303191577, .small), (14627, 1, 58918022424227, (.pock 2 [(2, 1, 7313, .small), (71, 1, 1662, .small)]))]))]),
    .skip 4, .comp 142151, .skip 3, .comp 3907, .skip 1, .comp 1706510287, .skip 3, .comp 599, .skip 2,
    .pr (.pock 2 [(33902900929741, 1, 144966629395427378333182, (.pock 2 [(565048348829, 1, 7048474655046, (.pock 2 [(1587214463, 1, 455818053239, (.pock 2 [(1031999, 1, 620513235, (.pock 11 [(2, 1, 515999, .small), (11, 1, 878954, .small), (61, 1, 248113, .small)]))]))]))]))]),
    .skip 2, .comp 19603, .skip 1, .comp 133571, .skip 5, .comp 425454817, .comp 2297, .skip 8,
    .pr (.pock 2 [(24273555110206672623253, 1, 53170644527119378127126, (.pock 2 [(158812613581211383, 1, 2456812931866265279688, (.pock 2 [(2036059148477069, 1, 44724382727673331, (.pock 12 [(2, 2, 1018029574238534, .small), (11, 1, 16546023681667, .small), (13, 1, 574550158259977, .small), (31, 1, 2699685027671, .small), (41, 1, 1356396418671910, .small), (89, 1, 389376111472132, .small)]))]))]))]),
    .skip 5, .comp 557, .skip 5, .comp 20736407, .skip 1, .comp 12312193, .comp 401, .skip 1,
    .comp 83257, .skip 8, .comp 1063, .comp 9349, .skip 1,
    .pr (.pock 2 [(727926567283, 1, 124999550997876374815413, (.pock 2 [(178151387, 1, 360268338584, (.pock 2 [(7, 1, 95667564, .small), (3257, 1, 87099636, .small)]))]))]),
    .skip 2, .comp 7920713, .skip 2, .comp 129707, .comp 7229, .skip 2, .comp 11236349, .skip 10,
    .comp 5033759, .skip 6, .comp 67495202701, .skip 2,
    .pr (.pock 2 [(2697061678911852513697, 1, 70561258092969308017850, (.pock 5 [(2, 5, 1348530839455926256848, .small), (3, 2, 184445193065961912734, .small), (29, 1, 2491540797542111744888, .small), (347, 1, 1122796835434353499112, .small), (136303, 1, 1380566383737592792903, (.pock 2 [(22717, 1, 108177, (.pock 2 [(631, 1, 9265, .small)]))]))]))]),
    .skip 8, .comp 5111601433, .skip 10, .comp 1213, .skip 8, .comp 196597, .comp 569209, .skip 1,
    .comp 35407, .skip 2, .comp 1305850307, .skip 5, .comp 3733, .skip 8, .comp 701, .skip 6,
    .comp 642428279, .skip 2, .comp 4001, .skip 5, .comp 3137, .skip 4, .comp 241, .comp 271, .skip 8,
    .comp 16319, .skip 2, .comp 1223, .skip 1, .comp 2981581, .comp 8117, .skip 4,
    .pr (.pock 2 [(1025643173670704477041, 1, 8845031858694170700105, (.pock 2 [(20974606858643, 1, 689858560517148484680, (.pock 2 [(2, 1, 10487303429321, .small), (367, 1, 2014137671292, .small), (8387, 1, 20137673933501, (.pock 2 [(599, 1, 429, .small)]))]))]))]),
    .skip 6, .comp 91259873, .skip 4, .comp 443, .comp 2521, .skip 1, .comp 857, .skip 11,
    .comp 97642614521, .skip 2, .comp 58448584813, .skip 2, .comp 1483, .skip 14, .comp 2459311,
    .comp 503, .skip 2, .comp 14951, .skip 4,
    .pr (.pock 2 [(670589690429, 1, 42811568929148646568278, (.pock 2 [(584137361, 1, 118797795181, (.pock 2 [(7301717, 1, 561125732, (.pock 2 [(1825429, 1, 3407468, (.pock 2 [(13829, 1, 1323408, (.pock 2 [(3457, 1, 922, .small)]))]))]))]))]))]),
    .pr (.pock 2 [(1427, 1, 17641124983199183075044, .small), (2417, 1, 80752943581995436767846, .small), (227159, 1, 96631204195774554409591, (.pock 2 [(2143, 1, 202295, .small)]))]),
    .skip 5,
    .pr (.pock 2 [(1015272580027, 1, 50234349438054376797043, (.pock 2 [(2317973927, 1, 148619193737, (.pock 2 [(2419597, 1, 886765997, (.pock 2 [(67211, 1, 1805929, (.pock 2 [(5, 1, 65773, .small), (11, 1, 40075, .small), (13, 1, 60594, .small)]))]))]))]))]),
    .skip 13,
    .pr (.pock 2 [(7, 1, 139196537299871249073677, .small), (509, 1, 65056937898556975997769, .small), (751, 1, 65134995123207682090471, .small), (330227, 1, 46949019425219793078188, (.pock 2 [(977, 1, 117830, .small)]))]),
    .comp 80749, .skip 4, .comp 6349961, .comp 1873, .skip 4, .comp 257, .skip 2,
    .pr (.pock 2 [(31041084669317, 1, 76675892330453881650491, (.pock 2 [(7760271167329, 1, 14485839512348, (.pock 2 [(1879910651, 1, 4868838467289, (.pock 3 [(5, 2, 1651648011, .small), (149, 1, 284468147, .small), (167, 1, 1854133881, .small)]))]))]))]),
    .comp 317, .skip 2,
    .pr (.pock 2 [(244354487549699, 1, 27315103473844836390103, (.pock 2 [(318558979, 1, 166537738962561, (.pock 2 [(3, 2, 259655723, .small), (19, 1, 128921476, .small), (113, 1, 28524355, .small)]))]))]),
    .skip 1, .comp 331, .skip 8, .comp 229, .skip 3,
    .pr (.pock 3 [(2, 1, 72820665330620017870023, .small), (3, 1, 38588488174670409866056, .small), (479, 1, 121002968138720818704055, .small), (239999401, 1, 124158474336071433814813, (.pock 3 [(3, 2, 149256421, .small), (5, 2, 132951357, .small), (151, 1, 230003243, .small)]))]),
    .skip 1, .comp 487, .skip 3,
    .pr (.pock 2 [(24273555110206672623343, 1, 11558835766765082201592, (.pock 2 [(2315713437371, 1, 8953704015126623535391, (.pock 2 [(1038436519, 1, 634082141398, (.pock 2 [(7, 2, 655656328, .small), (47, 1, 190717201, .small), (223, 1, 391954930, .small)]))]))]))]),
    .skip 5, .comp 239, .skip 4, .comp 521, .skip 3, .comp 311, .skip 1, .comp 77643406567, .skip 3,
    .comp 1267663, .skip 5, .comp 348038137, .skip 13, .comp 366881, .comp 307083013, .skip 7,
    .comp 7132441117, .skip 14, .comp 4481, .comp 2011, .skip 2,
    .pr (.pock 2 [(949867539139, 1, 51355286986593536634841, (.pock 2 [(66713551, 1, 947868100416, (.pock 2 [(14347, 1, 57326648, (.pock 2 [(797, 1, 4370, .small)]))]))]))]),
    .skip 1, .comp 3731385577, .comp 263, .skip 1, .comp 218749, .skip 6,
    .pr (.pock 2 [(192083208911978101, 1, 99522959144110339134949, (.pock 2 [(640277363039927, 1, 50291727686400667, (.pock 2 [(320138681519963, 1, 213425787679976, (.pock 2 [(8405678767, 1, 270585203930815, (.pock 2 [(4504651, 1, 8273308138, (.pock 3 [(3, 1, 1402739, .small), (5, 2, 1853690, .small), (59, 1, 1589580, .small)]))]))]))]))]))]),
    .skip 4, .comp 15537803, .skip 5, .comp 3359, .skip 2, .comp 293, .skip 3, .comp 2952479, .skip 2,
    .comp 241, .skip 1, .comp 1019, .comp 1452647137, .skip 5,
    .pr (.pock 2 [(41850957086563228661, 1, 54242170232928433708328, (.pock 2 [(69959140594703, 1, 13921685465879803687, (.pock 2 [(4297, 1, 42359442676621, .small), (16139, 1, 35426128957754, (.pock 2 [(8069, 1, 5380, (.pock 2 [(2017, 1, 538, .small)]))]))]))]))]),
    .skip 7, .comp 1413390877, .skip 2, .comp 691, .skip 6, .comp 6079, .skip 7, .comp 48947, .skip 11,
    .pr (.pock 2 [(5201476095044286990727, 1, 123844856476923073347512, (.pock 2 [(327673, 1, 3003665611021503773498, (.pock 5 [(3, 3, 108719, .small), (37, 1, 260859, .small)])), (923179, 1, 1523119458646887045955, (.pock 3 [(2, 1, 461589, .small), (3, 1, 26667, .small), (251, 1, 625278, .small)]))]))]),
    .skip 5,
    .pr (.pock 2 [(9102583166327502233773, 1, 59472154571228268809766, (.pock 2 [(2, 2, 4551291583163751116886, .small), (3, 1, 8999251852084804425591, .small), (13, 1, 4112375472306374223970, .small), (331, 1, 8906111951628729755459, .small), (1447, 1, 4049237634780187499345, .small), (1453, 1, 8652759593024083068869, .small)]))]),
    .skip 8,
    .pr (.pock 2 [(604697427481211, 1, 15081835736777790718611, (.pock 2 [(285656383, 1, 59485227700787, (.pock 2 [(3, 4, 279415167, .small), (11, 1, 215248522, .small), (31, 1, 106793674, .small)]))]))]),
    .comp 941, .skip 8,
    .pr (.pock 2 [(140309567111021229037, 1, 136348530107646302199378, (.pock 2 [(99356232727, 1, 56273488644525103352, (.pock 2 [(324693571, 1, 38865070378, (.pock 2 [(373211, 1, 243442863, (.pock 2 [(37321, 1, 50710, (.pock 2 [(311, 1, 20191, .small)]))]))]))]))]))]),
    .skip 7,
    .pr (.pock 2 [(7169828509681, 1, 16750945755752626257367, (.pock 2 [(113590439, 1, 2013413313972, (.pock 2 [(4368863, 1, 78457323, (.pock 2 [(9539, 1, 3993633, (.pock 2 [(251, 1, 4660, .small)]))]))]))]))]),
    .skip 2, .comp 396711481, .skip 9, .comp 587, .skip 8, .comp 1361, .skip 2, .comp 1511, .skip 8,
    .comp 563, .skip 7, .comp 6359, .comp 421, .skip 4,
    .pr (.pock 2 [(231347839292619677, 1, 58076606199769897124547, (.pock 2 [(309288555204037, 1, 67285310012050889, (.pock 2 [(1120610707261, 1, 45670184860991, (.pock 2 [(6042331, 1, 390497289778, (.pock 5 [(3, 3, 2271373, .small), (7, 1, 1970537, .small), (23, 1, 328509, .small)]))]))]))]))]),
    .skip 3, .comp 4817, .skip 4, .comp 673, .comp 383, .skip 8, .comp 6886236283, .skip 1,
    .comp 295201, .comp 863, .skip 1,
    .pr (.pock 2 [(8450814126798191699, 1, 117093574125186082528751, (.pock 2 [(6841614541, 1, 7779349527366818688, (.pock 2 [(590813, 1, 176448997, (.pock 2 [(147703, 1, 512038, (.pock 5 [(2, 1, 73851, .small), (3, 1, 18679, .small), (103, 1, 64270, .small)]))]))]))]))]),
    .skip 6, .comp 3581, .skip 13, .comp 6222959, .skip 3, .comp 379, .skip 1, .comp 233679991,
    .comp 811, .skip 1, .comp 17539, .skip 2, .comp 233, .skip 2, .comp 466153, .comp 11927, .skip 8,
    .comp 571, .skip 1, .comp 211, .skip 9, .comp 331, .skip 4, .comp 3967, .skip 11, .comp 3319,
    .skip 6, .comp 1999, .skip 2, .comp 1613, .skip 2, .comp 6551, .skip 1, .comp 189391, .skip 5,
    .comp 409954981309, .comp 76961, .skip 7, .comp 1597, .comp 3690280753, .skip 5, .comp 5586967,
    .skip 4, .comp 643, .comp 829, .skip 4,
    .pr (.pock 2 [(2799666819787, 1, 59588764690635963258871, (.pock 2 [(466611136631, 1, 488830714566, (.pock 2 [(5, 1, 422894575146, .small), (41, 1, 249647723519, .small), (53, 1, 67330591592, .small), (103, 1, 40392899180, .small)]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_48 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 48).primeFactorsList.length = 48 :=
  checkBlock_spec (p := 951444061901273) (n := 48) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 59])
    (es := [
    .pr (.pock 2 [(205324123, 1, 713867821807041, (.pock 2 [(34220687, 1, 153178314, (.pock 2 [(17110343, 1, 11406896, (.pock 2 [(8555171, 1, 5703448, (.pock 2 [(65809, 1, 7701169, (.pock 2 [(457, 1, 486, .small)]))]))]))]))]))]),
    .skip 2, .comp 317, .skip 3,
    .pr (.pock 2 [(2599573939621, 1, 324096233805988, (.pock 2 [(6454079, 1, 2202379653125, (.pock 2 [(3227039, 1, 2151360, (.pock 2 [(23, 1, 1646579, .small), (31, 2, 289772, .small)]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(246810103, 1, 434546984548827, (.pock 2 [(23227, 1, 215721129, (.pock 3 [(2, 1, 11613, .small), (3, 1, 7925, .small), (7, 2, 13803, .small)]))]))]),
    .skip 4, .comp 424351, .skip 8, .comp 502409, .comp 1841089, .skip 2, .comp 2982121, .skip 4,
    .comp 2777, .skip 11, .comp 271, .skip 2, .comp 2927,
    .pr (.pock 2 [(2332142221, 1, 155634470340807, (.pock 6 [(2, 2, 1166071110, .small), (3, 1, 1257130784, .small), (5, 1, 987204206, .small), (1787, 1, 1349631386, .small)]))]),
    .skip 5, .comp 11001769, .skip 8,
    .pr (.pock 2 [(14548074341, 1, 258048909975779, (.pock 2 [(7202017, 1, 8703863349, (.pock 5 [(2, 5, 3601008, .small), (3, 2, 5988480, .small), (17, 1, 2891322, .small)]))]))]),
    .skip 2, .comp 401, .skip 2,
    .pr (.pock 2 [(532127551399, 1, 669349321565875, (.pock 2 [(3, 1, 8936692647, .small), (254083, 1, 183924753210, (.pock 2 [(17, 1, 247583, .small), (47, 1, 144111, .small)]))]))]),
    .skip 7, .comp 1429, .skip 8, .comp 751, .skip 6,
    .pr (.pock 2 [(2, 2, 475722030950730, .small), (3, 2, 197961660087832, .small), (5, 1, 662402663019554, .small), (73, 1, 888430343449016, .small), (3011, 1, 815533160337167, .small)]),
    .skip 2,
    .pr (.pock 2 [(729320693, 1, 939105370908388, (.pock 2 [(182330173, 1, 632077934, (.pock 2 [(5064727, 1, 120843376, (.pock 2 [(844121, 1, 160785, (.pock 3 [(2, 3, 422060, .small), (5, 1, 589931, .small), (47, 1, 308626, .small)]))]))]))]))]),
    .skip 1, .comp 526859, .skip 3,
    .pr (.pock 2 [(3, 8, 753168133905817, .small), (35099, 1, 57983429115712, (.pock 2 [(2, 1, 17549, .small), (7, 1, 5874, .small), (23, 1, 1944, .small)]))]),
    .skip 5,
    .pr (.pock 2 [(31714802063383, 1, 759320689775349, (.pock 2 [(24047899, 1, 20671318711007, (.pock 2 [(5669, 1, 14216420, (.pock 2 [(109, 1, 2590, .small)]))]))]))]),
    .skip 2, .comp 1597, .skip 7, .comp 1164817, .skip 11, .comp 7351, .comp 21910193, .skip 5,
    .comp 1279, .skip 8, .comp 829, .skip 5, .comp 229, .skip 13, .comp 3181, .skip 3, .comp 233,
    .skip 1,
    .pr (.pock 2 [(357685737557, 1, 66452630625071, (.pock 2 [(2, 2, 178842868778, .small), (7, 1, 190290489616, .small), (79, 1, 207938859880, .small), (661, 1, 12622369916, .small)]))]),
    .skip 3, .comp 65011, .skip 10, .comp 1049,
    .pr (.pock 2 [(44239031, 1, 718423779937387, (.pock 3 [(11, 1, 42508259, .small), (19, 1, 39051998, .small), (61, 1, 11635822, .small)]))]),
    .skip 2, .comp 2521, .skip 10, .comp 509, .skip 2, .comp 251, .comp 748331, .skip 1, .comp 1061,
    .skip 2, .comp 2441, .comp 2569393, .skip 7,
    .pr (.pock 2 [(22248715319, 1, 335654749857742, (.pock 2 [(61, 1, 9250846502, .small), (113, 1, 13805350447, .small), (163, 1, 4844844744, .small)]))]),
    .comp 1303, .skip 5, .comp 1879, .skip 2, .comp 1033, .skip 1, .comp 2873069,
    .pr (.pock 2 [(44705671, 1, 670556997031003, (.pock 2 [(5, 1, 37902927, .small), (19, 1, 14919262, .small), (107, 1, 18337759, .small)]))]),
    .skip 8, .comp 269, .skip 4, .comp 9743, .skip 5, .comp 239, .skip 2, .comp 227, .skip 6,
    .comp 33619, .skip 1, .comp 1854763, .skip 2, .comp 28619, .skip 2,
    .pr (.pock 2 [(51195553, 1, 248625461067986, (.pock 2 [(13007, 1, 38672172, (.pock 2 [(929, 1, 7956, .small)]))]))]),
    .skip 11, .comp 2153201, .skip 2, .comp 474815371, .skip 9,
    .pr (.pock 2 [(79287005158489, 1, 420772941661608, (.pock 2 [(53293733, 1, 5801166956465, (.pock 2 [(13323433, 1, 46187902, (.pock 2 [(555143, 1, 3169584, (.pock 2 [(2087, 1, 489424, .small)]))]))]))]))]),
    .skip 1, .comp 277, .skip 3, .comp 1823, .skip 4, .comp 21678329, .skip 2, .comp 142864853, .skip 2,
    .comp 7039, .skip 9,
    .pr (.pock 2 [(16567, 1, 320614668388296, (.pock 2 [(251, 1, 9688, .small)])), (476891, 1, 388898925749158, (.pock 2 [(2, 1, 238445, .small), (5, 1, 45336, .small), (103, 1, 306066, .small)]))]),
    .skip 7, .comp 14921953, .comp 64874387, .skip 2,
    .pr (.pock 2 [(3109294319941, 1, 311071613286045, (.pock 2 [(3, 2, 1603129933304, .small), (37, 1, 2928448938789, .small), (107, 1, 3107656893971, .small), (157, 1, 846623868830, .small)]))]),
    .skip 5, .comp 1439, .skip 4, .comp 1747, .skip 8,
    .pr (.pock 2 [(8395637911, 1, 721264073532639, (.pock 2 [(3, 1, 7412545018, .small), (5, 1, 5163979067, .small), (11, 1, 166627825, .small), (599, 1, 8378944785, .small)]))]),
    .skip 6,
    .pr (.pock 3 [(5, 3, 840612418232347, .small), (19, 1, 65944686005794, .small), (89, 1, 641345238505507, .small), (2609, 1, 367451463547163, .small)]),
    .skip 2, .comp 223, .skip 1,
    .pr (.pock 2 [(1483, 1, 158290589435823, .small), (23227, 1, 893700958030688, (.pock 3 [(2, 1, 11613, .small), (3, 1, 7925, .small), (7, 2, 13803, .small)]))]),
    .skip 8,
    .pr (.pock 2 [(2, 2, 475722030951014, .small), (2003, 1, 236774363611004, .small), (7103, 1, 427641073234175, (.pock 5 [(2, 1, 3551, .small), (53, 1, 5310, .small)]))]),
    .skip 21, .comp 18679, .skip 1, .comp 36947, .skip 6,
    .pr (.pock 2 [(10571600687801, 1, 602680295741084, (.pock 2 [(5, 2, 3011507556129, .small), (89, 1, 10390223670439, .small), (2609, 1, 3387180314903, .small)]))]),
    .skip 2, .comp 1283, .skip 1, .comp 419, .skip 2, .comp 1499, .comp 4831, .skip 4, .comp 305143,
    .skip 3, .comp 96431, .skip 10,
    .pr (.pock 2 [(6992004923, 1, 418503545508605, (.pock 2 [(2, 1, 3496002461, .small), (7, 4, 2431772278, .small), (23, 1, 6236655989, .small)]))]),
    .comp 331, .skip 13, .comp 516449,
    .pr (.pock 2 [(22882252571, 1, 501485019684181, (.pock 2 [(2, 1, 11441126285, .small), (5, 1, 16994567400, .small), (83, 1, 12241962479, .small), (277, 1, 19272573907, .small)]))]),
    .skip 7, .comp 313, .skip 11, .comp 883, .comp 31259, .skip 4,
    .pr (.pock 2 [(85371917, 1, 616510283093588, (.pock 2 [(435571, 1, 38952543, (.pock 2 [(14519, 1, 150887, (.pock 13 [(2, 1, 7259, .small), (7, 1, 4315, .small), (17, 1, 7766, .small)]))]))]))]),
    .skip 2, .comp 443, .comp 25997, .skip 4, .comp 853,
    .pr (.pock 2 [(460909327, 1, 676195178900724, (.pock 2 [(76818221, 1, 343852990, (.pock 2 [(3840911, 1, 59880154, (.pock 2 [(7247, 1, 801470, (.pock 2 [(3623, 1, 2416, .small)]))]))]))]))]),
    .skip 2, .comp 983, .skip 8, .comp 8542421, .skip 1,
    .pr (.pock 3 [(2, 3, 475722030951140, .small), (5, 1, 565304523992802, .small), (2830559, 1, 420437472268426, (.pock 2 [(34519, 1, 2426086, (.pock 2 [(523, 1, 18583, .small)]))]))]),
    .skip 2, .comp 12645271,
    .pr (.pock 2 [(611273053, 1, 441941298712517, (.pock 2 [(1306139, 1, 425472613, (.pock 2 [(2, 1, 653069, .small), (659, 1, 794993, .small)]))]))]),
    .skip 8, .comp 1579, .skip 4, .comp 139981,
    .pr (.pock 2 [(281, 1, 327776664223350, .small), (1361, 1, 877886796055359, .small), (1607, 1, 672389484899104, .small)]),
    .skip 16, .comp 71039, .skip 11, .comp 22484513, .skip 6, .comp 311, .skip 5, .comp 1451, .skip 4,
    .pr (.pock 2 [(13, 1, 10410418563212, .small), (4170193, 1, 169957772234753, (.pock 5 [(2, 4, 2085096, .small), (13, 1, 2868661, .small), (41, 1, 2309923, .small)]))]),
    .skip 2, .comp 44131, .skip 5, .comp 257, .skip 5, .comp 139999, .skip 2, .comp 6653, .skip 5,
    .comp 12149, .comp 37616659, .skip 2,
    .pr (.pock 2 [(43114195301, 1, 536282566583427, (.pock 2 [(2, 2, 21557097650, .small), (5, 2, 11392841151, .small), (11, 1, 18516035464, .small), (281, 1, 16224144823, .small)]))]),
    .skip 4, .comp 99289, .skip 3, .comp 18215497, .skip 2, .comp 8509513, .skip 1, .comp 229, .skip 6,
    .comp 33023, .skip 7,
    .pr (.pock 2 [(475722030951263, 1, 317148020634176, (.pock 5 [(2, 1, 237861015475631, .small), (1619, 1, 170907901816781, .small), (7993, 1, 43859078470945, (.pock 5 [(2, 3, 3996, .small), (3, 3, 1081, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(1138090983137, 1, 237803687298969, (.pock 2 [(547, 1, 785549911471, .small), (6829, 1, 508891985931, (.pock 2 [(569, 1, 2845, .small)]))]))]),
    .skip 6, .comp 317, .skip 2, .comp 449, .skip 1, .comp 1129, .skip 2, .comp 60793, .skip 2,
    .pr (.pock 3 [(2, 3, 475722030951284, .small), (269, 1, 843282549604887, .small), (31891, 1, 632644898976927, (.pock 2 [(1063, 1, 27845, .small)]))]),
    .skip 6, .comp 521, .skip 8, .comp 7717, .skip 4, .comp 1229, .skip 2, .comp 1396259, .skip 5,
    .comp 1608443, .skip 5, .comp 499, .skip 2,
    .pr (.pock 2 [(13, 2, 453743174370229, .small), (23, 1, 643344293574991, .small), (67, 1, 885238597565693, .small), (1093, 1, 391709932169297, .small)]),
    .skip 6, .comp 19211, .skip 2, .comp 2166919, .skip 1, .comp 9173, .skip 3,
    .pr (.pock 2 [(1216067687, 1, 498136170303340, (.pock 2 [(181, 1, 1060205884, .small), (1321, 1, 658065910, .small)]))]),
    .skip 20, .comp 1697, .skip 2, .comp 24889, .skip 1, .comp 9769, .skip 5, .comp 631, .skip 12,
    .comp 3023, .skip 1,
    .pr (.pock 2 [(34180344227, 1, 872028354521398, (.pock 2 [(7, 1, 9694392725, .small), (32323, 1, 19027025893, (.pock 2 [(5387, 1, 24114, (.pock 2 [(2693, 1, 1796, .small)]))]))]))]),
    .skip 3, .comp 17269781, .skip 4, .comp 11736223, .comp 4816531, .skip 13, .comp 1193, .comp 313,
    .skip 1, .comp 421, .skip 2, .comp 403681, .skip 2,
    .pr (.pock 2 [(3905988283, 1, 17416272908722, (.pock 2 [(3, 2, 653045297, .small), (31, 1, 3255487774, .small), (757, 1, 1741757396, .small)]))]),
    .skip 8,
    .pr (.pock 2 [(22381, 1, 553560474504683, (.pock 2 [(373, 1, 13426, .small)])), (86533, 1, 303853709542093, (.pock 2 [(7211, 1, 22357, (.pock 2 [(103, 1, 205, .small)]))]))]),
    .skip 2, .comp 409, .skip 2,
    .pr (.pock 2 [(117498727, 1, 597596912429469, (.pock 2 [(30937, 1, 51793718, (.pock 2 [(1289, 1, 10222, .small)]))]))]),
    .pr (.pock 2 [(328164503, 1, 503681116808869, (.pock 2 [(777641, 1, 269399014, (.pock 2 [(19441, 1, 699172, (.pock 2 [(3, 5, 19360, .small)]))]))]))]),
    .skip 2, .comp 3581, .skip 2,
    .pr (.pock 2 [(3, 3, 392969801024158, .small), (571, 1, 765712207813531, .small), (21569, 1, 868590185037441, (.pock 2 [(337, 1, 15567, .small)]))]),
    .skip 2, .comp 503, .skip 8, .comp 1663, .skip 1, .comp 619, .comp 2111, .skip 11,
    .pr (.pock 2 [(23305997989, 1, 132317806579442, (.pock 6 [(2, 2, 11652998994, .small), (3, 2, 6257099367, .small), (7, 5, 782728192, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(308507747, 1, 83199307103867, (.pock 2 [(384673, 1, 147001481, (.pock 2 [(4007, 1, 112890, .small)]))]))]),
    .skip 5, .comp 2069, .skip 2,
    .pr (.pock 2 [(13, 1, 611782875839606, .small), (53, 1, 627547545750868, .small), (92779, 1, 52530012997744, (.pock 2 [(47, 2, 24467, .small)]))]),
    .skip 3, .comp 1621, .skip 2, .comp 641, .skip 1, .comp 1069, .skip 11, .comp 587, .comp 139091,
    .skip 7, .comp 307, .comp 991, .skip 5, .comp 103123, .skip 4, .comp 1999, .skip 6,
    .pr (.pock 5 [(2, 4, 475722030951528, .small), (197, 1, 944314661145828, .small), (24439, 1, 594049056173318, (.pock 2 [(4073, 1, 14741, .small)]))]),
    .skip 1,
    .pr (.pock 2 [(2, 2, 475722030951530, .small), (5, 1, 458722178142239, .small), (11, 1, 249884934673724, .small), (23, 1, 690637938699941, .small), (11279, 1, 397810229291005, (.pock 2 [(5639, 1, 3760, (.pock 2 [(2819, 1, 1880, .small)]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_49 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 49).primeFactorsList.length = 49 :=
  checkBlock_spec (p := 320050543209673650684971) (n := 49) (factors := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 7, 13])
    (es := [
    .pr (.pock 2 [(2909550392815215006227, 1, 212532881351181766220908, (.pock 2 [(97, 1, 884597968838793444566, .small), (463, 1, 1141330513501092687337, .small), (14674579, 1, 2100504048913912810135, (.pock 2 [(2445763, 1, 5357386, (.pock 2 [(37057, 1, 1632324, (.pock 2 [(193, 1, 35899, .small)]))]))]))]))]),
    .skip 2, .comp 1772713,
    .pr (.pock 2 [(1441669113557088516599, 1, 50761655893624115220353, (.pock 2 [(137, 1, 1053126624899632201239, .small), (461, 1, 857705265526474239752, .small), (2543, 1, 1146230161824641338599, .small), (4001, 1, 713605553062423339235, .small)]))]),
    .skip 13,
    .pr (.pock 2 [(15007528050720887681, 1, 271035551781450169897282, (.pock 2 [(326232454253, 1, 244145359832539635, (.pock 2 [(839, 1, 138305609795, .small), (4993, 1, 16683140112, .small)]))]))]),
    .comp 659, .skip 4, .comp 45853, .skip 3, .comp 13907, .skip 2, .comp 673, .skip 1,
    .pr (.pock 2 [(48189249351917, 1, 208852299538207129617033, (.pock 2 [(1296385703, 1, 37878171414367, (.pock 2 [(101, 1, 708598544, .small), (569, 1, 178166269, .small)]))]))]),
    .comp 50303634037, .skip 1, .comp 4129, .skip 2, .comp 307, .skip 5, .comp 110050393, .comp 5261,
    .skip 1, .comp 853, .skip 5,
    .pr (.pock 13 [(2, 1, 160025271604836825342539, .small), (19, 2, 150986861677089609722695, .small), (1104222923, 1, 174956568449413781014654, (.pock 2 [(50191951, 1, 832271464, (.pock 3 [(3, 1, 27818967, .small), (5, 2, 42982783, .small), (101, 1, 9494592, .small)]))]))]),
    .comp 346831, .skip 8,
    .pr (.pock 2 [(104797165425564391187, 1, 59430683409688586650137, (.pock 2 [(100101025896649, 1, 31077027365027668107, (.pock 11 [(2, 3, 50050512948324, .small), (7, 1, 98277569445640, .small), (19, 1, 85657817475475, .small), (113, 1, 2863046971497, .small), (241, 1, 56907501244936, .small)]))]))]),
    .skip 4, .comp 303491829481, .skip 3, .comp 499, .skip 2, .comp 5839, .skip 7, .comp 61729,
    .comp 1391780947, .skip 2, .comp 6421, .skip 2, .comp 45908881, .skip 2, .comp 569, .skip 4,
    .comp 68245451, .skip 3,
    .pr (.pock 7 [(2, 3, 160025271604836825342588, .small), (3, 1, 2316156654549817923235, .small), (311, 1, 67496092796939416980410, .small), (1487, 1, 291114320143629567379825, .small), (61609, 1, 128535321278442361727823, (.pock 13 [(2, 3, 30804, .small), (3, 1, 54054, .small), (17, 1, 50115, .small)]))]),
    .skip 5, .comp 368239306657, .skip 13, .comp 461, .skip 6,
    .pr (.pock 2 [(9566538142789, 1, 318442582543391939567840, (.pock 2 [(8219777, 1, 6673722928592, (.pock 2 [(64217, 1, 6219842, (.pock 2 [(349, 1, 10240, .small)]))]))]))]),
    .skip 7, .comp 42515736829, .skip 2, .comp 113947, .skip 3, .comp 263, .skip 4, .comp 2008277,
    .skip 3, .comp 8017, .skip 5, .comp 199103, .skip 5, .comp 15083, .skip 4, .comp 3947, .skip 3,
    .comp 894432881, .skip 10, .comp 38085462743, .skip 2, .comp 5419, .comp 937, .skip 4,
    .comp 224911377241, .skip 5, .comp 29303, .skip 8,
    .pr (.pock 3 [(5, 1, 35421755064200087047733, .small), (1061, 1, 288644531568898757375613, .small), (2843, 1, 24247273553470608409819, .small), (60251, 1, 209439870837251539241924, (.pock 6 [(2, 1, 30125, .small), (5, 3, 45474, .small)]))]),
    .skip 5,
    .pr (.pock 2 [(5557706489929301, 1, 200516437825859360895118, (.pock 2 [(682505003, 1, 2946602379018852, (.pock 2 [(341252501, 1, 227501668, (.pock 2 [(136501, 1, 246193080, (.pock 2 [(2, 2, 68250, .small), (5, 3, 34357, .small)]))]))]))]))]),
    .skip 3, .comp 1699, .skip 8, .comp 521447, .skip 8, .comp 211, .skip 2, .comp 953, .skip 4,
    .comp 111521, .skip 8, .comp 435623, .skip 3, .comp 18036298703, .skip 4, .comp 1027153, .skip 5,
    .pr (.pock 2 [(372409, 1, 290976286767237171183934, (.pock 13 [(2, 3, 186204, .small), (3, 1, 290839, .small), (59, 1, 175, .small)])), (4517813, 1, 226595374798942378054920, (.pock 2 [(13, 1, 1740207, .small), (283, 1, 3846736, .small)]))]),
    .comp 283, .skip 4, .comp 2141, .skip 2, .comp 94597, .skip 5, .comp 5669, .skip 2,
    .pr (.pock 2 [(160025271604836825342773, 1, 106683514403224550228516, (.pock 2 [(19592302614439, 1, 135777092496346965601118, (.pock 3 [(23, 1, 5733317224248, .small), (977, 1, 5560612570334, .small), (1877, 1, 13793291650049, .small)]))]))]),
    .skip 6, .comp 2430427, .skip 5, .comp 343433, .skip 2, .comp 3847, .skip 1, .comp 617, .skip 14,
    .comp 3833, .skip 3, .comp 541, .skip 4,
    .pr (.pock 2 [(313763, 1, 105575745705799825637378, (.pock 2 [(2659, 1, 119119, .small)])), (2581223, 1, 174821506644436285358250, (.pock 2 [(26339, 1, 877553, (.pock 2 [(1013, 1, 2834, .small)]))]))]),
    .skip 9, .comp 1873, .skip 17, .comp 577, .skip 1, .comp 17169606019, .comp 61511, .skip 1,
    .comp 691787,
    .pr (.pock 2 [(803203017871, 1, 50387555814704852086769, (.pock 2 [(11, 2, 632403385074, .small), (31, 1, 216686304853, .small), (1483, 1, 401288441425, .small)]))]),
    .skip 4, .comp 67759, .skip 5, .comp 12791, .comp 13446661313, .skip 16,
    .pr (.pock 2 [(2, 2, 160025271604836825342878, .small), (1597, 1, 279237478295263400602544, .small), (211510193, 1, 94019950928476758233814, (.pock 3 [(2, 4, 105755096, .small), (17, 1, 117899071, .small), (389, 1, 59006934, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(765671156004003949009, 1, 135301382729827204189013, (.pock 2 [(1934216371619993, 1, 744069860007152137061, (.pock 2 [(1003224259139, 1, 1128186103779212, (.pock 2 [(187940101, 1, 321936787122, (.pock 2 [(5, 2, 124638026, .small), (17, 1, 113869082, .small), (43, 1, 109094107, .small)]))]))]))]))]),
    .skip 2, .comp 1635312117499, .comp 1213, .skip 2, .comp 353, .skip 17, .comp 3623, .skip 11,
    .pr (.pock 2 [(2, 2, 160025271604836825342918, .small), (3, 1, 162604438757010586884916, .small), (7, 1, 32971856354333301994102, .small), (167, 1, 236003707203002353050453, .small), (72739943, 1, 205872497729477261258394, (.pock 2 [(174019, 1, 23733696, (.pock 2 [(3, 1, 30082, .small), (13, 1, 91373, .small), (23, 1, 43930, .small)]))]))]),
    .skip 4, .comp 977, .skip 2,
    .pr (.pock 2 [(2, 2, 160025271604836825342926, .small), (137, 1, 194729153427182762465928, .small), (7573, 1, 258945815141595107757897, (.pock 2 [(631, 1, 5646, .small)])), (515401, 1, 276253128737491663450298, (.pock 2 [(859, 1, 245045, .small)]))]),
    .skip 2, .comp 7069, .skip 3, .comp 1051, .skip 2, .comp 563, .skip 1,
    .pr (.pock 2 [(397, 1, 155674001703003613837550, .small), (2235158971, 1, 86830561498454134554619, (.pock 2 [(6773209, 1, 576928744, (.pock 19 [(2, 3, 3386604, .small), (3, 1, 1787844, .small), (13, 1, 6230731, .small), (17, 1, 494778, .small)]))]))]),
    .comp 1471, .skip 4, .comp 8731, .comp 277, .skip 4, .comp 14639, .skip 2, .comp 1166617, .skip 6,
    .comp 217229, .skip 14, .comp 4377532387, .skip 2, .comp 14957, .skip 2, .comp 231779, .skip 1,
    .comp 241, .skip 6, .comp 975383, .skip 4, .comp 331, .skip 3, .comp 2393, .skip 8,
    .pr (.pock 7 [(2, 6, 160025271604836825343008, .small), (3, 1, 99782699773621037911166, .small), (39929, 1, 251577670384617835649340, (.pock 3 [(2, 3, 19964, .small), (7, 1, 26109, .small), (23, 1, 28120, .small)])), (97961, 1, 230664668867601870794955, (.pock 3 [(2, 3, 48980, .small), (5, 1, 90422, .small), (31, 1, 12912, .small)]))]),
    .skip 1, .comp 5179, .skip 3,
    .pr (.pock 2 [(2, 2, 160025271604836825343014, .small), (3, 3, 191469892488134318096161, .small), (17, 1, 50585451038453969397108, .small), (19, 1, 173983304482795975976275, .small), (109, 2, 224219020016080368982485, .small), (2441, 1, 152454437812663135883743, .small)]),
    .skip 5, .comp 2797, .skip 7,
    .pr (.pock 2 [(40006317901209206335757, 1, 8785701186147904136480, (.pock 2 [(109767751713457, 1, 27195161998969525041278, (.pock 2 [(43848449, 1, 89729876592, (.pock 2 [(24469, 1, 23683975, (.pock 2 [(2039, 1, 2665, .small)]))]))]))]))]),
    .skip 6, .comp 1532314837, .skip 2, .comp 269, .skip 2, .comp 229, .skip 1, .comp 32341, .skip 2,
    .comp 1492900853, .skip 3, .comp 1146347, .skip 8, .comp 2801, .skip 5, .comp 503, .skip 4,
    .pr (.pock 2 [(10741098660239, 1, 171031891096955146232788, (.pock 2 [(124540253, 1, 1567694555154, (.pock 2 [(21023, 1, 11325883, (.pock 2 [(457, 1, 7953, .small)]))]))]))]),
    .skip 3, .comp 13649, .skip 1, .comp 23081, .skip 2, .comp 251172967, .skip 3, .comp 487, .skip 1,
    .comp 31751, .comp 146021, .skip 1, .comp 133295148473, .skip 5, .comp 907, .skip 3, .comp 367243,
    .skip 2,
    .pr (.pock 2 [(4849250654692025010397, 1, 142071884904587755200445, (.pock 2 [(12245582461343497501, 1, 2700183975281121813194, (.pock 2 [(5, 4, 5403671903844909231, .small), (13, 1, 5712534881599389502, .small), (41, 1, 12064804788772306217, .small), (61, 1, 3696108563966380720, .small), (1181, 1, 9389239693589606844, .small)]))]))]),
    .skip 7, .comp 581381771, .skip 3, .comp 193441, .skip 1,
    .pr (.pock 2 [(4216952553607, 1, 312594875576237477770418, (.pock 2 [(13, 3, 1056017889998, .small), (37, 1, 1971136327241, .small), (163, 1, 775558635051, .small)]))]),
    .comp 467, .skip 2, .comp 18329, .skip 1, .comp 228557081, .skip 3,
    .pr (.pock 2 [(85346811522579640183, 1, 306531045299200315349918, (.pock 2 [(105290780602801, 1, 8236539428644954884, (.pock 7 [(2, 4, 52645390301400, .small), (5, 2, 89322966553509, .small), (47777, 1, 15384430031740, (.pock 2 [(1493, 1, 33631, .small)]))]))]))]),
    .skip 4, .comp 7927, .skip 2, .comp 3709, .comp 11383, .skip 8, .comp 281, .skip 2, .comp 2207,
    .skip 1, .comp 569, .skip 2, .comp 28698701, .skip 2,
    .pr (.pock 2 [(9763586526313, 1, 161141611197778381647948, (.pock 2 [(2558591857, 1, 6447967305823, (.pock 5 [(2, 4, 1279295928, .small), (4019, 1, 990559208, .small)]))]))]),
    .comp 821, .skip 7, .comp 659, .skip 5, .comp 64035103751, .comp 707219, .skip 5, .comp 787,
    .skip 1, .comp 30577, .comp 98410462307, .skip 5, .comp 233, .skip 4, .comp 3079, .skip 5,
    .comp 2857, .skip 2, .comp 401, .comp 6481, .skip 2, .comp 80165923, .skip 16, .comp 1665928160993,
    .comp 42349, .skip 1, .comp 330188544041, .comp 241, .skip 5, .comp 1723, .skip 2,
    .pr (.pock 2 [(28340612987941, 1, 246548383286605732229201, (.pock 2 [(3, 2, 1439041872778, .small), (11, 1, 19577041275657, .small), (179, 1, 16449901237249, .small), (941, 1, 27881590694856, .small)]))]),
    .skip 1, .comp 1429, .skip 3, .comp 739, .skip 4, .comp 40493, .comp 971, .skip 10,
    .comp 184807455263, .skip 2, .comp 11494187, .skip 5,
    .pr (.pock 2 [(170603, 1, 76492683582042895981952, (.pock 2 [(433, 1, 115434, .small)])), (9348601, 1, 218220197556831153393285, (.pock 2 [(15581, 1, 8549489, (.pock 2 [(2, 2, 7790, .small), (5, 1, 7002, .small), (19, 1, 348, .small)]))]))]),
    .skip 9, .comp 1321, .skip 5, .comp 409, .skip 1, .comp 7537, .skip 11, .comp 2239, .comp 13619,
    .skip 19, .comp 1523, .skip 6, .comp 2527381, .skip 1, .comp 968354832317, .skip 12, .comp 3593,
    .skip 1, .comp 9479, .skip 8, .comp 607, .comp 1019, .skip 2, .comp 1187, .skip 7, .comp 941,
    .skip 9,
    .pr (.pock 2 [(1600829947489, 1, 130804674535187104418846, (.pock 13 [(2, 5, 800414973744, .small), (3, 1, 1319573366650, .small), (13997, 1, 60694960506, (.pock 2 [(3499, 1, 6532, .small)]))]))]),
    .skip 1, .comp 2689, .comp 15683, .skip 5, .comp 54251, .skip 4,
    .pr (.pock 2 [(609568611491669, 1, 35678315283701766029557, (.pock 2 [(257, 1, 53521534998232, .small), (612371, 1, 213148946064227, (.pock 2 [(5, 1, 533969, .small), (11, 1, 42920, .small), (19, 1, 465344, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(2353312817718188607991, 1, 231024355722073980348250, (.pock 2 [(1002950412215441, 1, 902884794851134222648, (.pock 2 [(74182722797, 1, 321355494809796, (.pock 2 [(2, 2, 37091361398, .small), (7, 1, 23093879596, .small), (13, 1, 53180748103, .small), (29, 2, 59942333104, .small)]))]))]))]),
    .skip 2, .comp 36960909253, .skip 2,
    .pr (.pock 2 [(2, 2, 160025271604836825343394, .small), (7, 1, 231531005204867833191398, .small), (19, 1, 270749867630949777442109, .small), (4271, 1, 185964895826713587381068, .small), (556627, 1, 209088609055344506815139, (.pock 2 [(2, 1, 278313, .small), (3, 1, 218387, .small), (7, 1, 237223, .small), (29, 1, 546365, .small)]))]),
    .skip 5, .comp 30948737, .comp 641, .skip 4, .comp 3639733, .skip 9, .comp 1163, .skip 2, .comp 263,
    .skip 4, .comp 281, .skip 6,
    .pr (.pock 2 [(11, 2, 11754698528640846055604, .small), (3137, 1, 231758859304686760793088, .small), (7815799, 1, 96525804753999867865481, (.pock 2 [(144737, 1, 1645473, (.pock 2 [(4523, 1, 136002, .small)]))]))]),
    .skip 1,
    .pr (.pock 2 [(151, 1, 4992896378292326182577, .small), (569, 1, 86345319856797962298315, .small), (17483, 1, 222041895295873531555537, (.pock 2 [(8741, 1, 5828, (.pock 2 [(5, 1, 7350, .small), (19, 1, 538, .small)]))])), (25447, 1, 148004104080782420868199, (.pock 2 [(4241, 1, 15349, .small)]))]),
    .comp 1752737807, .skip 5, .comp 4013, .skip 2, .comp 151903, .skip 7, .comp 96001, .skip 2,
    .comp 822971, .comp 65927, .skip 7, .comp 192149, .skip 2, .comp 5623, .skip 3, .comp 6047, .skip 4,
    .comp 11789, .comp 111443, .skip 8, .comp 425681, .skip 10,
    .pr (.pock 2 [(3449, 1, 62428721876250020918891, .small), (5051, 1, 302356628781145997850417, (.pock 2 [(101, 1, 2703, .small)])), (178487, 1, 164172256469003972146811, (.pock 2 [(7, 1, 113579, .small), (11, 1, 166833, .small), (19, 1, 93069, .small)]))]),
    .skip 2, .comp 229, .skip 3, .comp 187062018349, .skip 10, .comp 599, .skip 3,
    .pr (.pock 2 [(5659002461448363581, 1, 172425926439047001133401, (.pock 2 [(2, 2, 2829501230724181790, .small), (5, 1, 1623791898957652977, .small), (7, 2, 3016335132802226774, .small), (41, 1, 2078651134275179892, .small), (72103, 1, 1497786887548474840, (.pock 6 [(2, 1, 36051, .small), (3, 1, 4447, .small), (61, 1, 65502, .small)]))]))]),
    .skip 1, .comp 421, .skip 8, .comp 24077, .skip 8, .comp 1301, .skip 2, .comp 1223, .skip 6,
    .comp 52937, .skip 4, .comp 1373, .skip 2, .comp 499, .skip 2, .comp 71129, .comp 8084810639,
    .skip 10, .comp 21509599, .skip 3, .comp 131062220431, .skip 5, .comp 1181, .skip 7, .comp 362027,
    .skip 6, .comp 449, .skip 1,
    .pr (.pock 2 [(5317028766389, 1, 124310495695023321031723, (.pock 2 [(57793790939, 1, 2771226688327, (.pock 2 [(6715523, 1, 38038901317, (.pock 2 [(11, 1, 4848144, .small), (383, 1, 6320393, .small)]))]))]))]),
    .comp 13447365731, .skip 5, .comp 283, .skip 4, .comp 317, .comp 247541209, .skip 4,
    .pr (.pock 2 [(3380273230065047, 1, 169890528047101419767998, (.pock 2 [(1907911339, 1, 2442755986036573, (.pock 2 [(317985223, 1, 969097823, (.pock 2 [(52997537, 1, 10094769, (.pock 3 [(2, 5, 26498768, .small), (19, 1, 4372932, .small), (67, 1, 35293198, .small)]))]))]))]))]),
    .skip 2, .comp 11401812181, .comp 68875230701, .skip 4, .comp 683, .comp 5833359887, .skip 2,
    .comp 12437, .skip 8, .comp 951221, .skip 1, .comp 8807, .comp 2939173, .skip 4, .comp 63901,
    .skip 11, .comp 293, .skip 5, .comp 1823, .comp 829, .skip 5, .comp 6719, .skip 8, .comp 1601,
    .skip 23, .comp 2099, .skip 1, .comp 241, .skip 2, .comp 4973359378451, .skip 5, .comp 2232221,
    .comp 1905697, .skip 13,
    .pr (.pock 2 [(21365189800378748377, 1, 270648132391978906718144, (.pock 5 [(2, 3, 10682594900189374188, .small), (3, 1, 5363171250426838139, .small), (1307, 1, 10048644988987938738, .small), (420671, 1, 20999200097577365956, (.pock 2 [(23, 1, 115241, .small), (31, 1, 97916, .small)]))]))]),
    .comp 74733121, .skip 11,
    .pr (.pock 2 [(30085593458326156297, 1, 19521586816285597821807, (.pock 11 [(2, 3, 15042796729163078148, .small), (3, 3, 22741883063080342462, .small), (13, 1, 17273520817471634726, .small), (2107073, 1, 13197456227441853339, (.pock 3 [(2, 6, 1053536, .small), (41, 1, 894728, .small)]))]))]),
    .skip 4,
    .pr (.pock 2 [(431339614456319813, 1, 159371664295500273863625, (.pock 2 [(2, 2, 215669807228159906, .small), (5869, 1, 190840954012863186, (.pock 2 [(163, 1, 2197, .small)])), (28477, 1, 404076737667853425, (.pock 2 [(2, 2, 14238, .small), (3, 2, 14579, .small), (7, 1, 22799, .small)]))]))]),
    .comp 809, .skip 1,
    .pr (.pock 2 [(22860753086405260763393, 1, 182051578597994796481526, (.pock 2 [(714691, 1, 8978024510135988955215, (.pock 2 [(2647, 1, 637158, .small)])), (1011719, 1, 18067429336018295786873, (.pock 2 [(2099, 1, 958625, .small)]))]))]),
    .skip 6, .comp 863, .skip 4, .comp 187854847, .skip 12, .comp 277, .skip 1, .comp 211,
    .pr (.pock 2 [(149416686839250070349, 1, 211701506729203286030605, (.pock 2 [(2, 2, 74708343419625035174, .small), (521, 1, 77987867862555016422, .small), (7649237, 1, 78684487299354282649, (.pock 2 [(273187, 1, 3394843, (.pock 2 [(5059, 1, 36321, (.pock 2 [(281, 1, 3905, .small)]))]))]))]))]),
    .skip 1,
    .pr (.pock 2 [(49999, 1, 63414716329738229573035, (.pock 2 [(641, 1, 31073, .small)])), (16927871, 1, 63737957759378267534789, (.pock 2 [(45751, 1, 6236482, (.pock 3 [(3, 1, 4071, .small), (5, 3, 19303, .small)]))]))]),
    .skip 2, .comp 65551, .skip 5, .comp 11532878719,
    .pr (.pock 2 [(148352455359764477, 1, 62397533373112196291372, (.pock 2 [(2456999093, 1, 72441114557575767, (.pock 2 [(614249773, 1, 2129399214, (.pock 2 [(146669, 1, 5335233, (.pock 2 [(991, 1, 93019, .small)]))]))]))]))]),
    .skip 2,
    .pr (.pock 2 [(2, 2, 160025271604836825343794, .small), (11, 2, 104267549087860431369954, .small), (53, 1, 66386126247789729083356, .small), (52697917, 1, 161416317184274032443131, (.pock 2 [(39563, 1, 49816472, (.pock 2 [(2, 1, 19781, .small), (131, 1, 32142, .small)]))]))]),
    .skip 10, .comp 1722173, .comp 59723, .skip 1, .comp 1795072781, .comp 967, .skip 8,
    .comp 6907540729, .skip 4, .comp 1374029, .skip 2, .comp 191809897189, .skip 2, .comp 19478767967,
    .pr (.pock 2 [(2263297912037, 1, 137898224081425002471359, (.pock 2 [(7, 1, 1437985546038, .small), (167, 1, 716475099315, .small), (4567, 1, 1328741919810, .small)]))]),
    .skip 2,
    .pr (.pock 2 [(646987294783, 1, 21163103977212545550316, (.pock 2 [(35943738599, 1, 102375546887, (.pock 2 [(3114169, 1, 31160720384, (.pock 2 [(129757, 1, 1822859, (.pock 2 [(983, 1, 128010, .small)]))]))]))]))])
    ]) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma case_50 :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i 50).primeFactorsList.length = 50 :=
  checkBlock_spec (p := 1579074619345931) (n := 50) (factors := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 17])
    (es := [
    .pr (.pock 2 [(167, 1, 1456638951832086, .small), (421, 1, 337652971513425, .small), (617, 1, 1454938987921864, .small)]),
    .skip 5, .comp 14627, .skip 6, .comp 12043, .skip 2, .comp 2573107, .skip 11, .comp 2719, .skip 1,
    .pr (.pock 2 [(714513402419, 1, 371918844074299, (.pock 2 [(2592781, 1, 279299622696, (.pock 14 [(2, 2, 1296390, .small), (3, 1, 1669942, .small), (5, 1, 2074561, .small), (79, 1, 1788013, .small)]))]))]),
    .skip 2,
    .pr (.pock 2 [(276255181831, 1, 1475788961829404, (.pock 2 [(12164473, 1, 200958796781, (.pock 5 [(3, 3, 8089278, .small), (199, 1, 7363107, .small)]))]))]),
    .comp 6782291, .skip 11, .comp 601, .skip 7, .comp 142993, .skip 6, .comp 2895757, .skip 7,
    .comp 1763323, .comp 13007, .skip 10, .comp 223, .skip 2, .comp 81899, .skip 6, .comp 379, .skip 1,
    .comp 1277, .skip 5,
    .pr (.pock 2 [(78585761, 1, 504918637748590, (.pock 2 [(44651, 1, 49999186, (.pock 2 [(5, 2, 10567, .small), (19, 1, 38405, .small)]))]))]),
    .comp 3623, .skip 2, .comp 1880701, .skip 1, .comp 17297297, .skip 5, .comp 569, .skip 6,
    .comp 5441, .skip 2, .comp 239, .skip 2,
    .pr (.pock 2 [(97, 1, 445880020995864, .small), (2137, 1, 152652148884271, .small), (3001, 1, 512946717133324, .small)]),
    .skip 1, .comp 2014127, .skip 6, .comp 18443, .skip 1,
    .pr (.pock 2 [(14433954473, 1, 370955642354806, (.pock 2 [(8887903, 1, 12526738620, (.pock 2 [(13109, 1, 8811511, (.pock 2 [(2, 2, 6554, .small), (29, 1, 12698, .small)]))]))]))]),
    .skip 2, .comp 84523, .comp 28283, .skip 4,
    .pr (.pock 2 [(521, 1, 140801674440877, .small), (1399, 1, 944740805930019, .small), (3929, 1, 33333521727141, .small)]),
    .pr (.pock 2 [(2, 2, 789537309673110, .small), (5, 1, 1115154918161767, .small), (2312347, 1, 948536034271193, (.pock 2 [(385391, 1, 1394749, (.pock 2 [(2267, 1, 102703, .small)]))]))]),
    .skip 8,
    .pr (.pock 2 [(10236050843, 1, 68416027002339, (.pock 2 [(6264413, 1, 10199780796, (.pock 2 [(2, 2, 3132206, .small), (7, 1, 527655, .small), (11, 2, 4988222, .small)]))]))]),
    .skip 4, .comp 3259, .skip 5,
    .pr (.pock 2 [(219926827207, 1, 598856285668408, (.pock 2 [(12901961, 1, 11386939843, (.pock 2 [(322549, 1, 175981, (.pock 2 [(26879, 1, 279700, (.pock 13 [(2, 1, 13439, .small), (89, 1, 9283, .small)]))]))]))]))]),
    .skip 2, .comp 1019, .comp 614849, .skip 10, .comp 353,
    .pr (.pock 2 [(688950532001, 1, 74606406358649, (.pock 2 [(1257209, 1, 105438194027, (.pock 2 [(5419, 1, 645504, (.pock 3 [(2, 1, 2709, .small), (3, 2, 42, .small), (7, 1, 5333, .small)]))]))]))]),
    .skip 8, .comp 1747, .skip 13,
    .pr (.pock 2 [(3462138881, 1, 912427770566582, (.pock 3 [(2, 10, 1731069440, .small), (59, 1, 82499643, .small)]))]),
    .skip 5, .comp 421,
    .pr (.pock 7 [(3, 4, 427980307506185, .small), (53, 1, 122272893426172, .small), (20393, 1, 107470543020272, (.pock 2 [(2549, 1, 5838, .small)]))]),
    .skip 2, .comp 47309, .skip 1, .comp 8669, .skip 6, .comp 1367, .skip 2, .comp 1249, .skip 1,
    .pr (.pock 2 [(787, 1, 241578269629010, .small), (66403, 1, 705881371559975, (.pock 2 [(3, 2, 648, .small), (7, 1, 15713, .small), (17, 1, 63029, .small)]))]),
    .skip 6, .comp 241, .skip 2, .comp 829, .skip 14,
    .pr (.pock 2 [(2, 2, 789537309673218, .small), (3, 1, 1203843511404405, .small), (3739511, 1, 1038974823514337, (.pock 2 [(373951, 1, 1198983, (.pock 2 [(3, 3, 99679, .small), (5, 2, 123629, .small)]))]))]),
    .skip 2, .comp 2791, .skip 11,
    .pr (.pock 2 [(10272809369, 1, 214833705024447, (.pock 2 [(1034731, 1, 9969446692, (.pock 2 [(11497, 1, 334633, (.pock 2 [(479, 1, 264, .small)]))]))]))]),
    .skip 2, .comp 3917, .skip 7, .comp 744431, .skip 5,
    .pr (.pock 2 [(10927852037, 1, 1551006253750614, (.pock 2 [(3038891, 1, 9220828546, (.pock 2 [(303889, 1, 1945722, (.pock 14 [(2, 4, 151944, .small), (3, 1, 202106, .small), (13, 1, 303521, .small)]))]))]))]),
    .comp 44917, .skip 2, .comp 1879, .skip 1, .comp 811, .skip 2, .comp 6055603, .skip 5,
    .comp 12396031, .skip 14, .comp 26973299, .skip 3,
    .pr (.pock 2 [(430031214419, 1, 914950029059623, (.pock 2 [(2, 1, 215015607209, .small), (13, 1, 377114115643, .small), (49877, 1, 339668145187, (.pock 2 [(337, 1, 25448, .small)]))]))]),
    .skip 1,
    .pr (.pock 2 [(394768654836643, 1, 1368531336767030, (.pock 2 [(430031214419, 1, 354487387780231, (.pock 2 [(2, 1, 215015607209, .small), (13, 1, 377114115643, .small), (49877, 1, 339668145187, (.pock 2 [(337, 1, 25448, .small)]))]))]))]),
    .skip 2, .comp 563, .skip 5, .comp 1097, .comp 19501, .skip 2, .comp 16742927, .skip 5, .comp 397,
    .skip 4, .comp 6827, .skip 3, .comp 865103, .skip 1, .comp 3583, .skip 11,
    .pr (.pock 2 [(1270921829, 1, 496769417047847, (.pock 2 [(28884587, 1, 449256091, (.pock 2 [(142993, 1, 19656208, (.pock 13 [(2, 4, 71496, .small), (3, 3, 29900, .small)]))]))]))]),
    .comp 1831, .skip 4, .comp 2345087,
    .pr (.pock 2 [(3074701831, 1, 1272182323922596, (.pock 2 [(3306131, 1, 2189693317, (.pock 2 [(1847, 1, 1744688, .small)]))]))]),
    .skip 5, .comp 5079582649, .skip 8,
    .pr (.pock 2 [(751940294927, 1, 171133633201936, (.pock 2 [(18403747, 1, 250835870980, (.pock 2 [(4861, 1, 18106636, .small)]))]))]),
    .skip 4, .comp 145681, .comp 21107, .skip 1,
    .pr (.pock 2 [(125026217, 1, 1320248767356099, (.pock 2 [(13697, 1, 39351324, (.pock 3 [(2, 7, 6848, .small)]))]))]),
    .skip 9, .comp 151597, .skip 4, .comp 547, .skip 2,
    .pr (.pock 2 [(3559, 1, 241739126752392, .small), (14771, 1, 669704032335181, (.pock 2 [(211, 1, 613, .small)]))]),
    .skip 3, .comp 2153, .skip 2, .comp 4721, .skip 1, .comp 3208819, .comp 571, .skip 19,
    .pr (.pock 2 [(2, 2, 789537309673406, .small), (7, 1, 689776033504788, .small), (4517237, 1, 806659378696796, (.pock 2 [(26263, 1, 4123087, (.pock 2 [(1459, 1, 17257, .small)]))]))]),
    .skip 3, .comp 1889, .skip 2, .comp 683, .skip 1, .comp 283, .skip 2, .comp 2459, .comp 337,
    .skip 1, .comp 40627, .skip 2,
    .pr (.pock 3 [(2, 5, 789537309673424, .small), (1667, 1, 153629168276138, .small), (11161, 1, 928701243901597, (.pock 7 [(2, 3, 5580, .small), (3, 2, 4991, .small), (5, 1, 67, .small)]))]),
    .skip 8,
    .pr (.pock 2 [(10333040737, 1, 1021374316191754, (.pock 2 [(1362479, 1, 6738260077, (.pock 2 [(13, 2, 981678, .small), (29, 1, 12821, .small)]))]))]),
    .pr (.pock 2 [(23765496047, 1, 1395412355455426, (.pock 2 [(38208193, 1, 11958581768, (.pock 5 [(2, 6, 19104096, .small), (11, 1, 7378589, .small), (79, 1, 7283407, .small)]))]))]),
    .skip 11, .comp 4030979, .skip 2,
    .pr (.pock 2 [(13851531748657, 1, 289826056292624, (.pock 2 [(13741598957, 1, 1780495419624, (.pock 2 [(412859, 1, 7599436697, (.pock 2 [(6659, 1, 393503, (.pock 2 [(3329, 1, 2220, .small)]))]))]))]))]),
    .skip 5, .comp 5528141, .skip 4,
    .pr (.pock 3 [(2, 3, 789537309673460, .small), (5, 1, 1260573115743846, .small), (2489603, 1, 675259938373688, (.pock 2 [(41, 1, 375071, .small), (97, 1, 549148, .small)]))]),
    .comp 19373, .skip 1, .comp 7549,
    .pr (.pock 2 [(13656034829, 1, 1247679517856653, (.pock 2 [(2, 2, 6828017414, .small), (29297, 1, 10891556366, (.pock 2 [(1831, 1, 19302, .small)]))]))]),
    .skip 1,
    .pr (.pock 2 [(2363884160699, 1, 135601414454521, (.pock 2 [(1181942080349, 1, 787961386900, (.pock 2 [(1621, 1, 1083918124289, .small), (2521, 1, 60706644484, .small)]))]))]),
    .skip 3, .comp 8689, .skip 2, .comp 174257, .skip 1,
    .pr (.pock 11 [(2, 1, 789537309673475, .small), (5, 2, 910914243788323, .small), (11, 1, 536658673711033, .small), (139, 1, 369772612847939, .small), (773, 1, 1351694606738906, .small)]),
    .skip 5, .comp 1475323, .skip 2,
    .pr (.pock 2 [(702435328891, 1, 1009606931751061, (.pock 2 [(23414510963, 1, 13843769577, (.pock 2 [(59, 1, 11691880894, .small), (61, 1, 16967032131, .small), (173, 1, 23300470782, .small)]))]))]),
    .skip 9, .comp 18909991, .skip 8, .comp 491, .skip 1, .comp 11701, .comp 18307, .skip 2, .comp 233,
    .skip 1, .comp 2216861, .skip 6, .comp 18238439, .skip 4, .comp 13127, .skip 5, .comp 398917,
    .skip 3,
    .pr (.pock 2 [(1332572663, 1, 1099617673508572, (.pock 2 [(666286331, 1, 444190888, (.pock 2 [(5, 1, 88497959, .small), (73, 1, 391793410, .small), (179, 1, 482474740, .small)]))]))]),
    .skip 5, .comp 4507, .skip 1, .comp 643, .skip 3,
    .pr (.pock 5 [(3, 2, 1333896080469106, .small), (5, 1, 11192112432193, .small), (107, 1, 630240917128830, .small), (9511, 1, 1518564164098533, (.pock 2 [(317, 1, 6000, .small)]))]),
    .skip 2, .comp 918045823, .skip 2,
    .pr (.pock 2 [(263179103224517, 1, 1178039795385934, (.pock 2 [(7127, 1, 137403425370256, (.pock 2 [(509, 1, 2976, .small)])), (12323, 1, 179356839252155, (.pock 2 [(2, 1, 6161, .small), (61, 1, 5544, .small)]))]))]),
    .skip 13, .comp 3371, .comp 9337, .skip 2, .comp 2689, .skip 8, .comp 37537, .skip 1, .comp 523,
    .skip 2, .comp 48787, .skip 5, .comp 2213, .skip 3, .comp 6164869, .skip 1, .comp 29475179, .skip 8,
    .comp 331, .skip 3,
    .pr (.pock 5 [(2, 4, 789537309673608, .small), (3, 3, 1287556276347039, .small), (267469, 1, 1517304531529139, (.pock 2 [(719, 1, 112736, .small)]))]),
    .skip 2, .comp 1427, .skip 1, .comp 6397, .skip 2, .comp 4973, .skip 3,
    .pr (.pock 17 [(2, 3, 789537309673620, .small), (5, 1, 819074662486280, .small), (19, 1, 744829788045430, .small), (71, 1, 1370925936234868, .small), (1093, 1, 1294732237270387, .small)]),
    .skip 7, .comp 10498277, .skip 2,
    .pr (.pock 2 [(1690658050693, 1, 697876191912409, (.pock 2 [(19, 1, 673057173577, .small), (41, 1, 1139572434343, .small), (1777, 1, 1311316196807, .small)]))]),
    .skip 11, .comp 47138257, .comp 311, .skip 5,
    .pr (.pock 2 [(5263582064491, 1, 844914938898131, (.pock 5 [(3, 3, 4843282019942, .small), (29, 1, 2188933635073, .small), (193, 2, 2877486581360, .small)]))]),
    .skip 2, .comp 92625359, .skip 4, .comp 27539, .skip 12, .comp 447311, .skip 1, .comp 739, .skip 6,
    .pr (.pock 7 [(2, 5, 789537309673680, .small), (3, 2, 201194918876418, .small), (269597, 1, 985465672547557, (.pock 2 [(67399, 1, 125812, (.pock 3 [(2, 1, 33699, .small), (3, 1, 43119, .small), (47, 1, 48332, .small)]))]))]),
    .skip 10, .comp 207113, .skip 2, .comp 383,
    .pr (.pock 3 [(2, 1, 789537309673695, .small), (5, 1, 93266700340126, .small), (11, 1, 273189258896122, .small), (31, 1, 1163222746228666, .small), (18593, 1, 309047265584347, (.pock 3 [(2, 5, 9296, .small), (7, 1, 10267, .small)]))]),
    .skip 2, .comp 283, .skip 2,
    .pr (.pock 2 [(29774759953, 1, 991773176962422, (.pock 2 [(1213909, 1, 3893502870, (.pock 2 [(101159, 1, 1065987, (.pock 2 [(1367, 1, 89685, .small)]))]))]))]),
    .skip 2, .comp 11097161, .skip 1,
    .pr (.pock 2 [(2, 2, 789537309673706, .small), (11, 1, 450379900361964, .small), (53, 1, 1378496101579385, .small), (227, 1, 808761332932333, .small), (277, 1, 1141293771142739, .small)]),
    .skip 11, .comp 8228947, .skip 2,
    .pr (.pock 2 [(178749673913, 1, 463303513491004, (.pock 2 [(22343709239, 1, 9112728474, (.pock 2 [(272484259, 1, 914635138, (.pock 2 [(45414043, 1, 138404703, (.pock 2 [(78031, 1, 23294895, (.pock 2 [(17, 2, 55209, .small)]))]))]))]))]))]),
    .skip 3,
    .pr (.pock 2 [(3851871251, 1, 1034895412854682, (.pock 2 [(3081497, 1, 2040696106, (.pock 2 [(11, 1, 1314316, .small), (19, 2, 1524347, .small)]))]))]),
    .skip 4, .comp 45343, .skip 5, .comp 44059, .skip 2, .comp 587,
    .pr (.pock 2 [(3517, 1, 1077427263912423, .small), (17317, 1, 1470535954912865, (.pock 2 [(2, 2, 8658, .small), (3, 2, 15177, .small), (13, 1, 13628, .small)]))]),
    .skip 7,
    .pr (.pock 3 [(2, 3, 789537309673748, .small), (2963, 1, 1057382112755612, .small), (8501, 1, 1242758046305386, (.pock 3 [(5, 3, 6995, .small)]))]),
    .pr (.pock 2 [(7, 1, 158189175015621, .small), (13, 1, 570901495881004, .small), (491, 1, 231024670018253, .small), (3079, 1, 699045175765824, .small)])
    ]) rfl

theorem OMA.solution : OMA.R_oeis_a339185_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi
  interval_cases n
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
